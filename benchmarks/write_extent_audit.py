"""Check write extents independently of the existing flow ledger. Never execute a target."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

from compare_recovery import data, indexed, read_run, tally
from debian_corpus import DB, ROOT, SOURCE_EXT, unit_for
from paired_alarm_review import check_coordinates
from write_checks import TOOL, inspect

B = ROOT / "benchmarks"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()




def classify(sites):
    statuses = {s["status"] for s in sites}
    if not statuses:
        return "no_modeled_write_at_line"
    return statuses.pop() if len(statuses) == 1 else "mixed_calls"


def configured_unit(row, builds, audio, targets):
    root=Path(row["root"])
    sink=Path(row["sink"][0])
    pkg=row["package"]
    scope=row.get("target_scope")
    if scope=="libplibssg" or (scope and pkg=="dcraw"):
        target=targets["plibssg" if scope=="libplibssg" else scope[1]]
        name="ssg.cxx" if scope=="libplibssg" else sink.name
        unit,=(u for u in target["units"] if Path(u["source"]).name==name)
        if sha(Path(unit["source"]))!=unit["sha256"]: raise ValueError("target TU has changed")
        cmd=unit["command"]
        flags=[s for s in cmd[1:cmd.index("-c")] if s!="-emit-llvm"]
        return unit["source"],tuple(flags),str(root)
    if pkg=="minidlna" and not builds.get(str(sink),{}).get("ok"):
        sdk=ROOT/"build/focal-target-deps/sysroot/usr/include"
        cfg=ROOT/"build/minidlna-source-config"
        receipt=data(B/"debian405_minidlna_configured","build_receipt")["dependencies"]
        if any(receipt[str(f)]!=sha(f) for f in (sink,cfg/"config.h")): raise ValueError("MiniDLNA configuration changed")
        return str(sink),("-D_LARGEFILE_SOURCE","-D_FILE_OFFSET_BITS=64","-DHAVE_CONFIG_H",
                          "-I"+str(cfg),"-I"+str(sdk),"-I"+str(sdk/"x86_64-linux-gnu")),str(root)
    if pkg=="gnuplot" and sink.suffix==".trm":
        cwd=ROOT/"build/gnuplot-headless/src"
        unit=root/"src/term.c"
        receipt=data(B/"debian405_configured_header_replay","build_receipt")["dependencies"]
        if any(receipt[str(f)]!=sha(f) for f in (unit,sink,cwd.parent/"config.h")): raise ValueError("gnuplot configuration changed")
        # Read the configured dry-run command. Never evaluate shell text or execute the build.
        plan=subprocess.check_output(["make","-n","-W",str(unit),"term.o"],cwd=cwd,text=True)
        line,=(s for s in plan.splitlines() if s.startswith("clang-10 "))
        opts=line.split(" -g ",1)[0].replace("`echo gnuplot_x11 | sed 's,x,x,'`","gnuplot_x11")
        flags=shlex.split(opts)[1:]
        if "`" in opts or not all(s.startswith(("-I","-D")) for s in flags): raise ValueError("unexpected gnuplot flags")
        return str(unit),tuple(flags),str(cwd)
    unit=sink
    if sink.suffix not in SOURCE_EXT:
        source=Path(row["source"][0])
        if source.suffix in SOURCE_EXT:
            unit=source
        else:
            unit,_=unit_for(root,sink)
    entry=builds.get(str(unit),{})
    if not entry.get("ok"): return None
    return str(unit),tuple(audio["flags"] if pkg=="libmjpegutils-2.1-0" else entry["flags"]),str(root)


def includes(job, header):
    unit,flags,cwd=job
    cc="clang-10" if Path(unit).suffix==".c" else "clang++-10"
    p=subprocess.run([cc,*flags,"-E","-H",unit,"-o",os.devnull],cwd=cwd,capture_output=True,timeout=90)
    return not p.returncode and any(str((Path(cwd)/m[1]).resolve())==header for line in
        p.stderr.decode(errors="replace").splitlines() for m in [re.fullmatch(r"\.+ (.+)",line)] if m)


def audit(out, all_sinks):
    run = B / "debian405_ncat_abi"
    flows = read_run(run)
    old = read_run(B / "debian405_dirent_abi")
    immutable = read_run(B / "debian405_immutable_formats")
    src = indexed(data(run / "source", "alarms"))
    builds = data(B / "debian405_format_strings", "builds")
    audio = data(B / "debian405_audio_configured", "comparison")["arms"]["configured"]
    targets=data(B/"debian405_target_inventory","builds")
    gt_hash = sha(DB)
    if (data(run, "summary")["gt_sha256"] != gt_hash or
            data(run / "source", "summary")["input_ledger_sha256"] != sha(run / "alarms.json")):
        raise ValueError("mismatched source/IR ledger or ground truth")
    records = json.loads(DB.read_text())["records"]
    ids = {(r["package"], r["alarm_index"]) for r in records}
    if len(records) != 405 or len(ids) != 405 or any(set(d) != ids for d in (flows, old, immutable, src)):
        raise ValueError("requires the same 405 unique alarms")
    rows, jobs = [], {}
    for r in records:
        key = r["package"], r["alarm_index"]
        f = flows[key]
        for d in (f, old[key], immutable[key]):
            check_coordinates(d, r)
            if d["label"] != r["gt"]["label"]:
                raise ValueError("label mismatch")
        unit, line = f["sink"]
        row = dict(package=key[0], alarm=key[1], gt=f["label"], qualifier=r["infer"]["qualifier"],
                   file=unit, line=line, source_check=src[key]["source_status"], flow_status=f["status"],
                   search_ran=bool(f.get("analysis_ran")), previously_lost=(
                       old[key]["status"] == "exact_flow" and immutable[key]["status"] != "exact_flow"))
        rows.append(row)
        if not all_sinks and row["qualifier"] != "BufferOverflow.":
            row["assessment"] = "outside_write_cohort"
        elif f["status"] == "absent_from_mlock_executable":
            row["assessment"] = "absent_from_executable"
        else:
            job=configured_unit(f,builds,audio,targets)
            if not job or (unit!=job[0] and not includes(job,unit)):
                row["assessment"]="no_verified_sink_tu"
            else:
                jobs[key]=job
                row["unit"]=job[0]
    units = sorted(set(jobs.values()))
    with ThreadPoolExecutor(4) as pool:
        results = dict(zip(units, pool.map(inspect, units)))
    for r in rows:
        job = jobs.get((r["package"], r["alarm"]))
        if job is not None:
            result = results[job]
            r["calls"] = [s for s in result.get("sites", []) if (s["file"],s["line"]) == (r["file"],r["line"])]
            r["assessment"] = "compile_error" if "error" in result else classify(r["calls"])
        contexts=[s["under_direct_call"] for s in r.get("calls",[]) if "under_direct_call" in s]
        r["caller_checked"]=any(c["sites_with_actuals"] for c in contexts)
        r["caller_exceeds"]=any(c.get("exceeds_capacity",0) for c in contexts)
        r["caller_fits"]=any(c.get("fits_capacity",0) for c in contexts)
    cohort = [r for r in rows if r["qualifier"]=="BufferOverflow."]
    lost = [r for r in rows if r["previously_lost"]]
    def counts(items):
        return dict(Counter(r["assessment"] for r in items))
    def open_forms(items):
        # One vote per alarm per form, even if several %s operands have that form.
        return Counter(form for r in items if r["assessment"]=="length_unresolved"
                       for form in {v for s in r["calls"] for v in s.get("unbounded_string_input_forms",())})
    summary = dict(gt_sha256=gt_hash, checker_sha256=sha(TOOL),
                   flow_ledger_sha256=sha(run / "alarms.json"), flow=tally(flows.values()),
                   source_inspected=sum(r["source_check"] == "inspected" for r in rows),
                   write_alarms=len(cohort), write_distinct_sites=len({(r["file"],r["line"]) for r in cohort}),
                   all_sinks=all_sinks, assessments=counts(rows),
                   caller_by_gt={name:{f:sum(r[f] for r in rows if r["gt"]==label)
                                       for f in ("caller_checked","caller_exceeds","caller_fits")}
                                 for name,label in (("true",1),("false",0))},
                   write_tus=len(units), compiler_failures=sum("error" in x for x in results.values()),
                   write_by_gt={name:counts(r for r in cohort if r["gt"] == label)
                                for name,label in (("true",1),("false",0))},
                   open_string_forms_in_true_buffer_rows=open_forms(r for r in cohort if r["gt"]==1),
                   lost_alarms=len(lost), lost_distinct_sites=len({(r["file"],r["line"]) for r in lost}),
                   lost_status=counts(lost))
    out.mkdir(exist_ok=False, parents=True)
    for name, v in (("summary",summary), ("alarms",rows), ("builds",[
            dict(file=u, flags=list(flags), cwd=cwd, sha256=sha(Path(u)),
                 error=results[u,flags,cwd].get("error")) for u,flags,cwd in units])):
        (out / (name+".json")).write_text(json.dumps(v,indent=2)+"\n")
    fields = ["package","alarm","gt","qualifier","source_check","search_ran","flow_status","assessment","caller_checked","caller_exceeds","caller_fits","previously_lost"]
    with (out/"ledger.tsv").open("w",newline="") as stream:
        w=csv.DictWriter(stream,fieldnames=fields,delimiter="\t",extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--all-sinks",action="store_true",help="do not use alarm qualifier to select TUs")
    args=parser.parse_args()
    audit(args.output,args.all_sinks)
