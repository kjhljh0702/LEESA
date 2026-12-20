"""Replay all Debian sink units; join static operand certificates to both GT endpoints last."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path

from write_checks import TOOL, direct_string_operands, inspect
from write_extent_audit import B, classify, sha
from juliet_suite import ROOT, inventory


def audit(out, base, native, prior, workers):
    read = lambda p: json.loads(p.read_bytes())
    key = lambda r:(r["package"], int(r["alarm"]))
    rows = read(base/"alarms.json")
    builds = read(base/"builds.json")
    flows = {key(r):r for r in read(native/"alarms.json")}
    with (base/"review/ledger.tsv").open() as f:
        tiers = {key(r):int(r["tier"]) for r in csv.DictReader(f,delimiter="\t")}
    controls = {key(r):r for r in read(prior/"rows.json")}
    ids = set(map(key, rows))
    fingerprints = {p:sha(p) for p in (TOOL, TOOL.parent/"target-index")}
    if (len(rows)!=405 or len(ids)!=405 or ids!=flows.keys() or ids!=tiers.keys() or ids!=controls.keys()
            or sha(native/"alarms.json")!=read(base/"summary.json")["flow_ledger_sha256"]
            or sha(native/"alarms.json")!=read(base/"review/summary.json")["run_sha256"]
            or sha(base/"alarms.json")!=read(prior/"summary.json")["ledger_sha256"]
            or sha(base/"builds.json")!=read(prior/"summary.json")["builds_sha256"]):
        raise ValueError("mismatched cohort or receipts")
    if len({b["file"] for b in builds})!=len(builds) or {b["file"] for b in builds}!={r["unit"] for r in rows if r.get("unit")}:
        raise ValueError("ambiguous unit")
    def replay(b):
        if b["error"] or sha(Path(b["file"]))!=b["sha256"]: raise ValueError("changed build")
        job = (b["file"], b["flags"], b["cwd"])
        parsed = inspect(job)
        if "error" in parsed: raise RuntimeError(parsed["error"])
        result = direct_string_operands(job, parsed["sites"])
        if result["status"]=="ir_failed": raise RuntimeError(result["error"])
        return parsed["sites"], result
    with ThreadPoolExecutor(workers) as p:
        by_unit = dict(zip((b["file"] for b in builds),p.map(replay, builds)))
    results=[]
    for r in rows:
        ident=key(r)
        flow=flows[ident]
        if flow["sink"]!=[r["file"],r["line"]] or flow["label"]!=r["gt"]: raise ValueError("changed endpoint or label")
        sites, evidence = by_unit[r["unit"]] if r.get("unit") else ([],{"status":"out_of_scope","matches":[]})
        selected = [s for s in sites if [s["file"],s["line"]]==flow["sink"]]
        state = classify(selected) if r.get("unit") else "absent_from_executable"
        if controls[ident]["returned"]["assessment"]!=state: raise ValueError("strict assessment changed")
        matches=[m for m in evidence["matches"] if list(m["source"][:2])==flow["source"] and list(m["sink"][:2])==flow["sink"]]
        # No GT label or qualifier was available to either compiler check.
        decls=[d for s in selected for d in s.get("unbounded_return_declarations",())]
        results.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],qualifier=r["qualifier"],
                            prior_tier=tiers[ident],assessment=state,match=bool(matches),matches=matches,
                            source=flow["source"],sink=flow["sink"],provider_declarations=decls,
                            sink_unit_replayed=bool(r.get("unit")),native_searched=flow["analysis_ran"],
                            native_status=flow["status"],
                            native_exact=(flow["status"]=="exact_flow")))
    def labels(pred):
        return {label:sum(r["gt"]==label and pred(r) for r in results) for label in (1,0)}
    focus=[r for r in results if r["qualifier"]=="BufferOverflow." and r["gt"] and r["assessment"]=="length_unresolved"
           and r["provider_declarations"]]
    summary=dict(rows=len(results),unit_status=Counter(x["status"] for _,x in by_unit.values()),
                 sink_unit_replayed=labels(lambda r:r["sink_unit_replayed"]),
                 native_searched=labels(lambda r:r["native_searched"]),native_exact=labels(lambda r:r["native_exact"]),
                 native_search_not_run=Counter(r["native_status"] for r in results if not r["native_searched"]),
                 exact_operand=labels(lambda r:r["match"]),new_over_strong=labels(lambda r:r["match"] and r["prior_tier"]<2),
                 original_strong=labels(lambda r:r["prior_tier"]==2),strong_or_operand=labels(lambda r:r["prior_tier"]==2 or r["match"]),
                 distinct_matched_sinks=len({tuple(r["sink"]) for r in results if r["match"]}),
                 returned_length_focus=len(focus),declared_names_per_alarm=Counter(n for r in focus for n in {d.get("name","indirect") for d in r["provider_declarations"]}),
                 checker_hashes={p.name:h for p,h in fingerprints.items()},native_ledger_sha256=sha(native/"alarms.json"),
                 prior_sha256=sha(prior/"rows.json"))
    if any(sha(p)!=h for p,h in fingerprints.items()): raise ValueError("binary changed")
    out.mkdir(parents=True,exist_ok=False)
    for name,value in (("rows",results),("summary",summary)):
        (out/(name+".json")).write_text(json.dumps(value,indent=2)+"\n")
    print(json.dumps(summary,indent=2))


def juliet(out,suite,workers):
    cases,hashes=inventory(suite)
    def group(name,cwe):
        if cwe in (121,122) and "_char_" in name and any("_"+k+"_" in name for k in ("memcpy","memmove","snprintf")):
            return "buffer"
        if cwe==134 and "_char_environment_" in name and "_w32_" not in name:
            return "environment_format"
    selected=[r for r in cases if group(r[0],r[1])]
    binaries={p:sha(p) for p in (TOOL,TOOL.parent/"target-index")}
    def measure(case):
        name,cwe,files,flaws=case
        row=dict(case=name,group=group(name,cwe))
        if None in files: raise ValueError("missing source")
        annotations={(str(Path(f).resolve()),n) for filename,n,_ in flaws for f in files if Path(f).name==filename}
        if not annotations: raise ValueError("missing annotation")
        for side,omit in (("bad","-DOMITGOOD"),("good","-DOMITBAD")):
            total=checked=0
            matches=set(); legacy=set()
            for f in files:
                if Path(f).suffix not in (".c",".cpp"): continue
                job=(f,["-DINCLUDEMAIN",omit,"-I"+str(suite/"testcasesupport")],str(suite))
                parsed=inspect(job)
                if "error" in parsed: raise RuntimeError(name+": "+parsed["error"])
                report=direct_string_operands(job,parsed["sites"])
                if report["status"]=="ir_failed": raise RuntimeError(report["error"])
                total+=1
                checked+=report["status"]=="ir_checked"
                matches.update(tuple(m["sink"][:2]) for m in report["matches"] if m["sink"][0] in files)
                legacy.update((s["file"],s["line"]) for s in parsed["sites"] if s["file"] in files and
                              (s["status"]=="exceeds_capacity" or s.get("under_direct_call",{}).get("exceeds_capacity")))
            if not total: raise ValueError("no translation unit")
            row[side]=dict(compiled=total,ir_checked=checked,any_operand=bool(matches),
                           exact_operand=bool(matches & annotations),any_strict=bool(legacy),exact_strict=bool(legacy & annotations))
        return row
    with ThreadPoolExecutor(workers) as p: rows=list(p.map(measure,selected))
    summary=dict(inputs=hashes,checker_hashes={p.name:h for p,h in binaries.items()},paired=len(rows),by_group={})
    for g in ("buffer","environment_format"):
        part=[r for r in rows if r["group"]==g]
        summary["by_group"][g]=dict(pairs=len(part),bad_operand=sum(r["bad"]["exact_operand"] for r in part),
                                     good_operand=sum(r["good"]["any_operand"] for r in part),
                                     bad_strict=sum(r["bad"]["exact_strict"] for r in part),
                                     good_strict=sum(r["good"]["any_strict"] for r in part),
                                     ir_checked=sum(r[k]["ir_checked"] for r in part for k in ("bad","good")))
    if any(sha(p)!=h for p,h in binaries.items()): raise ValueError("binary changed")
    out.mkdir(parents=True,exist_ok=False)
    for name,value in (("rows",rows),("summary",summary)):
        (out/(name+".json")).write_text(json.dumps(value,indent=2)+"\n")
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=4)
    p.add_argument("--juliet",action="store_true")
    a=p.parse_args()
    if a.out.exists() or a.workers<1: p.error("new output directory and positive workers required")
    if a.juliet: juliet(a.out,ROOT.parent/"JulietDB/C",a.workers)
    else: audit(a.out,B/"debian405_caller_extents",B/"debian405_ncat_abi",B/"debian405_returned_bounds_live_ab",a.workers)
