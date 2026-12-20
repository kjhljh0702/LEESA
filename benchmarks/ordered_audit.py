"""Offline structural controls. No execution of any corpus program."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from debian_corpus import ROOT, save
from engine import FORMAT_ABI
from juliet_suite import inventory, windows_flags


INPUTS=("getenv _wgetenv fgetc fgetwc fgets fgetws fread read pread recv recvfrom "
        "scanf __isoc99_scanf fscanf __isoc99_fscanf gets getchar getc getw").split()
FORMATS=sorted(FORMAT_ABI)
EXE=ROOT/"build/ordered-sites"


def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()


def ask(bc,queries):
    p=subprocess.run([EXE,bc],input=json.dumps(queries),text=True,capture_output=True,timeout=90,check=True)
    answers=json.loads(p.stdout)
    if len(answers)!=len(queries): raise ValueError("partial structural response")
    return answers


def ordered_input(pos): return dict(file=pos[0],line=pos[1])


def debian(o):
    mod=o.target/"target.bc"
    structure=json.loads((o.target/"structural.json").read_text())
    if sha(mod)!=structure["bitcode_sha256"]: raise ValueError("target bitcode receipt mismatch")
    actual=json.loads((o.target/"alarms.json").read_text())
    struct={(r["package"],r["alarm"]):r for r in structure["alarms"]}
    with o.ledger.open() as f: previous={(r["package"],int(r["alarm"])):r for r in csv.DictReader(f,delimiter="\t")}
    keys={(r["package"],r["alarm"]) for r in actual}
    if len(previous)!=405 or len(actual)!=len(keys) or keys!=set(struct) or not keys<=set(previous):
        raise ValueError("inconsistent package ledger")
    queries=[]
    for r in actual:
        a,b=map(ordered_input,(r["source"],r["sink"]))
        queries.extend([dict(root="main",source=a,sink=b),dict(root="main",source=dict(a,externs=INPUTS),
                            sink=dict(b,externs=FORMATS))])
    with tempfile.TemporaryDirectory() as tmp:
        promoted=Path(tmp)/"module.bc"
        subprocess.run(["opt-10","-mem2reg",mod,"-o",promoted],check=True,timeout=90)
        answers=ask(promoted,queries)
    rows=[]
    for i,r in enumerate(actual):
        k=r["package"],r["alarm"]
        if int(previous[k]["gt"]=="true")!=r["label"]: raise ValueError("label mismatch")
        rows.append(dict(package=k[0],alarm=k[1],label=r["label"],kind=previous[k]["reported_type"],
                         common_root=struct[k]["main_directly_reaches_both"],location_query=answers[2*i],
                         named_format_query=answers[2*i+1],observed_prefix=r.get("observed_prefix"),
                         value_flow=r["status"]=="exact_flow",format_evidence=r.get("format_evidence")))
    return dict(scope="whole configured package, structurally ordered normal calls; not feasibility or taint",
                rows=rows,bitcode_sha256=sha(mod),worker_alarms_sha256=sha(o.target/"alarms.json"),
                ledger_sha256=sha(o.ledger),tool_sha256=sha(EXE))


def check_case(task):
    case,suite,flags,platform=task
    name,_,files,flaws=case
    row=dict(case=name,platform=platform)
    units=[Path(f) for f in files if f and Path(f).suffix in {".cpp",".c"}]
    if None in files or not units: return dict(row,status="missing_source")
    paths={Path(f).name:f for f in files}
    try:
        with tempfile.TemporaryDirectory() as tmp:
            objects=[]
            for i,u in enumerate(units):
                obj=Path(tmp)/f"{i}.bc"
                subprocess.run(["clang-10" if u.suffix==".c" else "clang++-10",*flags,"-I"+str(suite/"testcasesupport"),
                                "-DINCLUDEMAIN","-w","-O0","-Xclang","-disable-O0-optnone","-gline-tables-only",
                                "-emit-llvm","-c",u,"-o",obj],check=True,capture_output=True,timeout=45)
                objects.append(obj)
            bc=Path(tmp)/"linked.bc"
            subprocess.run(["llvm-link-10",*objects,"-o",bc],check=True,capture_output=True,timeout=45)
            promoted=Path(tmp)/"module.bc"
            subprocess.run(["opt-10","-mem2reg",bc,"-o",promoted],check=True,capture_output=True,timeout=45)
            fmt=dict(externs=FORMATS); inp=dict(externs=INPUTS)
            queries=[dict(driver_role=role,source=inp,sink=fmt) for role in ("bad","good")]
            queries.extend(dict(driver_role="bad",source=inp,sink=dict(fmt,file=paths[f],line=n))
                           for f,n,cwe in flaws if cwe==134)
            results=ask(promoted,queries)
            if not queries[2:] or any(r["status"]!="evaluated" for r in results):
                return dict(row,status="unresolved")
            return dict(row,status="evaluated",bad_any=results[0]["ordered"],good_any=results[1]["ordered"],
                        bad_annotated=any(r["ordered"] for r in results[2:]))
    except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as e:
        return dict(row,status="tool_error",tool=Path(e.cmd[0]).name,detail=str(getattr(e,"stderr",""))[-300:])


def juliet(o,out):
    suite=o.suite.resolve()
    cases,hashes=inventory(suite)
    with o.ledger.open() as f:
        ref={r["case"]:r for r in csv.DictReader(f,delimiter="\t")}
    with (o.ledger.parent/"summary.json").open() as f: baseline=json.load(f)
    if hashes["manifest"]!=baseline["manifest_sha256"]: raise ValueError("manifest changed")
    source_meta=None
    import sqlite3
    with sqlite3.connect(o.native_baseline.resolve().as_uri()+"?mode=ro",uri=True) as db:
        source_meta=json.loads(db.execute("select settings from meta where id=1").fetchone()[0])
    if any(hashes[k]!=source_meta[k] for k in hashes): raise ValueError("source tree changed")
    cases=[c for c in cases if c[1]==134]
    if len(cases)!=len(ref) or {c[0] for c in cases}!=set(ref): raise ValueError("not a full CWE-134 cohort")
    win=windows_flags(o.windows_sdk,out)
    with ProcessPoolExecutor(o.workers) as pool:
        rows=list(pool.map(check_case,((c,suite,win if ref[c[0]]["platform"]=="win64" else [],ref[c[0]]["platform"])
                                       for c in cases),chunksize=4))
    counts=Counter()
    for r in rows:
        counts[r["status"]]+=1
        if r["status"]=="evaluated":
            for key in ("bad_any","bad_annotated","good_any"): counts[key]+=r[key]
            b=ref[r["case"]]
            for k in ("bad","good"): r[k+"_flow"]=bool(int(b["after_"+k+"_either"]))
            counts["ordered_annotated_without_bad_flow"]+=r["bad_annotated"] and not r["bad_flow"]
            counts["bad_flow_without_ordered_annotated"]+=r["bad_flow"] and not r["bad_annotated"]
    return dict(scope="bad/good roots; modeled external input call before external format call, not a value-flow finding",
                tool_sha256=sha(EXE),hashes=hashes,baseline_sha256=sha(o.ledger),
                sdk_sha256=sha(o.windows_sdk/"packages.json"),counts=counts,rows=rows)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);sub=p.add_subparsers(dest="mode",required=True)
    a=sub.add_parser("debian");a.add_argument("target",type=Path)
    b=sub.add_parser("juliet");b.add_argument("suite",type=Path);b.add_argument("windows_sdk",type=Path)
    b.add_argument("native_baseline",type=Path);b.add_argument("--workers",type=int,default=8)
    for s in (a,b):
        s.add_argument("ledger",type=Path);s.add_argument("out",type=Path)
    o=p.parse_args();o.out.mkdir(parents=True,exist_ok=False)
    report=debian(o) if o.mode=="debian" else juliet(o,o.out)
    save(o.out/"results.json",report)
    print(report.get("counts",{}),"rows:",len(report["rows"]))
