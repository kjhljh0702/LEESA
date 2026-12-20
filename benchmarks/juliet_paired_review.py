"""Compare case IDs, not just two totals; never add a Windows retry twice."""
import argparse
from collections import Counter, defaultdict
from contextlib import closing
import json
from pathlib import Path
import sqlite3

from juliet_suite import digest


def read(directory):
    path=directory/"cases.sqlite3"
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro",uri=True)) as db:
        meta=json.loads(db.execute("SELECT settings FROM meta WHERE id=1").fetchone()[0])
        rows={k:json.loads(v) for k,v in db.execute("SELECT id,result FROM cases")}
    summary=json.loads((directory/"summary.json").read_text())
    if (len(rows)!=summary["attempted"] or any(k!=r["id"] for k,r in rows.items())):
        raise ValueError("ledger does not agree with completed summary")
    return meta,rows,summary


def observations(r):
    if r["status"]!="evaluated": return set()
    sites={tuple(s) for s in r["flaws"]}
    loc={s[:2] for s in sites}
    flags={"evaluated"}
    for kind in ("lifetime","arithmetic"):
        if sites.intersection(map(tuple,r["bad"][kind+"_sites"])): flags.add("typed_"+kind)
        if r["good"][kind+"_sites"]: flags.add("good_"+kind)
    if loc.intersection(map(tuple,r["bad"]["flow_sites"])): flags.add("bad_flow_at_line")
    if r["good"]["flow_sites"]: flags.add("good_flow")
    return flags


def review(baseline,trial,cwes):
    a,prev,base=read(baseline)
    b,after,test=read(trial)
    for k in ("backend","clang","manifest","source_tree","root","max_states"):
        if a[k]!=b[k]: raise ValueError("incompatible comparison: "+k)
    if base["attempted"]!=base["total"]["manifest"]: raise ValueError("incomplete baseline")
    windows=b.get("platform") in ("windows-gnu-x86_64","windows-gnu-i686")
    if windows:
        if cwes or digest(baseline/"cases.sqlite3")!=b["baseline_sha256"]:
            raise ValueError("wrong Windows recovery baseline or subset")
        expected={k for k,r in prev.items() if r["status"]=="build_error"}
    else:
        if not cwes: raise ValueError("specify complete CWE cohorts")
        expected={k for k,r in prev.items() if r["cwe"] in cwes}
    if not expected or expected!=set(after): raise ValueError("missing or extra cases")
    groups=defaultdict(Counter)
    paired=defaultdict(Counter)
    statuses=Counter()
    for k,new in after.items():
        old=prev[k]
        if new["cwe"]!=old["cwe"] or new["flaws"]!=old["flaws"]:
            raise ValueError("mismatched annotations: "+k)
        statuses[new["status"]]+=1
        c=groups[new["cwe"]]
        c["cases"]+=1
        before_flags,after_flags=observations(old),observations(new)
        for flag in before_flags|after_flags:
            state="retained" if flag in before_flags & after_flags else ("gained" if flag in after_flags else "lost")
            paired[flag][state]+=1
            c[flag+"_"+state]+=1
    result=dict(baseline_sha256=digest(baseline/"cases.sqlite3"),trial_sha256=digest(trial/"cases.sqlite3"),
                scope=("retry all "+a.get("platform","native")+" build failures under "+b["platform"]) if windows else "complete same-CWE cohorts",
                total=len(after),statuses=statuses,paired=paired,by_cwe=groups)
    if windows:
        result["distinct_cases_evaluated_on_at_least_one_platform"]=base["total"]["evaluated"]+statuses["evaluated"]
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for field in ("baseline","trial","output"): p.add_argument(field,type=Path)
    p.add_argument("--cwe",type=int,action="append",default=[])
    args=p.parse_args()
    result=review(args.baseline,args.trial,args.cwe)
    with args.output.open("x") as f:
        json.dump(result,f,indent=2,sort_keys=True)
        f.write("\n")
    print(json.dumps({k:v for k,v in result.items() if k!="by_cwe"},indent=2))
