"""Paired compiler-representation test over every native 01 case in seven manifest families."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from juliet_suite import ROOT, analyze, digest, inventory, windows_flags

CWES={78,121,134,190,191,415,416}


def score(row):
    if row["status"]!="evaluated":
        return dict(status=row["status"],diagnostic=row.get("diagnostic"))
    flaws=set(map(tuple,row["flaws"]))
    def typed(side):
        return {tuple(s) for k in ("lifetime_sites","arithmetic_sites","format_cell_sites")
                for s in row[side][k]}
    return dict(status="evaluated",bad_typed=bool(typed("bad") & flaws),
                good_typed=bool(typed("good")),
                bad_flow=bool({tuple(s) for s in row["bad"]["flow_sites"]} & {s[:2] for s in flaws}),
                good_flow=bool(row["good"]["flow_sites"]),
                cuts={role:row[role]["cuts"] for role in ("bad","good")})


def pair(task):
    return dict(case=task[0][0],cwe=task[0][1],
                promoted=score(analyze(task)),emitted=score(analyze(task,promote=False)))


def summarize(rows):
    paired=[r for r in rows if r["promoted"]["status"]==r["emitted"]["status"]=="evaluated"]
    counts={}
    for measure in ("bad_typed","good_typed","bad_flow","good_flow"):
        counts[measure]=dict(promoted=sum(r["promoted"][measure] for r in paired),
                             emitted=sum(r["emitted"][measure] for r in paired),
                             gained=sum(not r["promoted"][measure] and r["emitted"][measure] for r in paired),
                             lost=sum(r["promoted"][measure] and not r["emitted"][measure] for r in paired))
    return dict(total=len(rows),paired=len(paired),outcomes=counts,
                statuses=Counter(r["promoted"]["status"]+"/"+r["emitted"]["status"] for r in rows))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--suite",type=Path,default=ROOT.parent/"JulietDB/C")
    p.add_argument("--workers",type=int,default=4)
    p.add_argument("--recover-from",type=Path,help="retry only joint native build failures, on Win64 in both arms")
    p.add_argument("--windows-sdk",type=Path)
    args=p.parse_args()
    if bool(args.recover_from)!=bool(args.windows_sdk): p.error("supply both native results and Windows SDK")
    suite=args.suite.resolve()
    cases,inputs=inventory(suite)
    cohort=[c for c in cases if c[1] in CWES and c[0].endswith(("_01.c","_01.cpp"))]
    if set(c[1] for c in cohort)!=CWES: raise ValueError("missing family")
    args.output.mkdir(parents=True,exist_ok=False)
    retained=[]
    flags=()
    extra={}
    if args.recover_from:
        before=json.loads((args.recover_from/"summary.json").read_text())
        prior=json.loads((args.recover_from/"cases.json").read_text())
        if (before["inputs"]!=inputs or "recovery" in before or before["max_states"]!=10000 or
            before["engine_sha256"]!=digest(ROOT/"engine.py") or len(prior)!=len(cohort) or
            {r["case"] for r in prior}!={c[0] for c in cohort}):
            raise ValueError("incompatible native cohort")
        failed={r["case"] for r in prior if r["promoted"]["status"]==r["emitted"]["status"]=="build_error"}
        retained=[dict(r,platform="host") for r in prior if r["case"] not in failed]
        cohort=[c for c in cohort if c[0] in failed]
        flags=windows_flags(args.windows_sdk,args.output)
        extra["recovery"]=dict(native_cases_sha256=digest(args.recover_from/"cases.json"),retried=len(cohort),
                               sdk_sha256=digest(args.windows_sdk/"packages.json"),
                               overlay_sha256=digest(args.output/"windows-headers.vfs.json"))
    tasks=[(c,suite,"native",10000,flags,None,False,True,True) for c in cohort]
    with ProcessPoolExecutor(args.workers) as pool:
        rows=list(pool.map(pair,tasks,chunksize=2))
    if args.recover_from: rows=retained+[dict(r,platform="win64") for r in rows]
    result=dict(inputs=inputs,scope="all C/C++ 01 variants in 7 specified CWEs; same platform in both arms",
                max_states=10000,engine_sha256=digest(ROOT/"engine.py"),
                **extra,**summarize(rows),by_cwe={c:summarize([r for r in rows if r["cwe"]==c]) for c in sorted(CWES)})
    for n,v in (("summary",result),("cases",rows)):
        (args.output/(n+".json")).write_text(json.dumps(v,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="by_cwe"},indent=2))
