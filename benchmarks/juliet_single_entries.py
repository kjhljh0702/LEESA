"""Measure available roots without using them as paired cases or imputing a good result."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import sqlite3

from juliet_suite import analyze, digest, inventory, windows_flags
from debian_corpus import ROOT, save


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("native",type=Path)
    p.add_argument("windows",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--windows-sdk",type=Path,required=True)
    p.add_argument("--suite",type=Path,default=ROOT.parent/"JulietDB/C")
    p.add_argument("--workers",type=int,default=8)
    a=p.parse_args()
    suite=a.suite.resolve()
    cases,hashes=inventory(suite)
    cases={c[0]:c for c in cases}
    a.output.mkdir(parents=True,exist_ok=False)
    flags=windows_flags(a.windows_sdk,a.output)
    tasks=[]
    prev={}
    baseline={}
    for plat,path in (("native",a.native),("windows-gnu-x86_64",a.windows)):
        path=path/"cases.sqlite3"
        baseline[plat]=digest(path)
        with sqlite3.connect(path.resolve().as_uri()+"?mode=ro",uri=True) as db:
            settings=json.loads(db.execute("select settings from meta where id=1").fetchone()[0])
            if (settings.get("platform","native")!=plat or settings["root"]!=str(suite)
                    or any(settings[k]!=v for k,v in hashes.items())):
                raise ValueError("incompatible input ledger")
            count=db.execute("select count(*) from cases").fetchone()[0]
            if count!=json.loads((path.parent/"summary.json").read_text())["total"]["manifest"]:
                raise ValueError("baseline did not finish")
            if plat!="native" and (settings["sdk_receipt"]!=digest(a.windows_sdk/"packages.json")
                                   or settings["baseline_sha256"]!=baseline["native"]):
                raise ValueError("incompatible Windows retry")
            for value, in db.execute("select result from cases"):
                r=json.loads(value)
                if r["status"]!="wrapper_unresolved": continue
                ident=r["id"]
                if ident in prev or ident not in cases: raise ValueError("duplicate or missing case")
                prev[ident]=(plat,r["entries"])
                tasks.append((cases[ident],suite,settings["backend"],settings["max_states"],
                              flags if plat!="native" else [],None,True))
    totals=Counter()
    warnings=Counter()
    with (a.output/"cases.jsonl").open("x") as out, ProcessPoolExecutor(a.workers) as pool:
        for r in pool.map(analyze,tasks):
            plat,entries=prev[r["id"]]
            if r.get("entries")!=entries: raise ValueError("entry identity changed")
            r["platform"]=plat
            totals[r["status"]]+=1
            if r["status"]=="bad_only":
                sites={tuple(v) for v in r["flaws"]}
                for typ in ("arithmetic","lifetime"):
                    warnings[typ+"_at_typed_flaw"]+=bool(sites.intersection(map(tuple,r["bad"][typ+"_sites"])))
                warnings["flow_at_flaw_line"]+=bool({v[:2] for v in sites}.intersection(map(tuple,r["bad"]["flow_sites"])))
            out.write(json.dumps(r)+"\n")
    result=dict(eligible=len(prev),statuses=totals,bad_only=warnings,baseline_sha256=baseline,
                scope="single driver root only, never a good/bad pair")
    save(a.output/"summary.json",result)
    print(json.dumps(result,indent=2))


if __name__=="__main__": main()
