"""A/B lifetime evidence with identical case sources, support body, roots and budgets."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import subprocess
from juliet_suite import ROOT, analyze, digest, inventory
from juliet_lifetime_coordinates import classify
from backends import engine_for


def measure(task):
    base=analyze(task)
    trial=analyze(task,callee_uses=True)
    row=dict(case=task[0][0],cwe=task[0][1],control_status=base["status"],trial_status=trial["status"])
    if base["status"]!=trial["status"] or base["flaws"]!=trial["flaws"]:
        raise ValueError("unpaired run: "+row["case"])
    if base["status"]!="evaluated": return row
    annotations=set(map(tuple,trial["flaws"]))
    for side in ("bad","good"):
        before,after=base[side],trial[side]
        calls=after["callee_uses"]
        row[side]=dict(control=classify(annotations,before),trial_original=classify(annotations,after),
                       control_warn=bool(before["lifetime_sites"]),trial_original_warn=bool(after["lifetime_sites"]),
                       matched_kinds=sorted({k for _,_,f,n,_,_,_,k in calls if (f,n,416) in annotations}),
                       any_callee=bool(calls),witnesses=calls)
    return row


def tally(rows):
    ok=[r for r in rows if r["control_status"]==r["trial_status"]=="evaluated"]
    return dict(total=len(rows),paired=len(ok),baseline_bad=Counter(r["bad"]["control"] for r in ok),
                retained_original_bad=sum(r["bad"]["control"]!="unmatched" and
                    r["bad"]["control"]==r["bad"]["trial_original"] for r in ok),
                base_category_changed=sum(r["bad"]["control"]!=r["bad"]["trial_original"] for r in ok),
                additional_bad=Counter("+".join(r["bad"]["matched_kinds"]) for r in ok
                    if r["bad"]["control"]==r["bad"]["trial_original"]=="unmatched" and r["bad"]["matched_kinds"]),
                good_before=sum(r["good"]["control_warn"] for r in ok),
                good_after=sum(r["good"]["trial_original_warn"] or r["good"]["any_callee"] for r in ok),
                supported_after=sum(r["bad"]["trial_original"]!="unmatched" or bool(r["bad"]["matched_kinds"]) for r in ok))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--suite",type=Path,default=ROOT.parent/"JulietDB/C")
    p.add_argument("--workers",type=int,default=6)
    opt=p.parse_args()
    suite=opt.suite.resolve()
    cases,inputs=inventory(suite)
    corpus=[c for c in cases if c[1] in (415,416)]
    engine_for("native")
    import leesa_native
    opt.output.mkdir(parents=True,exist_ok=False)
    support=(opt.output/"suite-io.bc").resolve()
    io=suite/"testcasesupport/io.c"
    subprocess.run(["clang-10","-I"+str(io.parent),"-DINCLUDEMAIN","-w","-O0","-Xclang","-disable-O0-optnone",
                    "-gline-tables-only","-emit-llvm","-c",str(io),"-o",str(support)],check=True)
    tasks=[(c,suite,"native",10000,(),support,False,True,True) for c in corpus]
    with ProcessPoolExecutor(opt.workers) as pool:
        rows=list(pool.map(measure,tasks,chunksize=4))
    summary=dict(inputs=inputs,io_sha256=digest(io),support_sha256=digest(support),max_states=10000,
                 engine_sha256=digest(ROOT/"engine.py"),binary_sha256=digest(Path(leesa_native.__file__)),
                 ir_dump_sha256=digest(ROOT/"build/ir-dump"),**tally(rows),
                 by_cwe={c:tally([r for r in rows if r["cwe"]==c]) for c in (415,416)})
    for name,v in (("cases",rows),("summary",summary)):
        (opt.output/(name+".json")).write_text(json.dumps(v,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
