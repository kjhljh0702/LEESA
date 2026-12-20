"""Keep terminal-line detection distinct from an annotation on the first release."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from juliet_suite import ROOT, analyze, inventory, digest


def classify(annotations,role):
    flaws=set(map(tuple,annotations))
    terminals=set(map(tuple,role["lifetime_sites"]))
    pairs={tuple(r) for r in role["lifetime_pairs"]}
    if any((b,m,c) not in terminals for _,_,b,m,c in pairs):
        raise ValueError("paired terminal not in the original detector output")
    if terminals & flaws: return "terminal"
    if any((a,n,c) in flaws for a,n,b,m,c in pairs): return "first_release_only"
    return "unmatched"


def measure(task):
    r=analyze(task)
    row=dict(case=r["id"],cwe=r["cwe"],status=r["status"])
    if r["status"]=="evaluated":
        row.update(bad=classify(r["flaws"],r["bad"]),good_warning=bool(r["good"]["lifetime_sites"]),
                   bad_event=bool(r["bad"]["lifetime_sites"]),good=classify(r["flaws"],r["good"]),
                   bad_cuts=r["bad"]["cuts"],good_cuts=r["good"]["cuts"],
                   flaws=r["flaws"],bad_events=r["bad"]["lifetime_pairs"],good_events=r["good"]["lifetime_pairs"])
    else: row["diagnostic"]=r.get("diagnostic")
    return row


def tally(rows):
    ok=[r for r in rows if r["status"]=="evaluated"]
    return dict(total=len(rows),paired=len(ok),bad_positions=Counter(r["bad"] for r in ok),
                bad_event_at_other_locations=sum(r["bad_event"] and r["bad"]=="unmatched" for r in ok),
                good_warning=sum(r["good_warning"] for r in ok),build_status=Counter(r["status"] for r in rows))


def check_pair(before,after):
    def identity(r):
        return r["case"],r["cwe"],r["status"],tuple(map(tuple,r.get("flaws",())))
    if identity(before)!=identity(after):
        raise ValueError("incompatible case: "+after["case"])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--suite",type=Path,default=ROOT.parent/"JulietDB/C")
    p.add_argument("--workers",type=int,default=6)
    p.add_argument("--max-states",type=int,default=10000)
    p.add_argument("--compare-to",type=Path)
    o=p.parse_args()
    if min(o.max_states,o.workers)<1: p.error("positive budget and worker count required")
    suite=o.suite.resolve()
    cases,inputs=inventory(suite)
    selected=[c for c in cases if c[1] in (415,416)]
    if {c[1] for c in selected}!={415,416}: raise ValueError("missing cohort")
    o.output.mkdir(parents=True,exist_ok=False)
    with ProcessPoolExecutor(o.workers) as pool:
        results=list(pool.map(measure,[(c,suite,"native",o.max_states,(),None,False,True,True) for c in selected],chunksize=4))
    (o.output/"cases.json").write_text(json.dumps(results,indent=2)+"\n")
    summary=dict(inputs=inputs,engine_sha256=digest(ROOT/"engine.py"),max_states=o.max_states,**tally(results),
                 by_cwe={c:tally([r for r in results if r["cwe"]==c]) for c in (415,416)},
                 scope="Host build; no nearest-line match. First-release match requires a later lifetime event on the same modeled object and path.")
    if o.compare_to:
        base=json.loads((o.compare_to/"summary.json").read_text())
        old_rows=json.loads((o.compare_to/"cases.json").read_text())
        before={r["case"]:r for r in old_rows}
        if (base["inputs"]!=inputs or base["engine_sha256"]!=summary["engine_sha256"] or len(before)!=len(old_rows)
            or before.keys()!={r["case"] for r in results}):
            raise ValueError("not the same lifetime cohort and engine")
        transitions=Counter()
        good=Counter()
        for r in results:
            a=before[r["case"]]
            check_pair(a,r)
            if r["status"]=="evaluated":
                transitions[a["bad"]+" -> "+r["bad"]]+=1
                good[str(a["good_warning"])+" -> "+str(r["good_warning"])]+=1
        summary["paired_change"]=dict(prior_sha256=digest(o.compare_to/"cases.json"),prior_budget=base["max_states"],
                                      bad=transitions,good_warning=good)
    (o.output/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
