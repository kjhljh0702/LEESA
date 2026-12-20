"""Pair complete runs by immutable GT identity; optional supplements replace entire packages."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
from debian_corpus import group_units

def data(d,n):
    return json.loads((d/(n+".json")).read_text())

def indexed(rows):
    ret={(r["package"],r["alarm"]):r for r in rows}
    if len(ret)!=len(rows): raise ValueError("duplicate package/alarm")
    return ret

def read_run(d):
    r=indexed(data(d,"alarms"))
    if any(x["status"] in ("worker_error","worker_timeout") for x in r.values()):
        raise ValueError("incomplete run: "+str(d))
    return r

def same(a,b):
    return all(a[k]==b[k] for k in ("label","source","sink","root"))

def tally(rows):
    rows=list(rows)
    return dict(n=len(rows),searched=sum(bool(r.get("analysis_ran")) for r in rows),
                both_endpoint_ir=sum(bool(r.get("source_ir") and r.get("sink_ir")) for r in rows),
                both_endpoint_locations_visited=sum(bool(r.get("source_visited") and r.get("sink_visited")) for r in rows),
                exact_true=sum(r["status"]=="exact_flow" and r["label"]==1 for r in rows),
                exact_false=sum(r["status"]=="exact_flow" and r["label"]==0 for r in rows),
                compile_error=sum(r["status"]=="compile_error" for r in rows))

def combined_evidence(flow, size, syntax):
    if flow:
        return "exact_local_size_bounded" if size=="bounded_local_size" else "exact_flow"
    return "sink_syntax_only" if syntax else "no_positive_evidence"

def size_annotations(run, bounds):
    expect={f:hashlib.sha256((run/f).read_bytes()).hexdigest() for f in ("alarms.json","modules.json","builds.json")}
    if data(bounds,"summary").get("input_sha256")!=expect: raise ValueError("size evidence has different build or flow inputs")
    return indexed(data(bounds,"alarms"))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("base","wide","audit","prune","bounds","output"): p.add_argument(k,type=Path)
    p.add_argument("--source-inventory",required=True,type=Path)
    p.add_argument("--standard",type=Path,help="complete independent run with the original exploration budget")
    p.add_argument("--replace-package",type=Path,nargs=2,metavar=("RUN","BOUNDS"),action="append",default=[])
    o=p.parse_args()
    dirs=[o.base,o.wide,o.audit,o.prune]
    base,wide,audit,prune=runs=[read_run(d) for d in dirs]
    if len({data(d,"summary")["gt_sha256"] for d in dirs+[r for r,b in o.replace_package]+([o.standard] if o.standard else [])})!=1: raise ValueError("different GT")
    if len(base)!=405 or Counter(r["label"] for r in base.values())!={0:51,1:354}: raise ValueError("wrong benchmark")
    standard=read_run(o.standard) if o.standard else None
    for run in runs[1:]+([standard] if standard is not None else []):
        if run.keys()!=base.keys() or any(not same(base[k],r) for k,r in run.items()): raise ValueError("not paired")
    local=size_annotations(o.prune,o.bounds)
    if local.keys()!=prune.keys(): raise ValueError("unpaired size annotations")
    src=indexed(data(o.source_inventory,"alarms"))
    if (src.keys()!=prune.keys() or data(o.source_inventory,"summary")["input_ledger_sha256"]
            !=hashlib.sha256((o.prune/"alarms.json").read_bytes()).hexdigest()):
        raise ValueError("source inventory refers to another run")
    effective=dict(prune)
    origin={k:o.prune for k in prune}
    for d,bd in o.replace_package:
        sub=read_run(d)
        annotations=size_annotations(d,bd)
        selection=set(data(d,"summary")["package_selection"])
        if not selection or set(sub)!={k for k in base if k[0] in selection} or sub.keys()!=annotations.keys(): raise ValueError("incomplete package")
        for k,r in sub.items():
            if not same(prune[k],r) or origin[k]!=o.prune: raise ValueError("incompatible replacement")
            effective[k],origin[k]=r,d
            local[k]=annotations[k]
    ledger=[]
    for k,r in effective.items():
        b=local[k]
        s=src[k]
        if b["gt"]!=r["label"] or b["flow"]!=(r["status"]=="exact_flow") or s["label"]!=r["label"]:
            raise ValueError("size annotations not from specified run")
        a=audit[k]
        ledger.append(dict(package=k[0],alarm=k[1],gt=r["label"],base=base[k]["status"],
                           standard=standard[k]["status"] if standard is not None else "",
                           wider=wide[k]["status"],audit=a["status"],prune=prune[k]["status"],
                           effective=r["status"],searched=bool(r.get("analysis_ran")),run=origin[k].name,
                           source_visited=bool(r.get("source_visited")),sink_visited=bool(r.get("sink_visited")),
                           both_endpoint_ir=bool(r.get("source_ir") and r.get("sink_ir")),
                           audit_witnesses=";".join(a.get("observed_witnesses",[])),
                           source_inspection=s["source_status"],source_location=s.get("source_location"),pair_context=s.get("pair_context"),
                           sink_location=s.get("sink_location"),sink_syntax=bool(s["sink_signals"]),
                           size_assessment=b["assessment"],evidence=combined_evidence(
                               b["flow"],b["assessment"],s["sink_signals"])))
    o.output.mkdir(parents=True,exist_ok=False)
    with (o.output/"alarms.tsv").open("w") as f:
        w=csv.DictWriter(f,fieldnames=list(ledger[0]),delimiter="\t")
        w.writeheader()
        w.writerows(ledger)
    # Report the exact compiler diagnostic for each affected row, not just the
    # first missing header across multiple TUs. No re-interpretation as negative.
    blocked=[]
    for d in sorted(set(origin.values())):
        b=data(d,"builds")
        rr=[dict((f,r[f]) for f in ("root","package","alarm","source","sink")) for k,r in effective.items()
            if origin[k]==d and r["status"]=="compile_error"]
        groups,_=group_units(rr,paired_headers=True)
        for units,members in groups.items():
            errs={str(u):b[str(u)].get("error",b[str(u)].get("status")) for u in units if not b[str(u)]["ok"]}
            if not errs: raise ValueError("unexplained build failure")
            for r in members: blocked.append(dict(package=r["package"],alarm=r["alarm"],errors=errs))
    if len(blocked)!=sum(r["status"]=="compile_error" for r in effective.values()): raise ValueError("missing failure")
    (o.output/"compiler_blockers.json").write_text(json.dumps(blocked,indent=2)+"\n")
    m=data(o.prune,"modules")
    result=dict(stages={n:tally(r.values()) for n,r in zip(("baseline","wider","audit","prune","package_replacement"),runs+[effective])},
                witnesses={str(gt):dict(Counter(",".join(r["observed_witnesses"]) for r in audit.values()
                                               if r["status"]=="exact_flow" and r["label"]==gt)) for gt in (1,0)},
                pruned_branches=sum(x.get("interval_pruned",0)+x.get("retry_interval_pruned",0) for x in m),
                by_gt_exact_gained_lost={str(gt):[sum(r["status"]=="exact_flow" and base[k]["status"]!="exact_flow" for k,r in effective.items() if r["label"]==gt),
                                                  sum(r["status"]!="exact_flow" and base[k]["status"]=="exact_flow" for k,r in effective.items() if r["label"]==gt)] for gt in (1,0)},
                blocked_packages=dict(Counter(r["package"] for r in blocked)),replacements=[d.name for d,bd in o.replace_package],
                source_inspection=dict(Counter(r["source_inspection"] for r in ledger)),
                source_context_without_search=dict(Counter(r["pair_context"] for r in ledger if not r["searched"])),
                evidence_by_gt={str(gt):dict(Counter(r["evidence"] for r in ledger if r["gt"]==gt)) for gt in (1,0)},
                without_search=dict(Counter(r["effective"] for r in ledger if not r["searched"])))
    if standard is not None:
        result["stages"]["standard_repaired"]=tally(standard.values())
        result["wide_vs_standard_exact_by_gt"]={str(gt):dict(Counter(
            "both" if r["effective"]==r["standard"]=="exact_flow" else
            "wide_only" if r["effective"]=="exact_flow" else "standard_only"
            for r in ledger if r["gt"]==gt and "exact_flow" in (r["effective"],r["standard"]))) for gt in (1,0)}
    (o.output/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))

if __name__=="__main__": main()
