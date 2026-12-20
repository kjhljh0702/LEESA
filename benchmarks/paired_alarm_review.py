"""Join two completed development runs to alarm types for reporting only."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path

from compare_recovery import read_run, data, indexed, same, tally
from debian_corpus import DB


def check_coordinates(result, record):
    contexts = record["source_contexts"]
    expected = []
    for role in ("gt_source", "gt_sink"):
        item, = (c for c in contexts if c["role"] == role)
        expected.append([str(Path(item["resolved_path"]).resolve()), int(item["line"])])
    actual = [result["source"], result["sink"]]
    original = result.get("original_ends", actual)
    if expected != original or any(a[1] != e[1] for a,e in zip(actual,expected)):
        raise ValueError("result does not refer to original GT coordinates")
    if actual != original:
        root = Path(result["root"]).resolve()
        for (name,_),key in zip(actual,("src","sink")):
            if (root/record["gt"][key]["file"]).resolve() != Path(name) or root not in Path(name).parents:
                raise ValueError("incompatible replacement source revision")


def evidence_stage(r):
    status=r["status"]
    if status=="exact_flow":
        return "exact_flow"
    if status not in ("no_endpoint_ir","no_direct_endpoint_rule","bounded_no_match","no_modeled_flow"):
        return status
    for suffix,prefix in (("ir","missing_ir"),("rule","missing_direct_rule"),("visited","not_visited")):
        missing=[role for role in ("source","sink") if not r[role+"_"+suffix]]
        if missing:
            return prefix+"_"+("_and_".join(missing))
    return "both_visited_without_modeled_flow"


def join_source_inventory(directory, run, ledger):
    metadata=data(directory,"summary")
    digest=hashlib.sha256((run/"alarms.json").read_bytes()).hexdigest()
    if metadata["input_ledger_sha256"]!=digest:
        raise ValueError("source inventory is from another run")
    source=indexed(data(directory,"alarms"))
    if set(source)!={(r["package"],r["alarm"]) for r in ledger}:
        raise ValueError("source and flow inventories have different IDs")
    counts=Counter()
    for r in ledger:
        s=source[r["package"],r["alarm"]]
        if (s["label"]!=int(r["gt"]=="true") or s["native_status"]!=r["status"] or
                s["native_search"]!=r["searched"]):
            raise ValueError("source inventory row is inconsistent with flow ledger")
        r.update(source_check=s["source_status"],source_form=s.get("source_location",""),
                 sink_form=s.get("sink_location",""),pair_context=s.get("pair_context",""),
                 sink_syntax_signal=bool(s["sink_signals"]) if s["sink_signals"] is not None else "")
        r["sink_format_forms"]=";".join(s.get("sink_format_forms",[]))
        counts[s["source_status"]]+=1
    return dict(counts)


def review(before, after, gt, ledger=None):
    payload = gt.read_bytes()
    digest = hashlib.sha256(payload).hexdigest()
    if any(data(d,"summary")["gt_sha256"] != digest for d in (before,after)):
        raise ValueError("benchmark hash mismatch")
    a,b = read_run(before),read_run(after)
    records = json.loads(payload)["records"]
    if len(records)!=405 or len(a)!=405 or a.keys()!=b.keys():
        raise ValueError("comparison requires both complete runs")
    groups = defaultdict(Counter)
    stages = defaultdict(lambda: defaultdict(Counter))
    unsearched = Counter()
    changed, seen = [],set()
    for row in records:
        key = row["package"],row["alarm_index"]
        if key in seen or key not in a or not same(a[key],b[key]) or row["gt"]["label"]!=a[key]["label"]:
            raise ValueError("duplicate or incompatible alarm")
        for run in (a,b):
            check_coordinates(run[key],row)
        seen.add(key)
        gt_class = "true" if a[key]["label"] else "false"
        kind = row["infer"]["qualifier"] or "(unspecified)"
        c = groups[kind]
        c[gt_class+"_total"] += 1
        old,new = (run[key]["status"]=="exact_flow" for run in (a,b))
        c[gt_class+"_before_exact"] += old
        c[gt_class+"_after_exact"] += new
        stage=evidence_stage(b[key])
        stages[kind][gt_class][stage]+=1
        if not b[key].get("analysis_ran"):
            unsearched[b[key]["status"]]+=1
        if ledger is not None:
            r=b[key]
            # A missing audit is different from an audited search with no ordered prefix.
            prefix=r.get("observed_prefix")
            ledger.append(dict(package=key[0],alarm=key[1],gt=gt_class,reported_type=kind,
                               previous_status=a[key]["status"],status=r["status"],evidence_stage=stage,
                               searched=bool(r.get("analysis_ran")),source_ir=bool(r.get("source_ir")),
                               sink_ir=bool(r.get("sink_ir")),source_visited=bool(r.get("source_visited")),
                               sink_visited=bool(r.get("sink_visited")),exact_flow=new,
                               ordered_locations="" if prefix is None else "ordered_locations" in prefix,
                               ordered_active_endpoints="" if prefix is None else "ordered_active_endpoints" in prefix,
                               format_operand_evidence=";".join(r["format_evidence"]) if r.get("format_evidence") is not None else "",
                               source_revision=r.get("source_revision","")))
        if old!=new:
            changed.append(dict(package=key[0],alarm=key[1],label=gt_class,qualifier=kind,
                                before=a[key]["status"],after=b[key]["status"]))
    return dict(gt_sha256=digest,before=tally(a.values()),after=tally(b.values()),
                by_reported_type=groups,stages_by_reported_type=stages,without_search=unsearched,
                changed_exact=changed)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("before",type=Path)
    p.add_argument("after",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--gt",type=Path,default=DB)
    p.add_argument("--tsv",type=Path,help="also write a row for every GT ID, including failures")
    p.add_argument("--source-inventory",type=Path,help="optional build-free check of this exact after ledger")
    o=p.parse_args()
    ledger=[]
    result=review(o.before,o.after,o.gt,ledger)
    if o.source_inventory:
        result["source_check"]=join_source_inventory(o.source_inventory,o.after,ledger)
    with o.output.open("x") as f:
        json.dump(result,f,indent=2)
        f.write("\n")
    if o.tsv:
        with o.tsv.open("x",newline="") as f:
            writer=csv.DictWriter(f,fieldnames=list(ledger[0]),delimiter="\t")
            writer.writeheader()
            writer.writerows(ledger)
