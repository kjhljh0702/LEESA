"""Rank the fixed development ledger by evidence strength, without breaking score ties."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path


def load(path):
    return json.loads(path.read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def indexed(rows):
    result = {(r["package"], r["alarm"]): r for r in rows}
    if len(result) != len(rows):
        raise ValueError("duplicate alarm identity")
    return result


def tier(flow, size_warning, format_warning, syntax):
    if flow == "exact_flow" or size_warning or format_warning:
        return 2
    # Do not use a source pattern to bridge processes or re-introduce dead build inputs.
    if syntax and flow not in ("absent_from_mlock_executable", "separate_executables"):
        return 1
    return 0


def metrics(pairs):
    groups = defaultdict(Counter)
    for score, label in pairs:
        groups[score][label] += 1
    pos = sum(g[1] for g in groups.values())
    neg = sum(g[0] for g in groups.values())
    if not pos or not neg:
        raise ValueError("need both labels")
    tp = fp = auc = ap = 0
    thresholds = []
    for score, g in sorted(groups.items(), reverse=True):
        p, n = g[1], g[0]
        auc += (tp + p / 2) * n
        tp += p
        fp += n
        ap += p / pos * tp / (tp + fp)
        thresholds.append(dict(min_tier=score, true_flagged=tp, false_flagged=fp,
                               review_count=tp+fp, precision=tp/(tp+fp), recall=tp/pos))
    return dict(auc=auc/(pos*neg), average_precision=ap, thresholds=thresholds)


def report(run, compiled, source, out):
    native = indexed(load(run/"alarms.json"))
    cc = indexed(load(compiled/"alarms.json"))
    src = indexed(load(source/"alarms.json"))
    flow_hash = digest(run/"alarms.json")
    if not (len(native) == 405 and native.keys() == cc.keys() == src.keys()
            and load(source/"summary.json")["input_ledger_sha256"] == flow_hash
            and load(compiled.parent/"summary.json")["flow_ledger_sha256"] == flow_hash
            and load(compiled/"summary.json")["parent_sha256"] == digest(compiled.parent/"alarms.json")):
        raise ValueError("evaluation cohorts or build receipts do not match")
    rows = []
    for key, c in cc.items():
        f, s = native[key], src[key]
        if not (c["gt"] == s["label"] == f["label"] in (0,1)
                and c["flow_status"] == s["native_status"] == f["status"]
                and list(f["sink"]) == [c["file"], c["line"]]
                and s["source_status"] == c["source_check"] == "inspected"
                and c["search_ran"] == s["native_search"] == bool(f.get("analysis_ran"))):
            raise ValueError(f"mismatched evidence for {key}")
        syntax = sorted({kind for _,kind in s["sink_signals"]})
        size, fmt = bool(c.get("gcc_warnings")), bool(c.get("gcc_format_security"))
        score = tier(c["flow_status"], size, fmt, syntax)
        rows.append(dict(package=key[0], alarm=key[1], source_inspected=True,
                         source_in_function=s["source_location"]=="function_definition",
                         sink_in_function=s["sink_location"]=="function_definition",
                         compiler_status=c["gcc_status"], flow_search=c["search_ran"],
                         flow_status=c["flow_status"], write_warning=size, format_security=fmt,
                         syntax=";".join(syntax), tier=score, gt=c["gt"], qualifier=c["qualifier"]))
    summary = dict(rows=len(rows), source_inspected=len(src), flow_searched=sum(r["flow_search"] for r in rows),
                   no_search=Counter(r["flow_status"] for r in rows if not r["flow_search"]),
                   run_sha256=flow_hash, compiler_alarms_sha256=digest(compiled/"alarms.json"),
                   source_alarms_sha256=digest(source/"alarms.json"),
                   baseline=metrics((int(r["flow_status"]=="exact_flow" or r["write_warning"]),r["gt"]) for r in rows),
                   tiered=metrics((r["tier"],r["gt"]) for r in rows),
                   true_below_review_by_type=Counter(r["qualifier"] for r in rows if r["gt"] and r["tier"]==0),
                   true_below_review_by_native_status=Counter(r["flow_status"] for r in rows if r["gt"] and r["tier"]==0),
                   scope="Exact-coordinate review of known alarm IDs; syntax-only tier is not a detected defect.")
    out.mkdir(parents=True,exist_ok=False)
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    with (out/"ledger.tsv").open("w",newline="") as stream:
        writer=csv.DictWriter(stream,fieldnames=rows[0],delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)
    print(json.dumps(summary,indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("native","compiled","source","output"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    report(args.native,args.compiled,args.source,args.output)
