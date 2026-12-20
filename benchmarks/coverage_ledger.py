"""Compare the same 405 annotated rows without turning source hints into flow hits."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path


def load(path, name):
    return json.loads((path / (name + ".json")).read_text())


def index(rows):
    result = {(r["package"], r["alarm"]): r for r in rows}
    if len(result) != len(rows):
        raise ValueError("duplicate alarm ID")
    return result


def compare(base, final, inventory):
    a, b, src = [index(load(d, "alarms")) for d in (base, final, inventory)]
    if load(base, "summary")["gt_sha256"] != load(final, "summary")["gt_sha256"]:
        raise ValueError("not the same GT")
    if load(inventory, "summary")["input_ledger_sha256"] != hashlib.sha256((final/"alarms.json").read_bytes()).hexdigest():
        raise ValueError("source inventory refers to another native run")
    if set(a) != set(b) or set(b) != set(src) or len(b) != 405:
        raise ValueError("not the same 405 IDs")
    ledger = []
    for key, old in a.items():
        r, s = b[key], src[key]
        if not (old["label"] == r["label"] == s["label"]):
            raise ValueError("changed label")
        endpoints = [r[k] for k in ("source", "sink")]
        orig = [old[k] for k in ("source", "sink")]
        if endpoints != orig and not (key[0] == "tome" and r.get("original_ends") == orig
                                      and [p[1] for p in orig] == [p[1] for p in endpoints]):
            raise ValueError("untracked endpoint change")
        if r["status"] in {"worker_error", "worker_timeout"}:
            raise ValueError("incomplete worker run")
        exact = r["status"] == "exact_flow"
        hint = bool(s["sink_signals"])
        ledger.append(dict(package=key[0], alarm=key[1], gt_true=r["label"],
                           old_search=int(bool(old.get("analysis_ran"))), old_exact=int(old["status"]=="exact_flow"),
                           search=int(bool(r.get("analysis_ran"))), first_exact=int(bool(r.get("first_pass_exact"))),
                           exact=int(exact), native_status=r["status"], source_status=s["source_status"],
                           source_location=s.get("source_location"), sink_location=s.get("sink_location"),
                           hint=int(hint), evidence="flow" if exact else "syntax_only" if hint else "neither"))
    if Counter(r["gt_true"] for r in ledger) != {0:51, 1:354}:
        raise ValueError("unexpected GT distribution")
    return ledger


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("baseline", "final", "inventory", "output"):
        p.add_argument(arg, type=Path)
    args=p.parse_args()
    rows=compare(args.baseline, args.final, args.inventory)
    with args.output.open("x") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)
    for label in (1,0):
        group=[r for r in rows if r["gt_true"]==label]
        print("GT",label,dict(Counter(r["evidence"] for r in group)),
              "gained",sum(r["exact"]>r["old_exact"] for r in group),
              "lost",sum(r["exact"]<r["old_exact"] for r in group),
              "retry only",sum(r["exact"]>r["first_exact"] for r in group))


if __name__=="__main__": main()
