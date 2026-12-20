"""Compare two build profiles without changing the GT, analyzer or search budget."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path


def load(directory, name):
    return json.loads((directory / name).read_text())


def ledger(rows):
    indexed = {(r["package"], r["alarm"]): r for r in rows}
    if len(indexed) != len(rows):
        raise ValueError("duplicate alarm identity")
    return indexed


def compare(before, after):
    first, last = (load(d, "summary.json") for d in (before, after))
    for field in ("gt_sha256", "budget", "backend", "scope", "rows", "sdk_dirs"):
        if first[field] != last[field]:
            raise ValueError("incompatible runs: " + field)
    def engine(s):
        return {k: v for k, v in s["worker_files_sha256"].items() if not k.startswith("benchmarks/")}
    if engine(first) != engine(last):
        raise ValueError("analyzer or binary changed")
    old, new = (ledger(load(d, "alarms.json")) for d in (before, after))
    if old.keys() != new.keys() or len(old) != first["rows"]:
        raise ValueError("mismatched alarm inventory")
    changes, totals, packages = [], Counter(), defaultdict(Counter)
    for key, a in sorted(old.items()):
        b = new[key]
        if any(a.get(k) != b.get(k) for k in ("label","source","sink","root")):
            raise ValueError("changed ground truth: " + str(key))
        if any(r["status"] in ("worker_error","worker_timeout") for r in (a,b)):
            raise ValueError("incomplete worker: " + str(key))
        exact = lambda r: r["status"] == "exact_flow"
        events = []
        for name, x, y in (("searched", bool(a.get("analysis_ran")), bool(b.get("analysis_ran"))),
                           ("compiled_row", a["status"] != "compile_error", b["status"] != "compile_error"),
                           ("exact_true" if a["label"] else "exact_false", exact(a), exact(b))):
            if x != y:
                events.append(name + ("_gained" if y else "_lost"))
        if events or a["status"] != b["status"]:
            changes.append(dict(package=key[0], alarm=key[1], label=a["label"],
                                before=a["status"], after=b["status"], events=events))
            totals.update(events)
            packages[key[0]].update(events)
    return dict(rows=len(old), totals=totals, by_package=packages, changed_rows=changes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = compare(args.before, args.after)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k != "changed_rows"}, indent=2))
