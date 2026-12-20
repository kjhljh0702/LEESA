"""Inspect previously missing IR endpoints using saved, trusted local build receipts."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from benchmarks.compare_build_coverage import compare, ledger, load
from cfg_paths import location, query
from frontend import load as load_ir


def preprocessed(file, flags, cwd, targets):
    lines = subprocess.check_output(["clang-10", *flags, "-E", file], cwd=cwd).splitlines()
    found = set()
    current, number = None, 0
    for line in lines:
        if line.startswith(b"# "):
            marker = re.match(rb'# (\d+) ("(?:[^"\\]|\\.)*")',line)
            if marker:
                number, current = int(marker[1]), json.loads(marker[2])
                continue
        if (current, number) in targets and line.strip():
            found.add((current, number))
        number += 1
    return found


def audit(before, after, package):
    compare(before, after)
    rows = [r for r in load(before,"alarms.json") if r["package"] == package and r["status"] == "no_endpoint_ir"]
    if not rows:
        raise ValueError("no matching baseline rows")
    latest = ledger(load(after,"alarms.json"))
    groups = defaultdict(list)
    for r in rows:
        groups[tuple(sorted({r["source"][0],r["sink"][0]}))].append(r)
    old, new = (load(d,"builds.json") for d in (before,after))
    roots = {r["root"] for r in rows}
    if len(roots) != 1:
        raise ValueError("expected one source tree")
    root = roots.pop()
    # This diagnostic only replays groups that the corpus runner recorded verbatim.
    recorded = {tuple(m["units"]) for m in load(after,"modules.json") if m.get("ran")}
    units = sorted({f for files in groups for f in files})
    if any(fs not in recorded for fs in groups) or any(Path(f).suffix != ".c" for f in units):
        raise ValueError("only recorded direct C endpoint translation units are supported")
    targets = {tuple(r[k]) for r in rows for k in ("source","sink") if not r[k+"_ir"]}
    active = [set(),set()]
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        objects = {}
        for i,f in enumerate(units):
            for found, builds in zip(active,(old,new)):
                found.update(preprocessed(f,builds[f]["flags"],root,targets))
            obj = Path(tmp)/(str(i)+".bc")
            subprocess.run(["clang-10",*new[f]["flags"],"-O0","-Xclang","-disable-O0-optnone",
                            "-gline-tables-only","-emit-llvm","-c",f,"-o",str(obj)],cwd=root,check=True)
            objects[f] = obj
        for files, subset in groups.items():
            program = load_ir([objects[f] for f in files],[])
            sites = defaultdict(lambda: defaultdict(set))
            wanted = {tuple(r[k]) for r in subset for k in ("source","sink")}
            for fn, data in program.items():
                for b in data["blocks"]:
                    for ins in b["instructions"]:
                        loc = location(ins)
                        if loc in wanted:
                            sites[loc][fn].add(b["id"])
            for r in subset:
                s,t = (sites[tuple(r[k])] for k in ("source","sink"))
                b = latest[package,r["alarm"]]
                if (bool(s), bool(t)) != (b["source_ir"], b["sink_ir"]):
                    raise ValueError("replayed debug locations differ from measured run: %s" % r["alarm"])
                lengths = []
                for fn in sorted(s.keys() & t.keys()):
                    for u in s[fn]:
                        for v in t[fn]:
                            q = query(program[fn]["blocks"],u,v,0,1)
                            if q["reachable"]:
                                lengths.append(len(q["shortest_path"])-1)
                status = ("missing_ir" if not s or not t else "different_functions" if not s.keys() & t.keys()
                          else "cfg_reachable" if lengths else "cfg_unreachable")
                results.append(dict(alarm=r["alarm"],structural=status,
                                    min_block_edges=min(lengths) if lengths else None,
                                    after_status=b["status"],source_visited=b["source_visited"],sink_visited=b["sink_visited"]))
    return dict(package=package, rows=len(rows),distinct_missing_endpoints=len(targets),
                preprocessor_lines_before=len(active[0]),preprocessor_lines_after=len(active[1]),
                structural_counts=Counter(r["structural"] for r in results),results=sorted(results,key=lambda r:r["alarm"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before",type=Path)
    parser.add_argument("after",type=Path)
    parser.add_argument("--package",required=True)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    report = audit(args.before,args.after,args.package)
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="results"},indent=2))
