"""Toggle only return-length facts, with both arms inspecting the same Clang AST."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

from juliet_suite import ROOT, inventory
from write_checks import TOOL, inspect
from write_extent_audit import classify, sha

ARMS = ("baseline", "returned")


def arms(job):
    r = inspect(job, compare_returns=True)
    if "error" in r:
        raise RuntimeError(r["error"])
    by = {arm: [] for arm in ARMS}
    def key(s):
        return s["file"], s["line"], s["column"], s["api"]
    for site in r["sites"]:
        by[site["policy"]].append(site)
    if Counter(map(key, by["baseline"])) != Counter(map(key, by["returned"])):
        raise ValueError("comparison arms visited different calls")
    return by


def warned(s):
    return s["status"] == "exceeds_capacity" or bool(s.get("under_direct_call", {}).get("exceeds_capacity"))


def changes(rows, field):
    return dict(Counter(f"{int(r['baseline'][field])}->{int(r['returned'][field])}" for r in rows))


def debian(base, workers):
    read = lambda p: json.loads(p.read_bytes())
    rows = read(base / "alarms.json")
    builds = read(base / "builds.json")
    if (len(rows) != 405 or len({(r["package"],r["alarm"]) for r in rows}) != 405 or
            len({b["file"] for b in builds}) != len(builds) or
            {b["file"] for b in builds} != {r["unit"] for r in rows if r.get("unit")}):
        raise ValueError("incomplete or ambiguous comparison")
    def measure(b):
        if b["error"] or sha(Path(b["file"])) != b["sha256"]:
            raise ValueError("different source or failed compiler receipt")
        return arms((b["file"], b["flags"], b["cwd"]))
    with ThreadPoolExecutor(workers) as pool:
        units = dict(zip((b["file"] for b in builds), pool.map(measure, builds)))
    records = []
    for r in rows:
        row = {k:r[k] for k in ("package", "alarm", "gt", "qualifier", "file", "line")}
        row["in_executable"] = bool(r.get("unit"))
        for arm in ARMS:
            calls = [s for s in units[r["unit"]][arm] if (s["file"], s["line"]) == (r["file"], r["line"])] if r.get("unit") else []
            row[arm] = dict(assessment=classify(calls) if r.get("unit") else "absent_from_executable",
                            warning=any(map(warned,calls)), open_returns=sorted({v for s in calls for v in s.get("unbounded_return_forms",())}))
        if row["baseline"]["assessment"] != r["assessment"]:
            raise ValueError("existing exact-line assessment not reproduced")
        records.append(row)
    return records, dict(rows=len(records), units=len(builds), ledger_sha256=sha(base/"alarms.json"),
                         builds_sha256=sha(base/"builds.json"), warnings=changes(records,"warning"),
                         assessment_changes=sum(r["baseline"]["assessment"] != r["returned"]["assessment"] for r in records),
                         true_buffer_unresolved_return_by_shape=Counter(
                             shape for r in records if r["gt"] and r["qualifier"]=="BufferOverflow." and r["returned"]["assessment"]=="length_unresolved"
                             for shape in r["returned"]["open_returns"]))


def juliet(suite, workers):
    cases, hashes = inventory(suite)
    families = ("memcpy", "memmove", "snprintf")
    cohort = [r for r in cases if r[1] in (121,122) and "_char_" in r[0]
              and any("_"+f+"_" in r[0] for f in families)]
    def measure(case):
        name, cwe, files, flaws = case
        if None in files or not flaws:
            raise ValueError("missing case sources or manifest annotation")
        marked = {(str(Path(f).resolve()), n) for basename,n,_ in flaws for f in files if Path(f).name == basename}
        if not marked: raise ValueError("unmapped annotation")
        row = dict(case=name,cwe=cwe,baseline={},returned={})
        for side, omit in (("bad","-DOMITGOOD"),("good","-DOMITBAD")):
            found = {a:set() for a in ARMS}
            for f in files:
                if Path(f).suffix not in (".c",".cpp"): continue
                by = arms((f,["-DINCLUDEMAIN",omit,"-I"+str(suite/"testcasesupport")],str(suite)))
                for a in ARMS:
                    found[a].update((s["file"],s["line"]) for s in by[a] if s["file"] in files and warned(s))
            for a in ARMS:
                row[a][side] = bool(found[a] & marked) if side == "bad" else bool(found[a])
        return row
    with ThreadPoolExecutor(workers) as pool:
        records = list(pool.map(measure, cohort))
    return records, dict(inputs=hashes, pairs=len(records), bad_exact=changes(records,"bad"),
                         good_anywhere=changes(records,"good"), by_family={f:changes(
                             [r for r in records if "_"+f+"_" in r["case"]],"bad") for f in families})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dataset", choices=("debian","juliet"))
    p.add_argument("out", type=Path)
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--base", type=Path, default=ROOT/"benchmarks/debian405_caller_extents")
    p.add_argument("--suite", type=Path, default=ROOT.parent/"JulietDB/C")
    a = p.parse_args()
    if a.workers < 1 or a.out.exists(): p.error("positive worker count and a fresh output path required")
    binary = sha(TOOL)
    rows, summary = debian(a.base,a.workers) if a.dataset=="debian" else juliet(a.suite.resolve(),a.workers)
    if sha(TOOL) != binary: raise ValueError("checker changed during measurement")
    summary["checker_sha256"] = binary
    a.out.mkdir(parents=True)
    for name, value in (("rows", rows),("summary", summary)):
        (a.out / (name + ".json")).write_text(json.dumps(value,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
