"""Check the 405 frozen coordinates against a separate, entry-independent IR audit.

Every defined function is a hypothetical entry. This pass neither connects
executables nor treats a coordinate visit as proof of a bug.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

from backends import engine_for
from frontend import ROOT, load


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def inspect_unit(job):
    build, budget, seconds, *focus = job
    file, cwd = build["file"], build["cwd"]
    if sha(file) != build["sha256"]:
        raise ValueError("source changed: " + file)
    cc = "clang-10" if Path(file).suffix == ".c" else "clang++-10"
    try:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as log:
            bc = Path(tmp) / "unit.bc"
            subprocess.run([cc, *build["flags"], "-O0", "-Xclang", "-disable-O0-optnone",
                            "-gline-tables-only", "-emit-llvm", "-c", file, "-o", bc],
                           cwd=cwd, check=True, timeout=90, stdout=log, stderr=log)
            program = load([bc], [], timeout=90, stderr=log)
        entries = sorted(name for name, f in program.items() if f["blocks"])
        config = dict(entries=entries, sources=[], sinks=[], libc_models=True,
                      integer_constants=True, lifetime_checks=True, callee_lifetime_checks=True,
                      string_models=True, guard_intervals=True)
        limits = SimpleNamespace(max_states=budget, max_depth=1536, max_call_depth=80,
                                 max_recursion_depth=4, max_loop_unroll=3, max_deterministic_unroll=128,
                                 timeout=seconds, search="rootfair")
        sites = {}
        owners = set()
        for fn, definition in program.items():
            for block in definition["blocks"]:
                for index, ins in enumerate(block["instructions"]):
                    if ins.get("line") and ins.get("file"):
                        path = os.path.normpath(os.path.join(cwd, ins.get("directory", ""), ins["file"]))
                        pos = path, ins["line"]
                        sites[fn, block["id"], index] = pos
                        if focus and pos in focus[0]:
                            owners.add(fn)
        groups = [[fn] for fn in sorted(owners)] if focus else [entries]
        seen, evidence, cuts, states = set(), defaultdict(set), Counter(), 0
        for group in groups:
            analysis = engine_for("native")(program, dict(config, entries=group), limits)
            analysis.run()
            seen.update(sites.get(n["site"]) for n in analysis.nodes)
            cuts.update(analysis.cuts)
            states += len(analysis.nodes)
            for kind, node in analysis.arithmetic_events:
                evidence[sites.get(analysis.nodes[node]["site"])].add(kind)
            for kind, _, _, node in analysis.lifetime_events:
                evidence[sites.get(analysis.nodes[node]["site"])].add(kind)
            for _, _, caller, _, _, use in analysis.callee_lifetime_events:
                evidence[sites.get(analysis.nodes[caller]["site"])].add("released_argument_" + use)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError, RuntimeError,
            KeyError, IndexError, ValueError, MemoryError) as exc:
        return dict(status="failed", error=type(exc).__name__ + ": " + str(exc)[:400]), {}
    result = {pos: (pos in seen, sorted(evidence[pos])) for pos in set(sites.values())}
    return dict(status="evaluated", entries=sum(map(len, groups)), states=states, cuts=dict(cuts)), result


def classify(qualifier, events):
    # Free. alone does not identify either use-after-free or double-free.
    kind = {"IntOverflow.": "integer_overflow", "IntUnderflow.": "integer_underflow"}.get(qualifier)
    return bool(kind and kind in events)


def retry(base, prior, out, workers, budget, seconds):
    summary = read(prior / "summary.json")
    if (summary["alarm_ledger_sha256"] != sha(base / "alarms.json")
            or summary["build_receipts_sha256"] != sha(base / "builds.json")
            or summary["engine_sha256"] != sha(ROOT / "engine.py")
            or summary["ir_dump_sha256"] != sha(ROOT / "build/ir-dump")):
        raise ValueError("different corpus, builds or engine")
    key = lambda r: (r["package"], r["alarm"])
    full = {key(r): r for r in read(base / "alarms.json")}
    rows = read(prior / "alarms.json")
    if len(full) != 405 or len(rows) != 405 or {key(r) for r in rows} != full.keys():
        raise ValueError("incomplete or unpaired input")
    builds = {b["file"]: b for b in read(base / "builds.json")}
    groups = defaultdict(list)
    for row in rows:
        src = full[key(row)]
        if row["status"] == "evaluated" and row["ir_at_line"] and not row["visited_line"]:
            groups[src["unit"]].append(((src["file"], src["line"]), row))
    # Coordinates select containing functions, never the initial instruction,
    # alarm label, branch direction, symbolic inputs or expected diagnostic.
    jobs = [(builds[u], budget, seconds, {pos for pos, _ in pairs}) for u, pairs in groups.items()]
    out.mkdir(parents=True, exist_ok=False)
    receipts = []
    with ProcessPoolExecutor(workers) as pool:
        for (unit, pairs), (receipt, sites) in zip(groups.items(), pool.map(inspect_unit, jobs)):
            receipts.append(dict(unit=unit, **receipt))
            for pos, r in pairs:
                r["retry_status"] = receipt["status"]
                if receipt["status"] == "evaluated":
                    if pos not in sites:
                        raise ValueError("IR coordinate disappeared in replay")
                    r["retry_visited"], r["retry_events"] = sites[pos]
                    r["retry_same_kind"] = classify(full[key(r)]["qualifier"], r["retry_events"])
    results = dict(prior_alarms_sha256=sha(prior / "alarms.json"), total=len(rows),
                   retried=sum(map(len, groups.values())), units=len(receipts),
                   receipt_status=Counter(r["status"] for r in receipts), units_with_cuts=sum(bool(r.get("cuts")) for r in receipts),
                   budget_per_entry=budget, timeout_per_entry=seconds,
                   visited_before=sum(r["visited_line"] for r in rows),
                   visited_after=sum(r["visited_line"] or r.get("retry_visited", False) for r in rows),
                   new_exact_events_by_gt=Counter(r["gt"] for r in rows if r.get("retry_events")),
                   new_same_kind_by_gt=Counter(r["gt"] for r in rows if r.get("retry_same_kind")))
    for name, value in (("summary", results), ("alarms", rows), ("units", receipts)):
        (out / (name + ".json")).write_text(json.dumps(value, indent=2) + "\n")
    print(json.dumps(results, indent=2))


def audit(base, native, out, workers, budget, seconds):
    alarms = read(base / "alarms.json")
    baseline = read(native / "alarms.json")
    key = lambda r: (r["package"], r["alarm"])
    native_rows = {key(r): r for r in baseline}
    if (len(alarms) != 405 or len(baseline) != 405 or len(native_rows) != 405
            or {key(r) for r in alarms} != native_rows.keys()
            or read(base / "summary.json")["flow_ledger_sha256"] != sha(native / "alarms.json")):
        raise ValueError("expected the exact 405-alarm comparison")
    groups = defaultdict(list)
    for row in alarms:
        old = native_rows[key(row)]
        if [row["file"], row["line"]] != old["sink"] or row["gt"] != old["label"]:
            raise ValueError("coordinate or label drift")
        if not row.get("unit") and row["assessment"] != "absent_from_executable":
            raise ValueError("unexplained missing unit")
        groups[row.get("unit")].append(row)
    builds = read(base / "builds.json")
    units = [b["file"] for b in builds]
    if len(set(units)) != len(units) or set(units) != set(groups) - {None} or any(b["error"] for b in builds):
        raise ValueError("ambiguous or missing build receipt")
    out.mkdir(parents=True, exist_ok=False)
    receipts, results = [], []
    def record(r, status, present=False, visited=False, events=()):
        results.append(dict(package=r["package"], alarm=r["alarm"], gt=r["gt"], status=status,
                            operand_search=r["search_ran"], ir_at_line=present, visited_line=visited,
                            events=events, same_kind=classify(r["qualifier"], events)))
    for r in groups[None]:
        record(r, "no_executable_unit")
    with ProcessPoolExecutor(workers) as pool:
        for b, (receipt, sites) in zip(builds, pool.map(inspect_unit, ((b, budget, seconds) for b in builds))):
            receipts.append(dict(unit=b["file"], **receipt))
            for r in groups[b["file"]]:
                pos = r["file"], r["line"]
                visited, kinds = sites.get(pos, (False, []))
                record(r, receipt["status"], pos in sites, visited, kinds)
    def counts(rows):
        return dict(rows=len(rows), status=Counter(r["status"] for r in rows),
                    ir_at_line=sum(r["ir_at_line"] for r in rows), visited_line=sum(r["visited_line"] for r in rows),
                    exact_event=sum(bool(r["events"]) for r in rows),
                    same_kind_by_gt=Counter(r["gt"] for r in rows if r["same_kind"]))
    summary = dict(all=counts(results), no_previous_search=counts([r for r in results if not r["operand_search"]]),
                   unit_status=Counter(r["status"] for r in receipts), units_with_cuts=sum(bool(r.get("cuts")) for r in receipts),
                   alarm_ledger_sha256=sha(base / "alarms.json"), build_receipts_sha256=sha(base / "builds.json"),
                   engine_sha256=sha(ROOT / "engine.py"), ir_dump_sha256=sha(ROOT / "build/ir-dump"),
                   max_states_per_unit=budget, timeout_seconds_per_unit=seconds)
    for name, value in (("summary", summary), ("alarms", sorted(results, key=key)), ("units", receipts)):
        (out / (name + ".json")).write_text(json.dumps(value, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--base", type=Path, default=ROOT / "benchmarks/debian405_caller_extents")
    p.add_argument("--native", type=Path, default=ROOT / "benchmarks/debian405_ncat_abi")
    p.add_argument("--workers", type=int, default=3)
    p.add_argument("--budget", type=int, default=16000)
    p.add_argument("--timeout", type=int, default=12)
    p.add_argument("--retry-missed-from", type=Path, help="use separate budgets per enclosing function for missed IR lines")
    a = p.parse_args()
    if min(a.workers, a.budget, a.timeout) < 1:
        p.error("positive budgets required")
    if a.retry_missed_from:
        retry(a.base, a.retry_missed_from, a.output, a.workers, a.budget, a.timeout)
    else:
        audit(a.base, a.native, a.output, a.workers, a.budget, a.timeout)
