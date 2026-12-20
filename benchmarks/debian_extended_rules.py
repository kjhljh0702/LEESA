"""Search the Debian alarms whose endpoints exist but have no endpoint rule.

The frozen profile knows libc allocation, copy, format and process APIs. An
alarm whose sink is, for example, glib's g_malloc or vsprintf has both lines
in the IR and still no path search. This arm adds API rules of the same kinds,
by exact external name, and nothing project specific:

  size operand   g_malloc, g_malloc0, g_try_malloc, g_try_malloc0 (0);
                 g_malloc_n, g_malloc0_n, g_try_malloc_n (0, 1);
                 g_realloc, g_try_realloc (1); g_realloc_n (1, 2)
  format operand vprintf (0); vsprintf, vfprintf (1); vsnprintf (2)
  program name   exec*, posix_spawn* through the existing --posix-endpoints rule

Coordinates are the re-anchored ones where debian_realign.py moved the alarm.
Only alarms that had no endpoint rule are selected; results are a separate,
labelled arm and are never merged into the frozen-profile counts.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import resource
import subprocess
import tempfile
from types import SimpleNamespace

from debian_realign import B, ROOT, read, receipts

EXTRA = (("g_malloc g_malloc0 g_try_malloc g_try_malloc0", "argument", (0,)),
         ("g_malloc_n g_malloc0_n g_try_malloc_n", "argument", (0, 1)),
         ("g_realloc g_try_realloc", "argument", (1,)), ("g_realloc_n", "argument", (1, 2)),
         ("vprintf", "pointee", (0,)), ("vsprintf vfprintf", "pointee", (1,)), ("vsnprintf", "pointee", (2,)))


def module(job):
    resource.setrlimit(resource.RLIMIT_AS, (6 * 1024 ** 3, 6 * 1024 ** 3))
    import sys
    sys.path[:0] = [str(ROOT), str(B)]
    import debian_corpus
    from frontend import load
    units, pairs, states, seconds = job
    try:
        with tempfile.TemporaryDirectory(prefix="leesa-rules-") as tmp:
            objects = []
            for i, (unit, flags, cwd) in enumerate(units):
                obj = str(Path(tmp) / ("%d.bc" % i))
                cc = "clang-10" if Path(unit).suffix == ".c" else "clang++-10"
                subprocess.run([cc, *flags, "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only", "-emit-llvm", "-c", unit, "-o", obj],
                               cwd=cwd, check=True, capture_output=True, timeout=300)
                objects.append(obj)
            program = load(objects, [])
        original = debian_corpus.profile
        added = []
        def profile(p, *a, **k):
            src, sink = original(p, *a, **k)
            for names, kind, indices in EXTRA:
                for name in names.split():
                    if name in p and not p[name]["blocks"]:            # external declaration only
                        for i in indices:
                            if p[name]["variadic"] or i < len(p[name]["args"]):
                                sink.append(dict(function=name, kind=kind, index=i)); added.append(name)
            return src, sink
        debian_corpus.profile = profile
        limits = SimpleNamespace(max_states=states, timeout=seconds, search="guided", backend="native", max_depth=1536, max_loop_unroll=3,
                                 max_recursion_depth=4, max_call_depth=80, max_deterministic_unroll=3, libc_models=True, root_retry=True,
                                 phase_retry=True, input_prefix_bytes=8, posix_endpoints=True)
        ir, src, sink, hits, visited, stats = debian_corpus.score_module(program, limits)
    except subprocess.CalledProcessError as e:
        return dict(ok=False, status="compile_or_link_error", error=(e.stderr or b"").decode(errors="replace")[-300:])
    except Exception as e:
        return dict(ok=False, status="worker_error", error=type(e).__name__ + ": " + str(e)[:300])
    rows = []
    for s, t in pairs:
        s, t = tuple(s), tuple(t)
        status = ("exact_flow" if (s, t) in hits else "no_endpoint_ir" if s not in ir or t not in ir else
                  "no_direct_endpoint_rule" if s not in src or t not in sink else "bounded_no_match" if stats["cuts"] else "no_modeled_flow")
        rows.append(dict(status=status, source_ir=s in ir, sink_ir=t in ir, source_rule=s in src, sink_rule=t in sink,
                         source_visited=s in visited, sink_visited=t in visited))
    return dict(ok=True, rows=rows, states=stats.get("states"), cuts=stats.get("cuts"), added_rules=sorted(set(added)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("realigned", type=Path, help="output directory of debian_realign.py --search")
    p.add_argument("out", type=Path)
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--max-states", type=int, default=90000)
    p.add_argument("--timeout", type=float, default=120)
    a = p.parse_args()
    if a.out.exists(): p.error("fresh output directory required")
    ledger = {(r["package"], r["alarm"]): r for r in read(B / "debian405_direct_operand_coverage/rows.json")}
    paired = {(r["package"], r["alarm"]): r for r in read(a.realigned / "rows.json")}
    align = {(r["package"], r["alarm"]): r for r in read(a.realigned / "alignment.json")}
    sink_unit = {(r["package"], r["alarm"]): r.get("unit") for r in read(B / "debian405_caller_extents/alarms.json")}
    have = receipts()
    groups = defaultdict(list); skipped = {}
    for key, ref in ledger.items():
        row = paired[key]; x = align[key]
        moved = x["kind"] == "reanchored" and "reanchored" in row
        before = row["reanchored"]["status"] if moved else ref["native_status"]
        if before != "no_direct_endpoint_rule": continue
        if x["quilt_patches_undone"]:
            skipped[key] = "needs_an_undone_patch_state"; continue
        coords = (x["reanchored"]["source"], x["reanchored"]["sink"]) if moved else (ref["source"], ref["sink"])
        files = sorted({f if Path(f).suffix in (".c", ".cc", ".cpp", ".cxx", ".C") else sink_unit.get(key) or f for f in (coords[0][0], coords[1][0])})
        if any(f not in have for f in files):
            skipped[key] = "no_build_receipt"; continue
        units = tuple((f, tuple(have[f]["flags"]), have[f]["cwd"] or x["root"]) for f in files)
        groups[units].append((key, coords, "reanchored" if moved else "frozen", before))
    jobs = [([(u, list(f), c) for u, f, c in units], [c for _, c, _, _ in items], a.max_states, a.timeout) for units, items in groups.items()]
    with ProcessPoolExecutor(a.workers) as pool: results = list(pool.map(module, jobs))
    rows = []
    for (units, items), result in zip(groups.items(), results):
        for i, (key, coords, which, before) in enumerate(items):
            ref = ledger[key]
            row = dict(package=key[0], alarm=key[1], gt=ref["gt"], qualifier=ref["qualifier"], coordinates=which, source=coords[0], sink=coords[1],
                       standard_profile_status=before)
            if result["ok"]: row.update(extended=result["rows"][i], states=result["states"], cuts=result["cuts"], added_rules_in_module=result["added_rules"])
            else: row.update(extended=dict(status=result["status"]), error=result.get("error"))
            rows.append(row)
    for key, why in skipped.items():
        ref = ledger[key]
        rows.append(dict(package=key[0], alarm=key[1], gt=ref["gt"], qualifier=ref["qualifier"], standard_profile_status="no_direct_endpoint_rule", not_searched=why))
    done = [r for r in rows if "extended" in r]
    summary = dict(selected_ids=len(rows), searched=len(done), not_searched=Counter(r["not_searched"] for r in rows if "not_searched" in r),
                   extended_status={str(g): Counter(r["extended"]["status"] for r in done if r["gt"] == g) for g in (1, 0)},
                   budget=dict(max_states=a.max_states, timeout=a.timeout))
    a.out.mkdir(parents=True)
    for name, data in (("summary", summary), ("rows", rows)):
        (a.out / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    for r in rows: print(r["package"], r["alarm"], r["gt"], r.get("coordinates"), r.get("extended", {}).get("status"), r.get("not_searched", ""), r.get("added_rules_in_module", ""))
