"""Source-to-sink chop graphs (build/leesa-slice) for the Debian 405 alarms.

  python benchmarks/slice_debian.py OUT [--workers 8] [--backward]

Alarms are grouped into modules as the path search groups them (debian_corpus.group_units); each unit is
compiled with its recorded flags (benchmarks/debian405_checked/builds.json) in its package root, the module is
linked and promoted (mem2reg). For each alarm, leesa-slice computes the chop between the GT source and sink
lines; when a line has no instruction, the realigned coordinates (benchmarks/debian405_realigned) are tried.
Labels are copied into the outputs for evaluation only; nothing in the slicing reads them.

Outputs: OUT/alarms/<package>__<alarm>.json (one graph per alarm, statements with their source text),
OUT/graphs.jsonl (the same, one per line), OUT/summary.json.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from debian_corpus import DB, ROOT, corpus, group_units

SLICER = ROOT / "build/leesa-slice"
BUILDS = ROOT / "benchmarks/debian405_checked/builds.json"
REALIGNED = ROOT / "benchmarks/debian405_realigned/rows.json"


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def compile_unit(p, flags, cwd, out):
    cc = "clang-10" if p.suffix == ".c" else "clang++-10"
    subprocess.run([cc, *flags, "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only", "-emit-llvm", "-c", str(p),
                    "-o", str(out), "-w"], cwd=str(cwd), check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=120)


_lines = {}
def text(file, line):
    if file not in _lines:
        try: _lines[file] = Path(file).read_text(errors="replace").split("\n")
        except OSError: _lines[file] = []
    t = _lines[file]
    return t[line - 1].strip() if 0 < line <= len(t) else None


EXTRA = []
def slice_one(ssa, src, snk, backward):
    cmd = [str(SLICER), str(ssa), "--sink", "%s:%d" % tuple(snk)] + EXTRA
    if src and not backward: cmd += ["--source", "%s:%d" % tuple(src)]
    if backward: cmd += ["--backward"]
    r = subprocess.run(cmd, capture_output=True, timeout=600)
    if r.returncode != 0: return dict(status="slicer_error", error=r.stderr.decode(errors="replace")[-400:])
    return json.loads(r.stdout)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--backward", action="store_true", help="backward slice from the sink only (no chop)")
    ap.add_argument("--keep-modules", action="store_true", help="keep the promoted module of each alarm under OUT/modules")
    ap.add_argument("--slicer-args", default="", help="extra leesa-slice arguments, e.g. '--forward-kinds data,mem,param,ret,ctrl'")
    a = ap.parse_args()
    if a.out.exists(): ap.error("fresh output directory required")
    (a.out / "alarms").mkdir(parents=True)
    EXTRA.extend(a.slicer_args.split())
    if a.keep_modules: (a.out / "modules").mkdir()
    tool_before = digest(SLICER)
    rows = corpus(DB)
    groups, roots = group_units(rows)
    builds = json.loads(BUILDS.read_text())
    realigned = {(r["package"], r["alarm"]): r for r in json.loads(REALIGNED.read_text())}
    results = {}
    for r in rows:
        if "status" in r: results[r["package"], r["alarm"]] = dict(status="no_module:" + r["status"])
    with tempfile.TemporaryDirectory(prefix="leesa-slice-") as tmp:
        tmp = Path(tmp)
        units = sorted({p for g in groups for p in g})
        objects = {p: tmp / ("u%04d.bc" % i) for i, p in enumerate(units)}
        def build(p):
            b = builds.get(str(p))
            if b is None: return p, "no_build_receipt"
            try: compile_unit(Path(p), b["flags"], roots[p], objects[p]); return p, None
            except subprocess.CalledProcessError as e: return p, "compile_error: " + e.stderr.decode(errors="replace")[-300:]
            except subprocess.TimeoutExpired: return p, "compile_timeout"
        with ThreadPoolExecutor(a.workers) as pool: built = dict(pool.map(build, units))
        def module(item):
            i, (g, members) = item
            bad = [str(p) + ": " + built[p] for p in g if built[p]]
            if bad: return [((m["package"], m["alarm"]), dict(status="module_build_error", error=bad[0][:400])) for m in members]
            linked, ssa = tmp / ("m%04d.bc" % i), tmp / ("m%04d.ssa.bc" % i)
            try:
                subprocess.run(["llvm-link-10", *[str(objects[p]) for p in g], "-o", str(linked)], check=True, capture_output=True, timeout=300)
                subprocess.run(["opt-10", "-mem2reg", str(linked), "-o", str(ssa)], check=True, capture_output=True, timeout=300)
            except subprocess.CalledProcessError as e:
                return [((m["package"], m["alarm"]), dict(status="link_error", error=e.stderr.decode(errors="replace")[-300:])) for m in members]
            if a.keep_modules:
                import shutil
                shutil.copy(ssa, a.out / "modules" / ("m%04d.ssa.bc" % i))
            out = []
            for m in members:
                key = (m["package"], m["alarm"])
                tries = [("frozen", list(m["source"]), list(m["sink"]))]
                ra = realigned.get(key, {}).get("reanchored_coordinates")
                if ra and (ra["source"] != list(m["source"]) or ra["sink"] != list(m["sink"])): tries.append(("reanchored", ra["source"], ra["sink"]))
                g_out = None
                for name, src, snk in tries:
                    g_out = slice_one(ssa, src, snk, a.backward)
                    g_out.update(coordinates=name, source=src, sink=snk)
                    if g_out.get("status") not in ("no_sink_instruction", "no_source_instruction"): break
                g_out["units"] = [str(p) for p in g]
                g_out["module"] = "m%04d.ssa.bc" % i
                for s in g_out.get("statements", []): s["text"] = text(s["file"], s["line"])
                out.append((key, g_out))
            return out
        with ThreadPoolExecutor(a.workers) as pool:
            for part in pool.map(module, enumerate(sorted(groups.items()))):
                for key, g in part: results[key] = g
    if digest(SLICER) != tool_before: raise ValueError("slicer changed during the run")
    labels = {(r["package"], r["alarm"]): r["label"] for r in rows}
    with (a.out / "graphs.jsonl").open("w") as jl:
        for (pkg, alarm), g in sorted(results.items()):
            g = dict(package=pkg, alarm=alarm, gt=labels.get((pkg, alarm)), **g)
            (a.out / "alarms" / ("%s__%d.json" % (pkg, alarm))).write_text(json.dumps(g, indent=1) + "\n")
            jl.write(json.dumps(g) + "\n")
    st = Counter(g.get("status") for g in results.values())
    by = {str(l): Counter(g.get("status") for k, g in results.items() if labels.get(k) == l) for l in (1, 0)}
    chops = [g for g in results.values() if g.get("status") == "chop"]
    size = sorted(len(g.get("statements", [])) for g in chops)
    summary = dict(alarms=len(results), status=st, status_by_label=by, slicer_sha256=tool_before, mode="backward" if a.backward else "chop",
                   slicer_args=EXTRA,
                   chop_statements_median=size[len(size) // 2] if size else 0, chop_statements_max=size[-1] if size else 0,
                   chops_with_guard=sum(any("guard" in s["roles"] for s in g.get("statements", [])) for g in chops),
                   coordinates=Counter(g.get("coordinates") for g in results.values() if g.get("coordinates")))
    (a.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
