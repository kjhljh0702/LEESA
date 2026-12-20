"""Re-anchor Debian alarm coordinates that do not fit the local source revision.

Each alarm is an Infer trace: an input API call, intermediate calls and a sink
call, every step with a file and a line. The local trees were fetched later
than the traces were produced, and for many packages the Debian revision
differs (extra or changed quilt patches), so a recorded line can land on a
brace, a comment or a blank line. Such an alarm has "no IR at the endpoint"
whatever the analyzer does.

This script uses ONLY the alarm's own trace (API and callee names per step) and
the source text; never a label, never an analysis result:

  1. quilt state   per package, undo the last k applied patches (0 <= k <= all)
                   and keep the k at which most named trace steps sit on a line
                   that mentions their callee (ties: smallest k).
  2. line offset   per file, the single offset that puts most named steps on a
                   line mentioning their callee (ties: smallest |offset|); a
                   step still unmatched may move to the nearest such line
                   within 20 lines.

An endpoint is moved only if its callee is then on the new line. Everything is
recorded per alarm; the frozen coordinates and their results stay untouched.

With ``search`` the same modules (endpoint translation units, verified build
receipts, standard budget) are searched once and scored against BOTH the frozen
and the re-anchored coordinates, so the comparison is paired.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent.parent
B = ROOT / "benchmarks"
GT = ROOT.parent / "debian_source_refetch_20260514/debian_gt_infer_source_matched.json"
NAMED = ("input", "call", "library_call", "int_overflow", "int_underflow", "buffer_overflow", "cmd_injection", "format_string")
WINDOW = 600


def read(path):
    return json.loads(Path(path).read_bytes())


def series(root):
    f = root / "debian/patches/series"
    if f.is_file(): return [l.split()[0] for l in f.read_text().split("\n") if l.strip() and not l.startswith("#")]
    f = root / ".pc/applied-patches"
    return [l.strip() for l in f.read_text().split("\n") if l.strip()] if f.is_file() else []


class Tree:
    """Text of a package's files with the last ``popped`` quilt patches undone."""
    def __init__(self, root, popped=0):
        self.root, self.popped, self.cache, self.stripped = root, popped, {}, {}
        names = series(root) if (root / ".pc").is_dir() else []
        self.undone = names[len(names) - popped:] if popped else []

    def saved(self, path):
        if self.root not in Path(path).parents: return None     # a trace step in another tree
        rel = Path(path).relative_to(self.root)
        for name in self.undone:        # the earliest undone patch holds the oldest needed text
            old = self.root / ".pc" / name / rel
            if old.is_file(): return old
        return None

    def lines(self, path):
        if path not in self.cache:
            f = self.saved(path) or Path(path)
            self.cache[path] = f.read_text(errors="replace").split("\n") if f.is_file() else []
        return self.cache[path]

    def code(self, path, line):
        """The line with comments, string and character literals blanked; preprocessor lines dropped."""
        if path not in self.stripped:
            text = "\n".join(self.lines(path))
            def blank(m):
                t = m.group(0)
                return re.sub(r"[^\n]", " ", t) if t.startswith("/") else t[0] + re.sub(r"[^\n]", " ", t[1:-1]) + t[-1]
            text = re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', blank, text, flags=re.S)
            self.stripped[path] = ["" if l.lstrip().startswith("#") else l for l in text.split("\n")]
        ls = self.stripped[path]
        return ls[line - 1] if 0 < line <= len(ls) else ""

    def mentions(self, path, line, token):
        """The line calls (or, for main / new, names) exactly this callee."""
        t = self.code(path, line)
        if token == "__new_array": return re.search(r"\bnew\b", t) is not None
        return re.search(r"\b" + re.escape(token) + r"\s*\(", t) is not None

    def loosely(self, path, line, token):
        """A differently spelled wrapper or macro of the callee (FSCANF, Malloc, fgetc for getc)."""
        word = "new" if token == "__new_array" else token
        return self.mentions(path, line, token) or re.search(re.escape(word), self.code(path, line), re.I) is not None

    def calls_something(self, path, line):
        t = re.sub(r"\b(if|for|while|switch|return|sizeof|else|do)\b", " ", self.code(path, line))
        return re.search(r"[A-Za-z_][A-Za-z0-9_]*\s*\(", t) is not None


def steps_of(record, root, ends):
    """[(absolute file, line, callee or None)] in trace order."""
    trace = record["infer"].get("bug_trace") or []
    while trace and isinstance(trace[0], list): trace = trace[0]
    text = record["trace_texts"][0]["trace_text"].split("\n") if record["trace_texts"] else []
    first = next((l.split(" via ")[-1].strip() for l in text if l.startswith("[SOURCE]") and " via " in l), None)
    last = None
    for l in text:
        if l.startswith("[SINK]"):
            m = re.search(r"(?:in|reaches|via) ([A-Za-z_][A-Za-z0-9_]*)", l) or re.search(r"\[SINK\] \w+, ([A-Za-z_][A-Za-z0-9_]*)", l)
            last = m.group(1) if m else None
    by_name = {Path(p).name: p for p, _ in ends}
    out = []
    for i, s in enumerate(trace):
        rel = s.get("filename") or ""
        path = root / rel
        if not path.is_file(): path = Path(by_name.get(Path(rel).name, ""))
        if not path.is_file(): continue
        parts = [x.strip() for x in (s.get("description") or "").split(",")]
        token = parts[1] if len(parts) > 1 and parts[0] in NAMED and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", parts[1] or "") else None
        if token is None and i == 0: token = first
        if token is None and i == len(trace) - 1: token = last
        out.append((str(path.resolve()), int(s["line_number"]), token))
    return out, first, last


def align(records):
    packages = defaultdict(list)
    for r in records:
        root = Path(r["function_body"]["meta"]["source_root_dir"]).resolve()
        ends = []
        for role in ("gt_source", "gt_sink"):
            c, = (c for c in r["source_contexts"] if c["role"] == role)
            ends.append((str(Path(c["resolved_path"]).resolve()), int(c["line"])))
        steps, first, last = steps_of(r, root, ends)
        packages[root].append(dict(record=r, ends=ends, steps=steps, tokens=(first, last)))
    out = []
    for root, alarms in packages.items():
        named = [s for a in alarms for s in a["steps"] if s[2]] + \
                [(a["ends"][i][0], a["ends"][i][1], a["tokens"][i]) for a in alarms for i in (0, 1) if a["tokens"][i]]
        total = len(series(root)) if (root / ".pc").is_dir() else 0
        best = (-1, 0, None)
        for k in range(total + 1):
            tree = Tree(root, k)
            try: score = sum(tree.mentions(*s) for s in named)
            except ValueError: continue          # a step outside the package tree
            if score > best[0]: best = (score, k, tree)
        _, popped, tree = best
        if tree is None: tree = Tree(root, 0)
        base = sum(Tree(root, 0).mentions(*s) for s in named) if popped else best[0]
        by_file = defaultdict(list)
        for s in named: by_file[s[0]].append(s)
        offset = {}
        for path, group in by_file.items():
            zero = sum(tree.loosely(path, n, t) for _, n, t in group)
            pick = (zero, 0)
            if zero < len(group):
                for d in sorted(range(-WINDOW, WINDOW + 1), key=abs):
                    got = sum(tree.mentions(path, n + d, t) for _, n, t in group)
                    if got > pick[0]: pick = (got, d)
                # One matching step is not evidence of a shift when the recorded
                # line already calls something (a project wrapper of the callee).
                if pick[1] and pick[0] < 2 and any(tree.calls_something(path, n) for _, n, _ in group): pick = (zero, 0)
            offset[path] = dict(offset=pick[1], named_steps=len(group), matched_before=zero, matched_after=pick[0])
        def place(path, line, token):
            """New line of one endpoint, and how it was obtained."""
            info = offset.get(path, {})
            d = info.get("offset", 0)
            if token is None: return line + d, "no_callee_name"
            if d == 0 and tree.loosely(path, line, token): return line, "fits"
            if d and tree.mentions(path, line + d, token): return line + d, "file_offset"
            # Without a file offset supported by several steps, a line that
            # already calls something may be a project wrapper of the callee.
            if d == 0 and tree.calls_something(path, line): return line, "kept_possible_wrapper"
            near = [n for n in range(line + d - 20, line + d + 21) if tree.mentions(path, n, token)]
            if near:
                n = min(near, key=lambda x: (abs(x - line - d), x))
                return n, "nearest_within_20"
            return line, "callee_not_found"
        for a in alarms:
            r = a["record"]
            new, how = [], []
            for (path, line), token in zip(a["ends"], a["tokens"]):
                n, h = place(path, line, token)
                new.append((path, n)); how.append(h)
            fits0 = [None if t is None else Tree(root, 0).loosely(p, n, t) for (p, n), t in zip(a["ends"], a["tokens"])]
            if "callee_not_found" in how: new = list(a["ends"])       # never move half of an unexplained alarm
            changed_text = any(tree.saved(p) is not None for p, _ in a["ends"])
            moved = changed_text or new != a["ends"]
            kind = ("unresolved" if "callee_not_found" in how else "reanchored" if moved else
                    "fits" if all(h == "fits" for h in how) else "kept")
            out.append(dict(package=r["package"], alarm=r["alarm_index"], root=str(root), frozen=dict(source=a["ends"][0], sink=a["ends"][1]),
                            reanchored=dict(source=new[0], sink=new[1]), callee=dict(source=a["tokens"][0], sink=a["tokens"][1]),
                            frozen_line_mentions_callee=dict(source=fits0[0], sink=fits0[1]), method=dict(source=how[0], sink=how[1]),
                            quilt_patches_undone=tree.undone, package_named_steps=len(named), package_steps_matched_frozen=base,
                            file_offsets={Path(p).name: offset[p] for p in {a["ends"][0][0], a["ends"][1][0]} if p in offset}, kind=kind))
    return out


# ---------------------------------------------------------------- paired search

def receipts():
    flags = {}
    for f in sorted(B.glob("debian405_*/builds.json"), key=lambda p: p.stat().st_mtime):
        data = read(f)
        if isinstance(data, dict):
            for unit, v in data.items():
                if v.get("ok") and isinstance(v.get("flags"), list): flags[unit] = dict(flags=v["flags"], cwd=None)
    for b in read(B / "debian405_caller_extents/builds.json"):
        if not b["error"]: flags[b["file"]] = dict(flags=b["flags"], cwd=b["cwd"])
    return flags


def module(job):
    resource.setrlimit(resource.RLIMIT_AS, (6 * 1024 ** 3, 6 * 1024 ** 3))
    import sys
    sys.path[:0] = [str(ROOT), str(B)]
    from debian_corpus import score_module
    from frontend import load
    units, pairs, states, seconds = job
    try:
        with tempfile.TemporaryDirectory(prefix="leesa-realign-") as tmp:
            objects = []
            for i, (unit, flags, cwd) in enumerate(units):
                obj = str(Path(tmp) / ("%d.bc" % i))
                cc = "clang-10" if Path(unit).suffix == ".c" else "clang++-10"
                subprocess.run([cc, *flags, "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only", "-emit-llvm", "-c", unit, "-o", obj],
                               cwd=cwd, check=True, capture_output=True, timeout=300)
                objects.append(obj)
            program = load(objects, [])
        limits = SimpleNamespace(max_states=states, timeout=seconds, search="guided", backend="native", max_depth=1536, max_loop_unroll=3,
                                 max_recursion_depth=4, max_call_depth=80, max_deterministic_unroll=3, libc_models=True, root_retry=True,
                                 phase_retry=True, input_prefix_bytes=8)
        ir, src, sink, hits, visited, stats = score_module(program, limits)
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
    return dict(ok=True, rows=rows, states=stats.get("states"), cuts=stats.get("cuts"))


def search(alignment, out, workers, states, seconds, only_changed):
    ledger = {(r["package"], r["alarm"]): r for r in read(B / "debian405_direct_operand_coverage/rows.json")}
    have = receipts()
    trees = out.resolve() / "trees"
    sink_unit = {(r["package"], r["alarm"]): r.get("unit") for r in read(B / "debian405_caller_extents/alarms.json")}
    groups = defaultdict(list)
    skipped = {}
    for a in alignment:
        key = (a["package"], a["alarm"])
        ref = ledger[key]
        if [list(ref["source"]), list(ref["sink"])] != [list(a["frozen"]["source"]), list(a["frozen"]["sink"])]:
            # The reference run already uses a prepared coordinate-compatible tree for this alarm.
            a.update(kind="prepared_tree_in_reference", frozen=dict(source=ref["source"], sink=ref["sink"]),
                     reanchored=dict(source=ref["source"], sink=ref["sink"]), quilt_patches_undone=[])
            a["root"] = str(next(q for q in Path(ref["sink"][0]).parents if (q / "src").is_dir()))
        root = Path(a["root"])
        copy = None
        if a["quilt_patches_undone"]:
            copy = trees / root.name
            if not copy.exists():
                shutil.copytree(root, copy, symlinks=True)
                tree = Tree(root, len(a["quilt_patches_undone"]))
                for name in tree.undone:
                    saved = root / ".pc" / name
                    for f in saved.rglob("*"):
                        if f.is_file() and f.name != ".timestamp":
                            dest = copy / f.relative_to(saved)
                            if f.stat().st_size == 0:
                                if dest.exists() and not any((root / ".pc" / other / f.relative_to(saved)).is_file() for other in tree.undone if other != name): dest.unlink()
                            elif not any((root / ".pc" / earlier / f.relative_to(saved)).is_file() for earlier in tree.undone[:tree.undone.index(name)]):
                                shutil.copyfile(f, dest)
        move = (lambda p: str(copy / Path(p).relative_to(root))) if copy else (lambda p: p)
        # An endpoint in a header is analysed through the verified unit that contains the sink.
        files = sorted({f if Path(f).suffix in (".c", ".cc", ".cpp", ".cxx", ".C") else sink_unit.get(key) or f
                        for f in (a["frozen"]["source"][0], a["frozen"]["sink"][0])})
        if any(Path(f).suffix not in (".c", ".cc", ".cpp", ".cxx", ".C") for f in files):
            skipped[key] = "endpoint_in_header_without_unit"; continue
        missing = [f for f in files if f not in have]
        if missing:
            skipped[key] = "no_build_receipt"; continue
        units = []
        for f in files:
            flags = [x.replace(str(root), str(copy)) if copy else x for x in have[f]["flags"]]
            cwd = have[f]["cwd"] or str(root)
            units.append((move(f), tuple(flags), cwd.replace(str(root), str(copy)) if copy else cwd))
        arms = dict(frozen=(a["frozen"]["source"], a["frozen"]["sink"]),
                    reanchored=((move(a["reanchored"]["source"][0]), a["reanchored"]["source"][1]),
                                (move(a["reanchored"]["sink"][0]), a["reanchored"]["sink"][1])))
        groups[tuple(units)].append((key, a, arms))
    if only_changed:
        groups = {u: items for u, items in groups.items() if any(a["kind"] == "reanchored" for _, a, _ in items)}
    jobs = []
    for units, items in groups.items():
        pairs = [arm for _, _, arms in items for arm in (arms["frozen"], arms["reanchored"])]
        jobs.append(([(u, list(f), c) for u, f, c in units], pairs, states, seconds))
    with ProcessPoolExecutor(workers) as pool: results = list(pool.map(module, jobs))
    rows = []
    done = set()
    for (units, items), result in zip(groups.items(), results):
        for i, (key, a, _) in enumerate(items):
            ref = ledger[key]
            row = dict(package=key[0], alarm=key[1], gt=ref["gt"], qualifier=ref["qualifier"], reference_status=ref["native_status"],
                       alignment=a["kind"], quilt_patches_undone=a["quilt_patches_undone"], frozen_coordinates=a["frozen"], reanchored_coordinates=a["reanchored"])
            if result["ok"]:
                row.update(frozen=result["rows"][2 * i], reanchored=result["rows"][2 * i + 1], states=result["states"], cuts=result["cuts"])
            else:
                row.update(frozen=dict(status=result["status"]), reanchored=dict(status=result["status"]), error=result.get("error"))
            rows.append(row); done.add(key)
    for a in alignment:
        key = (a["package"], a["alarm"])
        if key in done: continue
        ref = ledger[key]
        rows.append(dict(package=key[0], alarm=key[1], gt=ref["gt"], qualifier=ref["qualifier"], reference_status=ref["native_status"],
                         alignment=a["kind"], quilt_patches_undone=a["quilt_patches_undone"], frozen_coordinates=a["frozen"],
                         reanchored_coordinates=a["reanchored"], not_searched=skipped.get(key, "module_without_reanchored_alarm")))
    searched = [r for r in rows if "frozen" in r]
    def table(arm):
        return {str(g): Counter(r[arm]["status"] for r in searched if r["gt"] == g) for g in (1, 0)}
    moved = [r for r in searched if r["alignment"] == "reanchored"]
    summary = dict(ids=405, rows=len(rows), modules=len(jobs), searched_ids=len(searched), not_searched=Counter(r["not_searched"] for r in rows if "not_searched" in r),
                   budget=dict(max_states=states, timeout=seconds), frozen=table("frozen"), reanchored=table("reanchored"),
                   agreement_of_frozen_arm_with_reference=Counter((r["reference_status"], r["frozen"]["status"]) for r in searched).most_common(),
                   reanchored_ids=len(moved),
                   transitions_on_reanchored_ids={str(g): Counter((r["frozen"]["status"], r["reanchored"]["status"]) for r in moved if r["gt"] == g).most_common() for g in (1, 0)},
                   exact_flow={arm: {str(g): sum(r[arm]["status"] == "exact_flow" for r in searched if r["gt"] == g) for g in (1, 0)} for arm in ("frozen", "reanchored")},
                   path_search_ran={arm: {str(g): sum(r[arm]["status"] in ("exact_flow", "bounded_no_match", "no_modeled_flow") for r in searched if r["gt"] == g) for g in (1, 0)} for arm in ("frozen", "reanchored")})
    return rows, summary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--search", action="store_true", help="also run the paired module search")
    p.add_argument("--all-modules", action="store_true", help="search every module, not only those with a re-anchored alarm")
    p.add_argument("--workers", type=int, default=8)
    p.add_argument("--max-states", type=int, default=90000)
    p.add_argument("--timeout", type=float, default=120)
    a = p.parse_args()
    if a.out.exists(): p.error("fresh output directory required")
    records = read(GT)["records"]
    alignment = align(records)
    if len(alignment) != 405: raise ValueError("denominator")
    labels = {(r["package"], r["alarm_index"]): r["gt"]["label"] for r in records}
    a.out.mkdir(parents=True)
    kinds = Counter(x["kind"] for x in alignment)
    summary = dict(ids=405, alignment=kinds, by_label={str(g): Counter(x["kind"] for x in alignment if labels[x["package"], x["alarm"]] == g) for g in (1, 0)},
                   packages_with_patches_undone=sorted({(Path(x["root"]).name, len(x["quilt_patches_undone"])) for x in alignment if x["quilt_patches_undone"]}),
                   methods=Counter(m for x in alignment if x["kind"] == "reanchored" for m in x["method"].values()),
                   gt_sha256=__import__("hashlib").sha256(GT.read_bytes()).hexdigest())
    (a.out / "alignment.json").write_text(json.dumps(alignment, indent=2) + "\n")
    if a.search:
        rows, paired = search(alignment, a.out, a.workers, a.max_states, a.timeout, not a.all_modules)
        summary["paired_search"] = paired
        (a.out / "rows.json").write_text(json.dumps(rows, indent=2) + "\n")
        if (a.out / "trees").exists(): shutil.rmtree(a.out / "trees")
    (a.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
