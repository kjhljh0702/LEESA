"""Shared, denominator-preserving harness for typed checkers on Juliet and Debian.

A checker is a function ``analyze(bitcode: Path, ctx: dict) -> list[finding]``.
It never sees manifest flaw lines, GT labels, qualifiers or alarm lines:
``ctx`` holds only ``side`` ("bad"/"good"/"unit"), ``files`` (the sources of
the program), ``tmp`` (a scratch directory) and ``linked`` (the bitcode before
mem2reg). A finding is ``dict(file=<absolute path>, line=<int>, kind=<str>,
tier="must"|"potential", detail=<any JSON value>)``.

Tiers
  must       if the reported instruction executes on the stated path, the
             defect occurs. Only this tier feeds ``warn`` and headline counts.
  potential  everything weaker; counted separately, never mixed into ``warn``.

Juliet scoring (after analysis only): each side is compiled separately
(-DOMITGOOD / -DOMITBAD). bad hit = a finding at a manifest flaw line of the
case's own CWE; good warning = any finding in the case's files. A case that
cannot be built or analysed keeps its row with the reason and is never
counted as clean. Nothing here executes a target program.
"""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading

from juliet_suite import ROOT, digest, inventory, windows_flags

B = ROOT / "benchmarks"
SUITE = ROOT.parent / "JulietDB/C"
SDK = {"windows-gnu-x86_64": (ROOT / "build/juliet-windows-sdk", "x86_64"),
       "windows-gnu-i686": (ROOT / "build/juliet-win32-sdk", "i686")}
TIERS = ("must", "potential")
# A record of a check that the code passes because of a sanitizer (a guard, a check of a result, a clear,
# a bounding argument, ...). It names that sanitizer and never counts as a warning.
SANITIZED = "sanitized"
_lock = threading.Lock()
_flags = {}


def platform_flags(platform):
    """Compiler flags recorded for the platform on which the case was built before."""
    if platform in (None, "native"): return []
    with _lock:
        if platform not in _flags:
            sdk, arch = SDK[platform]
            holder = Path(tempfile.mkdtemp(prefix="leesa-typed-vfs-"))
            _flags[platform] = windows_flags(sdk, holder, arch)
        return list(_flags[platform])


def juliet_cases(cwes=None):
    """Every manifest case of the given CWEs with its recorded target platform."""
    cases, inputs = inventory(SUITE)
    recorded = {}
    with (B / "juliet_all_platforms/cases.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            recorded[r["case_id"]] = (r["target_platform"], r["status"])
    out = []
    for name, cwe, files, flaws in cases:
        if cwes and cwe not in cwes: continue
        platform, status = recorded[name]
        out.append(dict(name=name, cwe=cwe, files=files, flaws=flaws, platform=platform, ledger_status=status))
    return out, inputs


def compile_program(units, flags, cwd, tmp, timeout=120):
    """Sources -> (linked.bc, ssa.bc) with the flags used by the other LEESA passes."""
    tmp = Path(tmp)
    objects = []
    for i, unit in enumerate(units):
        unit = Path(unit)
        obj = tmp / ("%d.bc" % i)
        cc = "clang-10" if unit.suffix == ".c" else "clang++-10"
        subprocess.run([cc, *flags, "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only",
                        "-emit-llvm", "-c", str(unit), "-o", str(obj)],
                       cwd=cwd, check=True, capture_output=True, timeout=timeout)
        objects.append(str(obj))
    linked = tmp / "linked.bc"
    if len(objects) > 1:
        subprocess.run(["llvm-link-10", *objects, "-o", str(linked)], cwd=cwd, check=True, capture_output=True, timeout=timeout)
    else:
        os.replace(objects[0], linked)
    ssa = tmp / "ssa.bc"
    subprocess.run(["opt-10", "-mem2reg", str(linked), "-o", str(ssa)], cwd=cwd, check=True, capture_output=True, timeout=timeout)
    return linked, ssa


INLINER = ROOT / "build/leesa-inline"


# The inlined views (build/leesa-inline): "inlined" also inlines the targets of devirtualised calls;
# "inlined_calls" calls them directly without inlining them, so a constant argument does not fold into the
# callee (a sign extension of a constant would otherwise become a plain constant).
INLINED_VIEWS = (("inlined", ()), ("inlined_calls", ("--keep-virtual-calls",)))


def inlined_view(linked, tmp, timeout=120, name="inlined", flags=()):
    """The same program with every defined function inlined (then SROA, mem2reg): build/leesa-inline.
    Returns the bitcode path, or None when the view cannot be built (the normal view is still analysed)."""
    out = Path(tmp) / (name + ".bc")
    try:
        subprocess.run([str(INLINER), str(linked), str(out), *flags], check=True, capture_output=True, timeout=timeout)
        return out
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
        return None


def analyze_views(analyze, ssa, ctx, inlined, linked, tmp):
    """Findings of the normal view and, if asked, of each inlined view: a must claim about any view is a claim
    about the program. Duplicates (same file, line, kind, tier) are kept once, from the first view that has them."""
    found = list(analyze(ssa, ctx))
    status = None
    if inlined:
        seen = {(f["file"], f["line"], f["kind"], f["tier"]) for f in found}
        missing = []
        for name, flags in INLINED_VIEWS:
            view = inlined_view(linked, tmp, name=name, flags=flags)
            if view is None: missing.append(name); continue
            for f in analyze(view, dict(ctx, view=name)):
                k = (f["file"], f["line"], f["kind"], f["tier"])
                if k not in seen:
                    seen.add(k); f = dict(f, detail=dict(f.get("detail") or {}, view=name)); found.append(f)
        if missing: status = "inlined_view_unavailable:" + ",".join(missing)
    return found, status


def _normalise(findings, files):
    out = []
    for f in findings:
        tier = f.get("tier")
        if tier not in TIERS and tier != SANITIZED: raise ValueError("finding without a valid tier: %r" % (f,))
        path = os.path.normpath(str(f["file"]))
        out.append(dict(file=path, line=int(f["line"]), kind=str(f["kind"]), tier=tier, detail=f.get("detail")))
    return [f for f in out if files is None or f["file"] in files]


_NONCODE = None


def _proxies(path, line):
    """Lines standing in for a flaw annotation placed on a line without code.

    If the annotated line is blank, a comment, or only ';' / braces, the
    following lines of the same kind (at most four, up to and including the
    next closing brace) are accepted too. A line that is only a comment
    annotates the statement after it: the first code line after those is
    accepted as well. Returns [] for a line with code.
    """
    import re
    try: text = Path(path).read_text(errors="replace").split("\n")
    except OSError: return []
    noncode = lambda t: re.fullmatch(r"\s*(;|\{|\}|/\*.*\*/|//.*|\*.*|)\s*(/\*.*\*/|//.*)?\s*", t) is not None
    comment = lambda t: re.fullmatch(r"\s*(/\*.*\*/|//.*)\s*", t) is not None
    if not 0 < line <= len(text) or not noncode(text[line - 1]): return []
    out = []
    for n in range(line + 1, min(len(text), line + 4) + 1):
        if not noncode(text[n - 1]):
            if comment(text[line - 1]): out.append(n)
            break
        out.append(n)
    return out


def juliet_one(case, analyze, link_support=False, separate_drivers=False, kind_cwes=None, flaw_proxy=False, inlined=False):
    row = dict(case=case["name"], cwe=case["cwe"], platform=case["platform"])
    if None in case["files"]: return dict(row, status="missing_or_ambiguous_file")
    files = [os.path.normpath(str(Path(f).resolve())) for f in case["files"]]
    units = [f for f in files if Path(f).suffix in (".c", ".cpp")]
    if not units: return dict(row, status="no_translation_unit")
    own = [(Path(f).name, n) for filename, n, k in case["flaws"] for f in files if Path(f).name == filename and k == case["cwe"]]
    if not own: return dict(row, status="no_annotation_for_cwe")
    proxy = set()
    if flaw_proxy:
        for filename, n, k in case["flaws"]:
            for f in files:
                if Path(f).name == filename and k == case["cwe"]:
                    proxy.update((filename, m) for m in _proxies(f, n))
        proxy -= set(own)
    sides = (("bad", "-DOMITGOOD"),) if case["ledger_status"] == "bad_only" else (("bad", "-DOMITGOOD"), ("good", "-DOMITBAD"))
    try: base = platform_flags(case["platform"])
    except Exception as e: return dict(row, status="platform_headers_unavailable", error=repr(e)[:300])
    for side, omit in sides:
        with tempfile.TemporaryDirectory(prefix="leesa-typed-") as tmp:
            # True: the support routines of testcasesupport/io.c; a list names the support files to link. A support
            # file other than io.c is linked only when the case's own units use it (std_thread.c: stdThread*), and
            # dropped again if the program does not build with it (std_thread.c's Windows branch uses SEH).
            if isinstance(link_support, (list, tuple)):
                def uses(n):
                    if n == "io.c": return True
                    word = {"std_thread.c": "stdThread"}.get(n)
                    return word is not None and any(word in Path(u).read_text(errors="replace") for u in units)
                extra = [str(SUITE / "testcasesupport" / n) for n in link_support if uses(n)]
            else:
                extra = [str(SUITE / "testcasesupport/io.c")] if link_support else []
            flags = [*base, omit, "-DINCLUDEMAIN", "-w", "-I" + str(SUITE / "testcasesupport")]
            programs = None
            try:
                try:
                    programs = [compile_program(units + extra, flags, SUITE, tmp)]
                except subprocess.CalledProcessError:
                    base_extra = [x for x in extra if Path(x).name == "io.c"]
                    if base_extra == extra: raise
                    extra = base_extra
                    for p in Path(tmp).iterdir():
                        if p.is_file(): p.unlink()
                    programs = [compile_program(units + extra, flags, SUITE, tmp)]
                sources = [units + extra]
            except subprocess.CalledProcessError as e:
                text = e.stderr.decode(errors="replace")
                # Some cases ship each implementation as its own program (one main
                # per unit). Opt-in: analyse every unit as a separate program.
                if separate_drivers and len(units) > 1 and "globals named 'main'" in text:
                    try:
                        programs = []; sources = []
                        for i, u in enumerate(units):
                            sub = Path(tmp) / ("program%d" % i); sub.mkdir()
                            programs.append(compile_program([u] + extra, flags, SUITE, sub))
                            sources.append([u] + extra)
                        row["separate_drivers"] = True
                    except subprocess.CalledProcessError as e2:
                        return dict(row, status="build_error", side=side, error=e2.stderr.decode(errors="replace")[-400:])
                else:
                    return dict(row, status="build_error", side=side, error=text[-400:])
            except (OSError, subprocess.TimeoutExpired) as e:
                return dict(row, status="build_error", side=side, error=repr(e)[:300])
            try:
                found = []
                for (linked, ssa), srcs in zip(programs, sources):
                    # units / flags / cwd let a checker compile the same program differently (e.g. with full -g).
                    got, vstatus = analyze_views(analyze, ssa, dict(side=side, files=list(files), tmp=tmp, linked=linked, units=srcs,
                                                                    flags=flags, cwd=str(SUITE)), inlined, linked, Path(linked).parent)
                    if vstatus: row.setdefault("view_status", {})[side] = vstatus
                    found += _normalise(got, set(files))
            except Exception as e:
                return dict(row, status="analysis_error", side=side, error=repr(e)[:400])
        at = lambda f: (Path(f["file"]).name, f["line"])
        # Every finding with its detail, for the alarm report (benchmarks/leesa_report.py).
        def compact(f):
            d = json.dumps(f.get("detail"), default=str)
            return dict(file=f["file"], line=f["line"], kind=f["kind"], tier=f["tier"],
                        detail=f.get("detail") if len(d) <= 4000 else {"truncated": d[:4000]})
        report = [compact(f) for f in found]
        sanitized = [f for f in found if f["tier"] == SANITIZED]
        found = [f for f in found if f["tier"] != SANITIZED]
        part = dict(findings=len(found), kinds=sorted({f["kind"] for f in found}), report=report,
                    sanitized_kinds=sorted({f["kind"] for f in sanitized}))
        if kind_cwes is not None:
            # Juliet code of one CWE may contain incidental flaws of another. Findings
            # whose kind the checker assigns to other CWEs are kept, but scored apart.
            other = [f for f in found if case["cwe"] not in kind_cwes.get(f["kind"], ())]
            found = [f for f in found if case["cwe"] in kind_cwes.get(f["kind"], ())]
            part.update(other_cwe_kinds=sorted({f["kind"] for f in other}),
                        warn_other_cwe=any(f["tier"] == "must" for f in other),
                        lines_other_cwe=sorted({at(f) for f in other if f["tier"] == "must"}))
        for tier in TIERS:
            mine = [f for f in found if f["tier"] == tier]
            key = "warn" if tier == "must" else "warn_" + tier
            part[key] = any(at(f) in own or at(f) in proxy for f in mine) if side == "bad" else bool(mine)
            if side == "bad" and tier == "must" and proxy:
                part["via_proxy_only"] = part[key] and not any(at(f) in own for f in mine)
            part["lines_" + tier] = sorted({at(f) for f in mine})
            if side == "bad": part["off_flaw_" + tier] = sorted({at(f) for f in mine if at(f) not in own and at(f) not in proxy})
        row[side] = part
    return dict(row, status="checked" if len(sides) == 2 else "bad_only")


def run_juliet(cwes, analyze, out, workers=4, limit=0, link_support=False, tools=(), separate_drivers=False, kind_cwes=None,
               flaw_proxy=False, inlined=False):
    """Run ``analyze`` over every manifest case of ``cwes``; write summary.json and rows.json."""
    out = Path(out)
    if out.exists(): raise ValueError("fresh output directory required")
    cases, inputs = juliet_cases(set(cwes))
    if limit: cases = cases[::max(1, len(cases) // limit)]
    before = {Path(t).name: digest(Path(t)) for t in (list(tools) + ([INLINER] if inlined else []))}
    with ThreadPoolExecutor(workers) as pool:
        rows = list(pool.map(lambda c: juliet_one(c, analyze, link_support, separate_drivers, kind_cwes, flaw_proxy, inlined), cases))
    if before != {Path(t).name: digest(Path(t)) for t in (list(tools) + ([INLINER] if inlined else []))}: raise ValueError("changed binary")
    def count(rs):
        paired = [r for r in rs if r["status"] == "checked"]
        single = [r for r in rs if r["status"] == "bad_only"]
        return dict(manifest_cases=len(rs), pairs=len(paired), bad_only=len(single),
                    not_analysed=len(rs) - len(paired) - len(single),
                    bad_must=sum(r["bad"]["warn"] for r in paired), good_must=sum(r["good"]["warn"] for r in paired),
                    bad_must_and_good_clean=sum(r["bad"]["warn"] and not r["good"]["warn"] for r in paired),
                    bad_potential=sum(r["bad"]["warn_potential"] for r in paired),
                    good_potential=sum(r["good"]["warn_potential"] for r in paired),
                    bad_only_must=sum(r["bad"]["warn"] for r in single),
                    bad_must_via_proxy=sum(r["bad"].get("via_proxy_only", False) for r in paired + single),
                    good_other_cwe_must=sum(r["good"].get("warn_other_cwe", False) for r in paired),
                    bad_other_cwe_must=sum(r["bad"].get("warn_other_cwe", False) for r in paired + single),
                    bad_must_off_flaw_line=sum(bool(r["bad"]["off_flaw_must"]) for r in paired + single))
    by = defaultdict(list)
    for r in rows: by[r["cwe"]].append(r)
    summary = dict(inputs=inputs, tools=before, sampled=bool(limit), status=Counter(r["status"] for r in rows),
                   kind_cwes={k: sorted(v) for k, v in kind_cwes.items()} if kind_cwes else None, flaw_proxy=flaw_proxy,
                   all=count(rows), by_cwe={k: count(v) for k, v in sorted(by.items())})
    out.mkdir(parents=True)
    for name, data in (("summary", summary), ("rows", rows)):
        (out / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")
    return summary


def run_debian(analyze, out, workers=4, tools=(), inlined=False):
    """Real-code control: the 157 verified sink units of the Debian 405 alarms.

    Labels are joined after analysis. Use it to look for false positives; a rule
    must never be adjusted to an alarm line, package or label.
    """
    out = Path(out)
    if out.exists(): raise ValueError("fresh output directory required")
    d = B / "debian405_caller_extents"
    alarms = json.loads((d / "alarms.json").read_bytes()); builds = json.loads((d / "builds.json").read_bytes())
    coords = {(r["package"], r["alarm"]): r for r in json.loads((B / "debian405_direct_operand_coverage/rows.json").read_bytes())}
    if len(alarms) != 405 or len(coords) != 405: raise ValueError("denominator")
    before = {Path(t).name: digest(Path(t)) for t in (list(tools) + ([INLINER] if inlined else []))}
    # A Debian unit is one translation unit of a larger program, even when it defines main:
    # the tools must not treat its external globals as fully visible.
    os.environ["LEESA_OPEN_PROGRAM"] = "1"
    def one(b):
        if b["error"]: return b["file"], dict(status="build_receipt_error")
        if digest(Path(b["file"])) != b["sha256"]: return b["file"], dict(status="source_changed")
        with tempfile.TemporaryDirectory(prefix="leesa-typed-") as tmp:
            try: linked, ssa = compile_program([b["file"]], b["flags"], b["cwd"], tmp)
            except (subprocess.CalledProcessError, OSError, subprocess.TimeoutExpired) as e:
                return b["file"], dict(status="build_error", error=repr(e)[:300])
            try:
                got, _ = analyze_views(analyze, ssa, dict(side="unit", files=[b["file"]], tmp=tmp, linked=linked, units=[b["file"]],
                                                          flags=b["flags"], cwd=b["cwd"]), inlined, linked, tmp)
                found = _normalise(got, None)
            except Exception as e: return b["file"], dict(status="analysis_error", error=repr(e)[:400])
        return b["file"], dict(status="checked", findings=found)
    with ThreadPoolExecutor(workers) as pool: units = dict(pool.map(one, builds))
    if before != {Path(t).name: digest(Path(t)) for t in (list(tools) + ([INLINER] if inlined else []))}: raise ValueError("changed binary")
    rows = []
    for r in alarms:
        u = units.get(r.get("unit"))
        c = coords[r["package"], r["alarm"]]
        row = dict(package=r["package"], alarm=r["alarm"], gt=r["gt"], qualifier=r["qualifier"], source=c["source"], sink=c["sink"],
                   status="no_unit_in_named_target" if not r.get("unit") else u["status"] if u else "unit_without_receipt")
        if row["status"] == "checked":
            for end in ("source", "sink"):
                row["at_" + end] = sorted({(f["kind"], f["tier"]) for f in u["findings"] if [f["file"], f["line"]] == list(c[end])})
        rows.append(row)
    flagged = sorted({(f["file"], f["line"], f["kind"], f["tier"]) for u in units.values() if u["status"] == "checked" for f in u["findings"]})
    def at(end, tier):
        return {str(g): sum(any(t == tier for _, t in r.get("at_" + end, ())) for r in rows if r["gt"] == g) for g in (1, 0)}
    summary = dict(ids=405, row_status=Counter(r["status"] for r in rows), units=len(builds),
                   unit_status=Counter(u["status"] for u in units.values()), tools=before,
                   flagged_lines={t: sum(1 for f in flagged if f[3] == t) for t in TIERS},
                   flagged_by_kind=Counter(f[2] + "/" + f[3] for f in flagged),
                   alarms_with_finding_at_sink={t: at("sink", t) for t in TIERS},
                   alarms_with_finding_at_source={t: at("source", t) for t in TIERS})
    out.mkdir(parents=True)
    # Every finding per unit, with its detail, for the alarm report (benchmarks/leesa_report.py).
    def compact(f):
        d = json.dumps(f.get("detail"), default=str)
        return dict(f, detail=f.get("detail") if len(d) <= 4000 else {"truncated": d[:4000]})
    (out / "units.json").write_text(json.dumps({k: dict(v, findings=[compact(f) for f in v.get("findings", [])]) for k, v in units.items()}) + "\n")
    for name, data in (("summary", summary), ("rows", rows), ("flagged", [list(f) for f in flagged])):
        (out / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")
    return summary
