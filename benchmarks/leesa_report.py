"""LEESA alarm report, in the spirit of Infer's report.json / report.txt.

  juliet OUT --checker NAME=DIR ...    (typed_run.py result directories; --buffer DIR for the buffer harness)
  debian OUT --checker NAME=DIR ... --ledger DIR --sink-conditions DIR

Every alarm names its claim (the module's CLAIMS text), where it is (file, line, procedure), the
source and sink when the claim has them, and a bug trace built from the positions the checker
recorded. A check that the code passes because of a sanitizer (a guard, a check of a result, a
clear, a bounding argument, ...) is reported separately with that sanitizer and its position.

Juliet: one report entry per alarm (bad and good sides), a verdict per manifest case, and the
sanitizers seen on the good side. Debian: one entry per Infer alarm, with Infer's own trace, the
LEESA verdict and its evidence; ground-truth labels appear only in evaluation.json.
"""
import argparse
from collections import Counter, defaultdict
import importlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "benchmarks")]
from unified_ledger import RELEVANT


def read(p):
    return json.loads(Path(p).read_bytes())


# ---------------------------------------------------------------- procedures (best effort, from the source text)
_FUNCS = {}
_DEF = re.compile(r"^(?!\s)(?!(?:if|for|while|switch|return|typedef|struct|enum|union|class|namespace|else|do|case|default)\b)"
                  r"[A-Za-z_][\w\s\*&:<>,~]*?\b([A-Za-z_~][\w:~]*)\s*\([^;]*$")


def procedure(path, line):
    if path not in _FUNCS:
        starts = []
        try:
            for n, text in enumerate(Path(path).read_text(errors="replace").split("\n"), 1):
                m = _DEF.match(text)
                if m and not text.rstrip().endswith(";"): starts.append((n, m.group(1)))
        except OSError: pass
        _FUNCS[path] = starts
    best = None
    for n, name in _FUNCS[path]:
        if n <= line: best = name
        else: break
    return best


# ---------------------------------------------------------------- traces from recorded positions
def _is_pos(v):
    return isinstance(v, list) and len(v) >= 2 and isinstance(v[0], str) and isinstance(v[1], int) and ("/" in v[0] or "." in v[0])


ROLE = {"context": "calling context", "producer": "resource produced", "first_release": "first release", "then": "later event",
        "object": "object allocated", "call": "call", "use": "sensitive use", "check_after": "null check after the dereference",
        "test": "null test", "sanitizer_at": "sanitizer", "overwrites": "overwritten store", "overwritten_at": "overwriting store",
        "apis": "API result", "released_at": "released", "initialised": "mutex initialised", "returns_locked": "returns with the lock held",
        "locked": "locked", "registered": "handler registered", "original": "original block allocated", "null_test": "NULL test of the result",
        "returns": "return reached without a release", "open": "opened by name", "check": "checked by name"}


def trace_of(detail, here, here_desc):
    steps = []
    def add(v, key):
        if _is_pos(v): steps.append(dict(filename=v[0], line_number=v[1], description=ROLE.get(key, key)))
        elif isinstance(v, list):
            for x in v:
                if isinstance(x, list) and len(x) == 2 and isinstance(x[0], str) and _is_pos(x[1]):
                    steps.append(dict(filename=x[1][0], line_number=x[1][1], description="%s %s" % (ROLE.get(key, key), x[0])))
                else: add(x, key)
    for k, v in (detail or {}).items():
        if k != "sanitizer_at": add(v, k)
    steps.append(dict(filename=here[0], line_number=here[1], description=here_desc))
    seen, out = set(), []
    for s in steps:
        key = (s["filename"], s["line_number"], s["description"])
        if key not in seen: seen.add(key); out.append(s)
    return out


def facts(detail):
    keep = []
    for k, v in (detail or {}).items():
        if isinstance(v, (int, float, str, bool)) and k not in ("sanitizer", "tier") and not (isinstance(v, str) and len(v) > 120):
            keep.append("%s=%s" % (k, v))
        elif k == "range_signed" and isinstance(v, list): keep.append("range=[%s, %s]" % tuple(v[:2]))
    return ", ".join(keep)


def sanitizer_of(detail):
    at = (detail or {}).get("sanitizer_at")
    where = [a for a in (at if isinstance(at, list) and at and isinstance(at[0], list) else [at]) if _is_pos(a)] if at else []
    return dict(sanitizer=(detail or {}).get("sanitizer"), would_be=(detail or {}).get("would_be"),
                at=[dict(filename=a[0], line_number=a[1]) for a in where])


def module(name):
    try: return importlib.import_module("typed_" + name)
    except ImportError: return None


def entry(checker, f, claims, kind_cwes):
    kind, tier, detail = f["kind"], f["tier"], f.get("detail") or {}
    trace = trace_of(detail, (f["file"], f["line"]), "here: " + kind)
    e = dict(checker=checker, bug_type=kind.upper(), kind=kind, tier=tier,
             severity={"must": "ERROR", "potential": "WARNING", "sanitized": "INFO"}.get(tier, "INFO"),
             cwe=sorted(kind_cwes.get(kind, ())) if kind_cwes else [], file=f["file"], line=f["line"],
             procedure=procedure(f["file"], f["line"]),
             qualifier=(claims.get(kind + "_on_some_path") if "on_some_path" in str(detail.get("role", "")) else None) or
                       claims.get(kind) or claims.get(detail.get("would_be"), ""),
             facts=facts(detail), bug_trace=trace)
    if len(trace) > 1: e["source"] = trace[0]
    e["sink"] = trace[-1]
    if tier == "sanitized": e["sanitizer"] = sanitizer_of(detail)
    return e


# ---------------------------------------------------------------- Juliet
def juliet(checkers, buffer_dir, out):
    import typed_common
    cases = {c["name"]: c for c in typed_common.juliet_cases()[0]}
    alarms, sanitized = [], []
    per_case = defaultdict(lambda: dict(bad=dict(alarms=[], sanitizers=[]), good=dict(alarms=[], sanitizers=[]), checkers=[], status={}))
    for name, d in checkers:
        mod = module(name)
        claims = getattr(mod, "CLAIMS", {}) if mod else {}
        kc = getattr(mod, "KIND_CWES", None) if mod else None
        proxy = bool(getattr(mod, "FLAW_PROXY", False)) if mod else False
        for r in read(Path(d) / "rows.json"):
            pc = per_case[r["case"]]; pc["checkers"].append(name); pc["status"][name] = r["status"]
            flaws = {(fn, n) for fn, n, k in cases[r["case"]]["flaws"]} if r["case"] in cases else set()
            if proxy and r["case"] in cases:
                # the lines a flaw annotation on a line without code stands for (as the checker's run scored them)
                c_ = cases[r["case"]]
                for fn, n, k in c_["flaws"]:
                    if k != c_["cwe"]: continue
                    for f_ in c_["files"]:
                        if f_ and Path(f_).name == fn: flaws |= {(fn, m) for m in typed_common._proxies(f_, n)}
            for side in ("bad", "good"):
                part = r.get(side) or {}
                found = part.get("report")
                if found is None and (part.get("lines_must") or part.get("lines_potential")):
                    # a run that kept only the warned lines (no finding detail): one entry per line, of the case's kinds
                    files = {Path(x).name: x for x in (cases[r["case"]]["files"] if r["case"] in cases else []) if x}
                    own = [k for k in (part.get("kinds") or []) if kc is None or r["cwe"] in kc.get(k, ())] or list(part.get("kinds") or [])
                    found = []
                    for tier, key in (("must", "lines_must"), ("potential", "lines_potential")):
                        for fn, ln in part.get(key) or []:
                            found.append(dict(file=files.get(fn, fn), line=ln, kind=own[0] if own else name, tier=tier,
                                              detail={"recorded": "the warned line only (this run kept no finding detail)",
                                                      "kinds_of_side": ", ".join(own)}))
                for f in found or []:
                    e = entry(name, f, claims, kc)
                    e.update(corpus="juliet", case=r["case"], case_cwe=r["cwe"], side=side,
                             at_flaw_line=(Path(f["file"]).name, f["line"]) in flaws,
                             case_kind=bool(kc is None or r["cwe"] in kc.get(f["kind"], ())))
                    if f["tier"] == "sanitized":
                        sanitized.append(e); pc[side]["sanitizers"].append(len(sanitized) - 1)
                    else:
                        alarms.append(e); pc[side]["alarms"].append(len(alarms) - 1)
    if buffer_dir:
        for r in read(Path(buffer_dir) / "rows.json"):
            pc = per_case[r["case"]]; pc["checkers"].append("buffer"); pc["status"]["buffer"] = r["status"]
            flaws = {(fn, n) for fn, n, k in cases[r["case"]]["flaws"]} if r["case"] in cases else set()
            for side in ("bad", "good"):
                part = r.get(side) or {}
                for tier, key in (("must", "warned"), ("potential", "warned_potential"), ("potential", "warned_subobject")):
                    for fl in part.get(key, []):
                        kinds = (part.get("kinds") or {}).get("must" if key == "warned" else "potential" if key == "warned_potential" else "subobject", [])
                        e = dict(checker="buffer", bug_type="BUFFER_OVERRUN", kind="/".join(kinds) or "buffer_write_exceeds", tier=tier,
                                 severity="ERROR" if tier == "must" else "WARNING", cwe=[r["cwe"]], file=fl[0], line=fl[1],
                                 procedure=procedure(fl[0], fl[1]), qualifier="A write at this line exceeds the capacity of its destination.",
                                 facts="", bug_trace=[dict(filename=fl[0], line_number=fl[1], description="write")],
                                 sink=dict(filename=fl[0], line_number=fl[1], description="write"),
                                 corpus="juliet", case=r["case"], case_cwe=r["cwe"], side=side,
                                 at_flaw_line=(Path(fl[0]).name, fl[1]) in flaws, case_kind=True)
                        alarms.append(e); pc[side]["alarms"].append(len(alarms) - 1)
    rows = []
    for name, c in sorted(cases.items()):
        pc = per_case.get(name)
        if not pc:
            rows.append(dict(case=name, cwe=c["cwe"], verdict="no_typed_checker", bad=None, good=None)); continue
        bad = [alarms[i] for i in pc["bad"]["alarms"]]; good = [alarms[i] for i in pc["good"]["alarms"]]
        hit = [a for a in bad if a["tier"] == "must" and a["case_kind"] and a["at_flaw_line"]]
        gw = [a for a in good if a["tier"] == "must" and a["case_kind"]]
        statuses = set(pc["status"].values())
        analysed = bool(statuses & {"checked", "bad_only"})
        rows.append(dict(case=name, cwe=c["cwe"], checkers=sorted(set(pc["checkers"])),
                         verdict=("not_analysed" if not analysed else "detected" if hit and not gw else "detected_good_warned" if hit
                                  else "good_warned" if gw else "missed"),
                         bad=dict(alarms_at_flaw=[pc["bad"]["alarms"][bad.index(a)] for a in hit], alarms=pc["bad"]["alarms"],
                                  sanitizers=pc["bad"]["sanitizers"]),
                         good=dict(warnings=[pc["good"]["alarms"][good.index(a)] for a in gw], alarms=pc["good"]["alarms"],
                                   sanitizers=pc["good"]["sanitizers"],
                                   sanitizer_kinds=sorted({sanitized[i]["kind"] for i in pc["good"]["sanitizers"]}))))
    out.mkdir(parents=True, exist_ok=False)
    for i, a in enumerate(alarms): a["id"] = i
    for i, a in enumerate(sanitized): a["id"] = i
    (out / "report.json").write_text(json.dumps(alarms) + "\n")
    (out / "sanitized.json").write_text(json.dumps(sanitized) + "\n")
    (out / "cases.json").write_text(json.dumps(rows) + "\n")
    with (out / "report.txt").open("w") as t:
        # one entry per (case side, file, line, kind, tier): the first trace, and how many other calling contexts /
        # views gave the same claim (report.json keeps every one)
        groups = {}
        for a in alarms:
            if not (a["case_kind"] and a["tier"] in ("must", "potential")): continue
            k = (a.get("case"), a["side"], a["file"], a["line"], a["bug_type"], a["tier"])
            if k in groups: groups[k][1] += 1
            else: groups[k] = [a, 0]
        for a, more in groups.values():
            t.write("%s:%d: %s: %s [%s, %s, %s side%s]\n  %s%s%s\n" % (a["file"], a["line"], a["severity"].lower(), a["bug_type"],
                    a["checker"], a["tier"], a["side"], ", at the flaw line" if a["at_flaw_line"] else "",
                    a["qualifier"], ("\n  facts: " + a["facts"]) if a["facts"] else "",
                    ("\n  (the same claim in %d other calling context(s) / view(s))" % more) if more else ""))
            for s in a["bug_trace"]: t.write("    %s:%d  %s\n" % (Path(s["filename"]).name, s["line_number"], s["description"]))
            t.write("\n")
    # One block per manifest case: the verdict, the alarms at the flaw (with their traces) and, for the good
    # side, the sanitizers that explain why the same checks pass there.
    def where(x): return "%s:%d" % (Path(x["filename"]).name, x["line_number"])
    with (out / "cases.txt").open("w") as t:
        for r in rows:
            t.write("== %s  [CWE-%d]  %s\n" % (r["case"], r["cwe"], r["verdict"]))
            if not r.get("bad"): t.write("\n"); continue
            for i in r["bad"]["alarms_at_flaw"][:3]:
                a_ = alarms[i]
                t.write("  BAD  %s:%d %s (%s, %s)\n       %s%s\n" % (Path(a_["file"]).name, a_["line"], a_["bug_type"], a_["checker"], a_["tier"],
                        a_["qualifier"][:200], ("  [" + a_["facts"][:160] + "]") if a_["facts"] else ""))
                if len(a_["bug_trace"]) > 1: t.write("       trace: " + " -> ".join("%s %s" % (where(s_), s_["description"]) for s_ in a_["bug_trace"][-6:]) + "\n")
            if r["verdict"] == "missed":
                t.write("  BAD  no must-tier alarm at a flaw line (%d other alarms)\n" % len(r["bad"]["alarms"]))
            for i in r["good"]["warnings"][:3]:
                a_ = alarms[i]; t.write("  GOOD WARNING %s:%d %s (%s)\n" % (Path(a_["file"]).name, a_["line"], a_["bug_type"], a_["checker"]))
            seen_ = set()
            for i in r["good"]["sanitizers"]:
                z = sanitized[i]; sz = z.get("sanitizer") or {}
                key = (z["kind"], z["line"])
                if key in seen_ or len(seen_) >= 6: continue
                seen_.add(key)
                at = ", ".join(where(x) for x in sz.get("at", [])[:3])
                t.write("  GOOD sanitizer %s:%d %s%s: %s%s\n" % (Path(z["file"]).name, z["line"], z["kind"],
                        (" (instead of " + sz["would_be"] + ")") if sz.get("would_be") else "", sz.get("sanitizer") or "",
                        (" @ " + at) if at else ""))
            t.write("\n")
    v = Counter(r["verdict"] for r in rows)
    with_san = sum(1 for r in rows if r.get("good") and r["good"]["sanitizers"])
    summary = dict(cases=len(rows), verdicts=dict(v), alarms=len(alarms), alarms_by_tier=dict(Counter(a["tier"] for a in alarms)),
                   sanitizer_records=len(sanitized), good_sides_with_a_named_sanitizer=with_san,
                   sanitizer_kinds=dict(Counter(a["kind"] for a in sanitized if a["side"] == "good")))
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


# ---------------------------------------------------------------- Debian
def debian(checkers, ledger_dir, sinkcond_dir, out):
    gt = read(ROOT.parent / "debian_source_refetch_20260514/debian_gt_infer_source_matched.json")["records"]
    led = {(r["package"], r["alarm"]): r for r in read(Path(ledger_dir) / "rows.json")}
    sc = {(r["package"], r["alarm"]): r for r in read(Path(sinkcond_dir) / "rows.json")} if sinkcond_dir else {}
    units = {}
    mods = {}
    for name, d in checkers:
        p = Path(d) / "units.json"
        if p.is_file(): units[name] = read(p)
        mods[name] = module(name)
    entries, evals = [], []
    for g in gt:
        key = (g["package"], g["alarm_index"]); L = led[key]
        inf = g["infer"]
        trace = inf.get("bug_trace") or []
        while trace and isinstance(trace[0], list): trace = trace[0]
        sink = L.get("sink") or [None, None]
        # LEESA findings at the (re-anchored) sink line, and in the sink's procedure, by checker.
        at_sink, sanit = [], []
        for name, u in units.items():
            mod = mods.get(name); claims = getattr(mod, "CLAIMS", {}) if mod else {}; kc = getattr(mod, "KIND_CWES", None) if mod else None
            for unit in u.values():
                for f in unit.get("findings", []):
                    if [f["file"], f["line"]] == list(sink):
                        e = entry(name, f, claims, kc)
                        (sanit if f["tier"] == "sanitized" else at_sink).append(e)
        s = sc.get(key) or {}
        relevant = L.get("typed_relevant_at_sink", [])
        rel = RELEVANT.get(inf.get("qualifier"), lambda k: False)
        def speaks(e):
            k = e["kind"] if e["tier"] != "sanitized" else ((e.get("sanitizer") or {}).get("would_be") or e["kind"])
            return rel(k) or (inf.get("qualifier") == "BufferOverflow." and e["checker"] == "buffer")
        other_at_sink = [e for e in at_sink if not speaks(e)]
        at_sink = [e for e in at_sink if speaks(e)]
        sanit = [e for e in sanit if speaks(e)]
        verdict, why = None, []
        if L["flow_evidence"] and L["condition_evidence"]: verdict = "confirmed"
        elif L["condition_evidence"]: verdict = "condition_only"
        elif L["flow_evidence"] and L.get("condition_evidence_potential"): verdict = "likely"
        elif L.get("sink_input_flow") and L.get("condition_evidence_potential"):
            verdict = "likely"; why.append("an input routine of the sink unit reaches the wrapping size arithmetic (typed flow)")
        elif L.get("condition_bounded_locally") and inf.get("qualifier") == "BufferOverflow.":
            verdict = "copy_length_cannot_exceed"
            for cp in s.get("copies") or []:
                gs = [g for g in cp.get("guards", []) if _is_pos(g)]
                callee = cp.get("callee") or "the call"
                if gs:
                    why.append("the length operand of %s is at most what the destination has left (%s bytes) under the guard(s) at line %s"
                               % (callee, cp.get("capacity_left"), ", ".join(str(g[1]) for g in gs)))
                    at = [dict(filename=g[0], line_number=g[1]) for g in gs]
                else:
                    why.append("the length operand of %s is at most what the destination has left (%s bytes): this call cannot "
                               "write past the destination" % (callee, cp.get("capacity_left")))
                    at = [dict(filename=cp["at"][0], line_number=cp["at"][1])] if cp.get("at") else []
                sanit.append(dict(checker="sink_condition", kind="copy_length_bounded", tier="sanitized",
                                  sanitizer=dict(sanitizer="the length operand of %s cannot exceed the %s bytes left in the destination"
                                                 % (callee, cp.get("capacity_left")), at=at)))
        elif L.get("condition_bounded_locally"):
            verdict = "size_arithmetic_cannot_wrap"
            def guards_of(o):
                g = o.get("guards") or []
                return [g] if _is_pos(g) else [x for x in g if _is_pos(x)]
            parts = []
            for o in (s.get("bounded") or []):
                line = (o.get("at") or [None, None])[1]
                if o.get("sanitizer"): parts.append("%s at line %s: %s" % (o.get("op"), line, o["sanitizer"]))
                elif guards_of(o): parts.append("%s at line %s: bounded by the guard(s) at line %s" % (o.get("op"), line, ", ".join(str(x[1]) for x in guards_of(o))))
                else: parts.append("%s at line %s: no wrap for the admitted operand ranges" % (o.get("op"), line))
            why.append("every add/sub/mul feeding the sink was evaluated and none can wrap (" + "; ".join(dict.fromkeys(parts)) +
                       "); this does not exclude other forms of the alarm's condition")
        elif L["flow_evidence"]: verdict = "flow_only"
        elif L.get("condition_evidence_potential"): verdict = "condition_potential_only"
        elif L["path_checked"]: verdict = "searched_no_evidence"
        else: verdict = "not_searched"
        if verdict == "not_searched": why.append("no path search between the two endpoints: %s" % (L.get("frozen_scope_status")))
        # Sanitizers of a locally bounded sink: the guards that bound each operation.
        if verdict == "size_arithmetic_cannot_wrap":
            for o in s.get("bounded") or []:
                text = o.get("sanitizer") or "%s at line %s cannot wrap under this guard" % (o.get("op"), (o.get("at") or [None, None])[1])
                kind = "checked_by_compiler" if o.get("op") == "checked_by_compiler" else "bounded_by_type" if o.get("sanitizer") else "bounded_by_guard"
                gl = guards_of(o) or ([o["at"]] if _is_pos(o.get("at")) else [])
                sanit.append(dict(checker="sink_condition", kind=kind, tier="sanitized",
                                  sanitizer=dict(sanitizer=text, at=[dict(filename=g[0], line_number=g[1]) for g in gl])))
        e = dict(corpus="debian", package=key[0], alarm=key[1],
                 infer=dict(bug_type=inf.get("bug_type"), qualifier=inf.get("qualifier"), file=inf.get("file"), line=inf.get("line"),
                            procedure=inf.get("procedure"),
                            bug_trace=[dict(filename=x.get("filename"), line_number=x.get("line_number"), description=x.get("description")) for x in trace]),
                 source=L.get("source"), sink=L.get("sink"), coordinates=L.get("coordinates"),
                 leesa=dict(verdict=verdict, reasons=why,
                            path_search=dict(between_endpoints=L["path_checked"], frozen_status=L.get("frozen_scope_status"),
                                             reanchored_status=L.get("reanchored_status"), other_scope=L.get("other_scope"),
                                             other_scope_status=L.get("other_scope_status")),
                            flow_evidence=L["flow_evidence"], typed_input_flow=bool(L.get("sink_input_flow")),
                            condition=dict(must=L["condition_evidence"], potential=L.get("condition_evidence_potential", False),
                                           relevant_checkers=relevant, sink_condition=s.get("status"),
                                           wraps=s.get("wraps", [])[:4]),
                            alarms_at_sink=at_sink[:12], sanitizers_at_sink=sanit[:12],
                            other_findings_at_sink=[dict(checker=e["checker"], kind=e["kind"], tier=e["tier"]) for e in other_at_sink[:12]]))
        entries.append(e)
        evals.append(dict(package=key[0], alarm=key[1], gt=g["gt"]["label"] if isinstance(g.get("gt"), dict) else g.get("gt"),
                          qualifier=inf.get("qualifier"), verdict=verdict))
    out.mkdir(parents=True, exist_ok=False)
    (out / "report.json").write_text(json.dumps(entries) + "\n")
    with (out / "report.txt").open("w") as t:
        for e in entries:
            i, l = e["infer"], e["leesa"]
            t.write("%s:%s: %s %s  [%s #%d]\n  LEESA: %s%s\n" % (i["file"], i["line"], i["bug_type"], i["qualifier"], e["package"], e["alarm"],
                    l["verdict"], ("  (" + "; ".join(l["reasons"]) + ")") if l["reasons"] else ""))
            for s in i["bug_trace"]: t.write("    %s:%s  %s\n" % (s["filename"], s["line_number"], s["description"]))
            for a in l["alarms_at_sink"][:4]: t.write("  + %s %s (%s): %s %s\n" % (a["checker"], a["kind"], a["tier"], a["qualifier"][:140], a["facts"][:120]))
            for w in l["condition"]["wraps"][:2]: t.write("  + wrap: %s at %s, witness %s\n" % (w.get("op"), w.get("at", [None, None])[1], w.get("witness")))
            for a in l["sanitizers_at_sink"][:3]:
                sz = a.get("sanitizer") or {}
                t.write("  - sanitizer: %s: %s%s\n" % (a["kind"], sz.get("sanitizer"),
                        (" @ " + ", ".join("%s:%s" % (Path(x["filename"]).name, x["line_number"]) for x in sz.get("at", [])[:3])) if sz.get("at") else ""))
            t.write("\n")
    conf = defaultdict(Counter)
    for x in evals: conf[x["verdict"]][str(x["gt"])] += 1
    summary = dict(ids=len(entries), verdicts={k: dict(v) for k, v in conf.items()})
    (out / "evaluation.json").write_text(json.dumps(dict(summary=summary, rows=evals), indent=2) + "\n")
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("corpus", choices=["juliet", "debian"])
    p.add_argument("out", type=Path)
    p.add_argument("--checker", action="append", default=[], metavar="NAME=DIR")
    p.add_argument("--buffer", type=Path)
    p.add_argument("--ledger", type=Path)
    p.add_argument("--sink-conditions", type=Path)
    a = p.parse_args()
    pairs = [tuple(c.split("=", 1)) for c in a.checker]
    s = juliet(pairs, a.buffer, a.out) if a.corpus == "juliet" else debian(pairs, a.ledger, a.sink_conditions, a.out)
    print(json.dumps(s, indent=2))
