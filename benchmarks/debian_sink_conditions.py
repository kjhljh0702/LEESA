"""Vulnerable-condition check at the sink of every Debian alarm (typed-intconv --sink-condition).

For the call on the alarm's sink line (re-anchored coordinates where debian_realign
moved them), every addition, subtraction, multiplication and constant shift that
feeds one of its integer arguments is evaluated in each calling context the sink
unit contains (none, and chains of up to three callers). Values the analysis
cannot resolve -- a parameter beyond the context, an unknown routine's result,
memory it cannot follow -- are free: any value of their type, narrowed by every
guard that controls the use. Status per alarm:

  wrap_admitted   some operation wraps at operand extremes that both operands can
                  attain independently (conditional: the free values can be any
                  value of their type, as an input-derived value can)
  bounded         every such operation was evaluated and none can wrap
  unresolved      operations exist, but a value takes part in a comparison the
                  range analysis does not model (or extremes are not jointly attainable)
  no_arithmetic   no such operation feeds an integer argument of the call
  no_call_at_sink no call on the sink line in the sink unit's IR
  not_compiled    no verified build of the sink unit

Labels are joined only when writing the summary; the check never reads them.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from juliet_suite import ROOT, digest
import typed_common

B = ROOT / "benchmarks"
TOOL = ROOT / "build/typed-intconv"


def coordinates():
    """Sink coordinates per alarm: re-anchored where the alignment moved them."""
    out = {}
    for r in json.loads((B / "debian405_realigned/rows.json").read_bytes()):
        c = r.get("reanchored_coordinates") if r.get("alignment") == "reanchored" else None
        out[r["package"], r["alarm"]] = tuple(c["sink"]) if c else None
    return out


def status_of(calls):
    if not calls: return "no_call_at_sink", {}
    agg = Counter()
    for c in calls:
        for a in c["args"]:
            agg["admitted"] += a["admitted"]; agg["bounded"] += a["bounded"]; agg["unresolved"] += a["unresolved"]
    if agg["admitted"]: return "wrap_admitted", dict(agg)
    if agg["unresolved"]: return "unresolved", dict(agg)
    if agg["bounded"]: return "bounded", dict(agg)
    return "no_arithmetic", dict(agg)


def main(out, workers):
    out = Path(out)
    if out.exists(): raise ValueError("fresh output directory required")
    d = B / "debian405_caller_extents"
    alarms = json.loads((d / "alarms.json").read_bytes())
    builds = {b["file"]: b for b in json.loads((d / "builds.json").read_bytes())}
    moved = coordinates()
    if len(alarms) != 405: raise ValueError("denominator")
    tool_hash = digest(TOOL)
    by_unit = {}
    for r in alarms:
        sink = moved.get((r["package"], r["alarm"])) or (r["file"], r["line"])
        by_unit.setdefault(r.get("unit"), []).append((r, sink))

    def one(item):
        unit, rows = item
        b = builds.get(unit)
        if not unit or not b or b["error"] or digest(Path(b["file"])) != b["sha256"]:
            return [(r, sink, "not_compiled", {}, []) for r, sink in rows]
        res = []
        with tempfile.TemporaryDirectory(prefix="leesa-sinkcond-") as tmp:
            try: _, ssa = typed_common.compile_program([b["file"]], b["flags"], b["cwd"], tmp)
            except Exception:
                return [(r, sink, "not_compiled", {}, []) for r, sink in rows]
            for r, sink in rows:
                try:
                    raw = subprocess.run([str(TOOL), "--sink-condition", str(sink[0]), str(sink[1]), str(ssa)],
                                         capture_output=True, check=True, timeout=600).stdout
                    calls = json.loads(raw)
                except (subprocess.CalledProcessError, subprocess.TimeoutExpired, ValueError) as e:
                    res.append((r, sink, "analysis_error", {"error": repr(e)[:200]}, [])); continue
                st, agg = status_of(calls)
                res.append((r, sink, st, agg, calls))
        return res

    with ThreadPoolExecutor(workers) as pool:
        results = [x for part in pool.map(one, by_unit.items()) for x in part]
    if digest(TOOL) != tool_hash: raise ValueError("changed binary")
    rows = []
    for r, sink, st, agg, calls in results:
        wraps = [dict(o, arg=a["arg"]) for c in calls for a in c["args"] for o in a["ops"] if o.get("status") == "wrap_admitted"]
        bounded = [dict(o, arg=a["arg"]) for c in calls for a in c["args"] for o in a["ops"] if o.get("status") == "bounded"]
        # a wrap whose operand comes from an input routine inside the unit: typed input -> arithmetic -> sink flow
        input_wraps = [w for w in wraps if w.get("a_from_input_routine") or w.get("b_from_input_routine")]
        copies = [dict(c["copy"], callee=c["callee"], at=list(sink)) for c in calls if c.get("copy")]
        copy_status = ("length_may_exceed" if any(x["status"] == "length_may_exceed" for x in copies) else
                       "length_bounded" if copies and all(x["status"] == "length_bounded" for x in copies) else
                       "unresolved" if copies else None)
        rows.append(dict(package=r["package"], alarm=r["alarm"], gt=r["gt"], qualifier=r["qualifier"], sink=list(sink),
                         status=st, counts=agg, wraps=wraps[:6], bounded=bounded[:6], input_wraps=len(input_wraps),
                         copy_status=copy_status, copies=copies[:4], calls=[c["callee"] for c in calls]))
    rows.sort(key=lambda x: (x["package"], x["alarm"]))
    if len(rows) != 405: raise ValueError("lost rows")
    summary = dict(ids=405, tool=dict(name=TOOL.name, sha256=tool_hash),
                   copy_status={str(g): Counter(str(x["copy_status"]) for x in rows if x["gt"] == g) for g in (1, 0)},
                   status={str(g): Counter(x["status"] for x in rows if x["gt"] == g) for g in (1, 0)},
                   by_qualifier={q: {str(g): Counter(x["status"] for x in rows if x["gt"] == g and x["qualifier"] == q) for g in (1, 0)}
                                 for q in sorted({x["qualifier"] for x in rows})})
    out.mkdir(parents=True)
    (out / "rows.json").write_text(json.dumps(rows, indent=2) + "\n")
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--workers", type=int, default=6)
    a = p.parse_args()
    print(json.dumps(main(a.out, a.workers), indent=2))
