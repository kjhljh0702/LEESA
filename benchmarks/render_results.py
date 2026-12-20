"""Render the result sections of benchmarks/leesa_alarm_report.md from a final_report.sh output directory.

  python benchmarks/render_results.py build/final-report > /tmp/sections.md
"""
from collections import defaultdict
import json
from pathlib import Path
import sys


def read(p):
    return json.loads(Path(p).read_bytes())


def main(out):
    out = Path(out)
    J = read(out / "juliet-ledger/summary.json")
    a = J["all"]
    det = a["detected"] + a["bad_only_detected"]
    lines = []
    w = lines.append
    w("## Juliet: 64,123 manifest cases\n")
    w("| Outcome | Cases |\n|---|---:|")
    w("| Scored by a typed checker | %s |" % format(a["scored_by_a_typed_checker"], ","))
    w("| ... bad detected at a flaw line, good side silent | **%s** |" % format(a["detected"], ","))
    w("| ... bad-only cases detected | %s |" % format(a["bad_only_detected"], ","))
    w("| ... good side warned (must tier) | **%d** |" % (a["detected_good_warned"] + a["good_warned_only"]))
    w("| ... analysed, no must alarm at a flaw line | %s |" % format(a["missed"] + a["bad_only_missed"], ","))
    w("| Analysed, no typed checker for the CWE | %s |" % format(a["no_typed_checker"], ","))
    w("| Not scored (missing / ambiguous files, Windows build errors) | %d |" % (a["not_scored"] + a["not_analysed"]))
    gw = a["detected_good_warned"] + a["good_warned_only"]
    w("\nDetected in total: **%s of 64,123 (%.1f%%)**, %s.\n" % (format(det, ","), 100.0 * det / 64123,
      "with no must-tier warning on any good side" if gw == 0 else "with a must-tier warning on %d good side(s)" % gw))
    R = read(out / "juliet-report/summary.json")
    w("The report holds %s alarms (%s must, %s potential) and %s sanitizer records; %s good sides name at least one "
      "sanitizer.\n" % (format(R["alarms"], ","), format(R["alarms_by_tier"].get("must", 0), ","),
                         format(R["alarms_by_tier"].get("potential", 0), ","), format(R["sanitizer_records"], ","),
                         format(R["good_sides_with_a_named_sanitizer"], ",")))
    w("| Sanitizer kind (good sides) | Records |\n|---|---:|")
    for k, v in sorted(R["sanitizer_kinds"].items(), key=lambda x: -x[1]): w("| `%s` | %s |" % (k, format(v, ",")))
    # per checker group
    groups = defaultdict(lambda: [0, 0, 0, []])
    for c, v in J["by_cwe"].items():
        key = ", ".join(v["checkers"]) or "(none)"
        g = groups[key]
        g[0] += v["cases"]; g[1] += v["detected"] + v["bad_only_detected"]; g[2] += v["detected_good_warned"] + v["good_warned_only"]; g[3].append(int(c))
    w("\n| Checker(s) | CWEs | Detected / cases | Good warned |\n|---|---|---:|---:|")
    for k, g in sorted(groups.items(), key=lambda x: -x[1][0]):
        cw = sorted(g[3])
        w("| %s | %s | %s / %s | %d |" % (k, " ".join(map(str, cw)) if len(cw) <= 14 else " ".join(map(str, cw[:14])) + " ...",
                                       format(g[1], ","), format(g[0], ","), g[2]))
    # Debian
    D = read(out / "debian-ledger/summary.json")
    E = read(out / "debian-report/summary.json")
    w("\n## Debian: 405 GT alarms (354 true, 51 false)\n")
    w("| Per alarm | GT true | GT false |\n|---|---:|---:|")
    for key, label in (("path_search_between_endpoints", "Path search ran between the two endpoints"),
                       ("flow_evidence", "Flow evidence (exact flow / string payload, all labelled scopes)"),
                       ("typed_input_flow_at_sink", "Typed flow: an input routine of the sink unit reaches the wrapping size arithmetic"),
                       ("condition_evidence", "Condition evidence, must (a kind that matches the alarm)"),
                       ("condition_evidence_potential_only", "Condition evidence, potential only"),
                       ("neither", "Neither flow nor condition evidence")):
        w("| %s | %s | %s |" % (label, D["by_label"]["1"].get(key, 0), D["by_label"]["0"].get(key, 0)))
    w("\n| LEESA verdict | GT true | GT false | Meaning |\n|---|---:|---:|---|")
    meaning = {"confirmed": "flow evidence and a must condition of the alarm's kind",
               "condition_only": "a must condition, no flow evidence",
               "likely": "flow (path search or typed) and a potential condition",
               "size_arithmetic_cannot_wrap": "every operation feeding the sink is bounded (guard, type, compiler check): sanitizer named",
               "copy_length_cannot_exceed": "the copy's length operand is at most what the destination has left: the call itself, or its guards, named",
               "flow_only": "flow evidence, condition not established",
               "condition_potential_only": "potential condition, no flow evidence",
               "searched_no_evidence": "path search ran, no flow or condition found",
               "not_searched": "no path search between the endpoints (reason recorded)"}
    for v in ("confirmed", "condition_only", "likely", "size_arithmetic_cannot_wrap", "copy_length_cannot_exceed", "flow_only", "condition_potential_only",
              "searched_no_evidence", "not_searched"):
        c = E["verdicts"].get(v, {})
        w("| `%s` | %d | %d | %s |" % (v, c.get("1", 0), c.get("0", 0), meaning[v]))
    print("\n".join(lines))


if __name__ == "__main__":
    main(sys.argv[1])
