"""One row per Juliet manifest case and per Debian alarm ID, across all typed checkers.

Coverage and detection are kept apart. A Juliet case is

  not_analysed:<reason>   no bitcode for the case (missing release files, build error)
  no_typed_checker        analysed by the generic engine only; no checker scores its CWE
  not_scored:<reason>     a checker covers its CWE but could not score this case
  detected                bad flagged at a flaw line (must tier), good side silent
  detected_good_warned    bad flagged, but the good side also has a must-tier warning
  good_warned_only        bad missed and good warned
  missed                  scored by a checker; neither side flagged
  bad_only_detected / bad_only_missed   cases that ship without a good side

Nothing is counted as safe because it was not analysed. Checker result
directories are passed explicitly; none is discovered or merged implicitly.
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path

from juliet_suite import ROOT, digest

B = ROOT / "benchmarks"


def read(path):
    return json.loads(Path(path).read_bytes())


def side(part, key):
    return bool(part and part.get(key))


def juliet(checkers, out):
    cases = {}
    with (B / "juliet_all_platforms/cases.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            cases[r["case_id"]] = dict(case=r["case_id"], cwe=int(r["cwe"]), platform=r["target_platform"],
                                       engine_status=r["status"], checkers=[], scored_by=[], unscored=[],
                                       bad_must=False, good_must=False, bad_potential=False, good_potential=False,
                                       bad_subobject=False, good_subobject=False, bad_only=False)
    if len(cases) != 64123: raise ValueError("manifest denominator")
    inputs = {}
    for name, directory in checkers:
        rows = read(Path(directory) / "rows.json")
        inputs[name] = dict(directory=str(directory), rows_sha256=digest(Path(directory) / "rows.json"), rows=len(rows))
        seen = set()
        for r in rows:
            c = cases[r["case"]]
            if r["case"] in seen: raise ValueError("duplicate case in " + name)
            seen.add(r["case"])
            if r["cwe"] != c["cwe"]: raise ValueError("CWE mismatch")
            c["checkers"].append(name)
            if r["status"] not in ("checked", "bad_only"):
                c["unscored"].append(name + ":" + r["status"]); continue
            c["scored_by"].append(name)
            c["bad_only"] = c["bad_only"] or r["status"] == "bad_only"
            for key, field in (("warn", "must"), ("warn_potential", "potential"), ("warn_subobject", "subobject")):
                c["bad_" + field] = c["bad_" + field] or side(r.get("bad"), key)
                c["good_" + field] = c["good_" + field] or side(r.get("good"), key)
    for c in cases.values():
        if c["scored_by"]:
            if c["bad_only"]: c["outcome"] = "bad_only_detected" if c["bad_must"] else "bad_only_missed"
            else: c["outcome"] = ("detected" if c["bad_must"] and not c["good_must"] else "detected_good_warned" if c["bad_must"]
                                  else "good_warned_only" if c["good_must"] else "missed")
        elif c["unscored"]: c["outcome"] = "not_scored:" + ";".join(c["unscored"])
        elif c["engine_status"] not in ("evaluated", "bad_only"): c["outcome"] = "not_analysed:" + c["engine_status"]
        else: c["outcome"] = "no_typed_checker"
    def count(rs):
        k = Counter(r["outcome"].split(":")[0] for r in rs)
        scored = [r for r in rs if r["scored_by"]]
        return dict(cases=len(rs), scored_by_a_typed_checker=len(scored), **{o: k.get(o, 0) for o in (
            "detected", "detected_good_warned", "good_warned_only", "missed", "bad_only_detected", "bad_only_missed",
            "no_typed_checker", "not_scored", "not_analysed")},
            potential_only_bad=sum(r["bad_potential"] and not r["bad_must"] for r in scored),
            potential_good=sum(r["good_potential"] for r in scored),
            subobject_only_bad=sum(r["bad_subobject"] and not r["bad_must"] for r in scored))
    by = defaultdict(list)
    for c in cases.values(): by[c["cwe"]].append(c)
    summary = dict(manifest_cases=len(cases), checkers=inputs, all=count(list(cases.values())),
                   by_cwe={str(k): dict(count(v), checkers=sorted({n for r in v for n in r["checkers"]})) for k, v in sorted(by.items())},
                   cwes_without_typed_checker=sorted(k for k, v in by.items() if not any(r["checkers"] for r in v)),
                   not_analysed_reasons=Counter(r["outcome"] for r in cases.values() if r["outcome"].startswith(("not_analysed", "not_scored"))))
    out.mkdir(parents=True, exist_ok=False)
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    fields = ["case", "cwe", "platform", "engine_status", "outcome", "checkers", "bad_must", "good_must", "bad_potential",
              "good_potential", "bad_subobject", "good_subobject"]
    with (out / "cases.tsv").open("x", newline="") as f:
        w = csv.writer(f, delimiter="\t")
        w.writerow(fields)
        for c in sorted(cases.values(), key=lambda r: r["case"]):
            w.writerow([",".join(c[k]) if k == "checkers" else int(c[k]) if isinstance(c[k], bool) else c[k] for k in fields])
    return summary


# Typed finding kinds that speak to the condition of a Debian alarm qualifier. A finding of another kind
# at the sink line (an unchecked printf result at an IntOverflow sink, ...) is recorded, but is not
# condition evidence for that alarm.
RELEVANT = {
    "IntOverflow.": lambda k: k.startswith(("signed_overflow", "unsigned_wrap", "narrow_signed_overflow")) or k in ("truncation_changes_value", "allocation_size_wraps"),
    "IntUnderflow.": lambda k: k.startswith(("signed_overflow", "unsigned_wrap", "narrow_signed_overflow")),
    "FormatString.": lambda k: k.startswith("tainted_format"),
    "CmdInjection.": lambda k: k.startswith(("tainted_command", "relative_command")),
    "Free.": lambda k: k in ("double_release", "use_after_release", "release_family_mismatch", "release_of_non_heap",
                             "mismatched_release", "release_not_at_start", "release_after_pointer_advance", "handler_object_freed"),
    "BufferOverflow.": lambda k: k.startswith("input_index_"),
}


def debian(typed, out, lifetime=None, residual=None, extents=None, realigned=None, extended=None, sink_conditions=None):
    base = read(B / "debian405_direct_operand_coverage/rows.json")
    payload = {(r["package"], r["alarm"]): r for r in read(B / "debian405_literal_write_payload/rows.json")} \
        if (B / "debian405_literal_write_payload/rows.json").is_file() else {}
    rows = {}
    for r in base:
        key = (r["package"], r["alarm"])
        rows[key] = dict(package=r["package"], alarm=r["alarm"], gt=r["gt"], qualifier=r["qualifier"], source=r["source"], sink=r["sink"],
                         frozen_scope_search_ran=r["native_searched"], frozen_scope_status=r["native_status"],
                         exact_flow=bool(r["native_exact"]), other_scope=None, other_scope_status=None,
                         typed_at_sink=[], typed_potential_at_sink=[], typed_checked_by=[], typed_kinds_at_sink=[],
                         typed_relevant_at_sink=[], typed_relevant_potential_at_sink=[])
    if len(rows) != 405: raise ValueError("denominator")
    inputs = {}
    def note(name, path): inputs[name] = dict(path=str(path), sha256=digest(Path(path)))
    if payload:
        note("write_payload", B / "debian405_literal_write_payload/rows.json")
        for key, r in payload.items():
            rows[key]["payload_flow"] = '"payload_cell_matches_source"' in json.dumps(r.get("observations", ""))
    if realigned:
        note("realigned", Path(realigned) / "rows.json")
        for r in read(Path(realigned) / "rows.json"):
            row = rows[r["package"], r["alarm"]]
            row["coordinates"] = r["alignment"]
            if r["alignment"] == "reanchored" and "reanchored" in r:
                row["reanchored_status"] = r["reanchored"]["status"]
    if lifetime:
        note("lifetime", Path(lifetime) / "rows.json")
        for r in read(Path(lifetime) / "rows.json"):
            if r["status"] == "lifetime_witness":
                row = rows[r["package"], r["alarm"]]
                row.update(other_scope="release_then_use_witness_in_containing_function", other_scope_status="lifetime_witness")
    if residual:
        note("residual", Path(residual) / "rows.json")
        for r in read(Path(residual) / "rows.json"):
            rows[r["package"], r["alarm"]].update(other_scope=r.get("scope"), other_scope_status=r["status"])
    if extended:
        note("extended_rules", Path(extended) / "rows.json")
        for r in read(Path(extended) / "rows.json"):
            row = rows[r["package"], r["alarm"]]
            if "extended" in r and row["other_scope_status"] is None and r["extended"]["status"] in ("exact_flow", "bounded_no_match", "no_modeled_flow"):
                row.update(other_scope="extended_endpoint_rules", other_scope_status=r["extended"]["status"])
    if sink_conditions:
        note("sink_conditions", Path(sink_conditions) / "rows.json")
        for r in read(Path(sink_conditions) / "rows.json"):
            rows[r["package"], r["alarm"]]["sink_condition"] = r["status"]
            rows[r["package"], r["alarm"]]["sink_input_flow"] = r.get("input_wraps", 0) > 0
            rows[r["package"], r["alarm"]]["sink_copy"] = r.get("copy_status")
    for name, directory in ([("buffer_extents", extents)] if extents else []) + list(typed):
        path = Path(directory) / "rows.json"
        note(name, path)
        for r in read(path):
            row = rows[r["package"], r["alarm"]]
            if r["status"] != "checked": continue
            row["typed_checked_by"].append(name)
            at = r.get("at_sink")
            if at is None:      # buffer extent format: kinds at the sink, a list or a dict of lists per tier
                after = r.get("after")
                if isinstance(after, dict):
                    must, pot = bool(after.get("must")), bool(after.get("potential") or after.get("subobject"))
                else:
                    must, pot = bool(after or r.get("must")), bool(r.get("potential"))
                if must: row["typed_at_sink"].append(name)
                if pot: row["typed_potential_at_sink"].append(name)
                if row["qualifier"] == "BufferOverflow.":
                    if must: row["typed_relevant_at_sink"].append(name)
                    if pot: row["typed_relevant_potential_at_sink"].append(name)
                continue
            if any(t == "must" for _, t in at): row["typed_at_sink"].append(name)
            if any(t == "potential" for _, t in at): row["typed_potential_at_sink"].append(name)
            row["typed_kinds_at_sink"] += [name + ":" + k + "/" + t for k, t in at]
            rel = RELEVANT.get(row["qualifier"], lambda k: False)
            if any(t == "must" and rel(k) for k, t in at): row["typed_relevant_at_sink"].append(name)
            if any(t == "potential" and rel(k) for k, t in at): row["typed_relevant_potential_at_sink"].append(name)
    for r in rows.values():
        searched = ("exact_flow", "bounded_no_match", "no_modeled_flow")
        r["frozen_path_search"] = r["frozen_scope_status"] in searched
        r["reanchored_path_search"] = r.get("reanchored_status") in searched
        r["other_scope_path_search"] = bool(r["other_scope_status"] and r["other_scope_status"] not in (
            "scope_failed", "alternative_configuration_does_not_compile", "guard_not_a_plain_ifdef", "no_patch_state_matches_both_endpoint_rules"))
        # A path search that ran between the alarm's two endpoints (in whichever labelled scope).
        r["path_checked"] = bool(r["frozen_path_search"] or r["reanchored_path_search"] or r["other_scope_path_search"])
        r["flow_evidence_frozen"] = bool(r["exact_flow"] or r.get("payload_flow"))
        r["flow_evidence"] = bool(r["flow_evidence_frozen"] or r.get("reanchored_status") == "exact_flow" or r["other_scope_status"] in (
            "exact_flow", "equivalent_source_flow", "lifetime_witness"))
        r["condition_evidence"] = bool(r["typed_relevant_at_sink"] or r["other_scope_status"] == "lifetime_witness")
        # Potential tier: the sink's size arithmetic wraps when the values it cannot resolve are arbitrary.
        arith = r["qualifier"] in ("IntOverflow.", "IntUnderflow.")
        copyq = r["qualifier"] == "BufferOverflow."
        r["condition_evidence_potential"] = bool(not r["condition_evidence"] and (r["typed_relevant_potential_at_sink"] or
                                                 (arith and r.get("sink_condition") == "wrap_admitted") or
                                                 (copyq and r.get("sink_copy") == "length_may_exceed")))
        r["condition_bounded_locally"] = bool((arith and r.get("sink_condition") == "bounded") or
                                              (copyq and r.get("sink_copy") == "length_bounded"))
    def count(rs):
        return dict(ids=len(rs), module_searched_frozen=sum(r["frozen_scope_search_ran"] for r in rs),
                    path_search_between_endpoints=sum(r["path_checked"] for r in rs),
                    of_which_frozen_coordinates=sum(r["frozen_path_search"] for r in rs),
                    of_which_only_after_reanchoring=sum(r["reanchored_path_search"] and not r["frozen_path_search"] for r in rs),
                    of_which_only_in_other_scope=sum(r["other_scope_path_search"] and not r["frozen_path_search"] and not r["reanchored_path_search"] for r in rs),
                    no_path_search_between_endpoints=sum(not r["path_checked"] for r in rs),
                    flow_evidence=sum(r["flow_evidence"] for r in rs), flow_evidence_frozen=sum(r["flow_evidence_frozen"] for r in rs),
                    exact_flow_frozen_scope=sum(r["exact_flow"] for r in rs),
                    exact_flow_after_reanchoring=sum(r.get("reanchored_status") == "exact_flow" for r in rs),
                    flow_in_other_scope=sum(r["other_scope_status"] in ("exact_flow", "equivalent_source_flow", "lifetime_witness") for r in rs),
                    typed_must_at_sink_any_kind=sum(bool(r["typed_at_sink"]) for r in rs),
                    typed_must_at_sink=sum(bool(r["typed_relevant_at_sink"]) for r in rs),
                    typed_potential_at_sink=sum(bool(r["typed_relevant_potential_at_sink"]) and not r["typed_relevant_at_sink"] for r in rs),
                    condition_evidence=sum(r["condition_evidence"] for r in rs),
                    condition_evidence_potential_only=sum(r["condition_evidence_potential"] for r in rs),
                    flow_and_potential_condition=sum(r["flow_evidence"] and r["condition_evidence_potential"] for r in rs),
                    typed_input_flow_at_sink=sum(bool(r.get("sink_input_flow")) for r in rs),
                    any_flow_evidence=sum(bool(r["flow_evidence"] or r.get("sink_input_flow")) for r in rs),
                    sink_condition=dict(Counter(r.get("sink_condition", "not_run") for r in rs)),
                    flow_and_condition=sum(r["flow_evidence"] and r["condition_evidence"] for r in rs),
                    neither=sum(not r["flow_evidence"] and not r["condition_evidence"] for r in rs))
    data = list(rows.values())
    summary = dict(ids=405, inputs=inputs, all=count(data), by_label={str(g): count([r for r in data if r["gt"] == g]) for g in (1, 0)},
                   by_qualifier={q: {str(g): count([r for r in data if r["gt"] == g and r["qualifier"] == q]) for g in (1, 0)}
                                 for q in sorted({r["qualifier"] for r in data})},
                   no_path_search_reasons=Counter((r["frozen_scope_status"], r.get("coordinates"), r.get("reanchored_status"), r["other_scope_status"])
                                                  for r in data if not r["path_checked"]).most_common())
    out.mkdir(parents=True, exist_ok=False)
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    (out / "rows.json").write_text(json.dumps(data, indent=2) + "\n")
    return summary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("corpus", choices=["juliet", "debian"])
    p.add_argument("out", type=Path)
    p.add_argument("--checker", action="append", default=[], metavar="NAME=DIR", help="typed checker result directory with rows.json")
    p.add_argument("--extents", type=Path, help="Debian only: buffer extent transfer check directory")
    p.add_argument("--lifetime", type=Path, help="Debian only: debian_lifetime_endpoints output")
    p.add_argument("--residual", type=Path, help="Debian only: debian_residual_paths output")
    p.add_argument("--realigned", type=Path, help="Debian only: debian_realign output with the paired search")
    p.add_argument("--extended", type=Path, help="Debian only: debian_extended_rules output")
    p.add_argument("--sink-conditions", type=Path, help="Debian only: debian_sink_conditions output")
    a = p.parse_args()
    pairs = [tuple(c.split("=", 1)) for c in a.checker]
    s = juliet(pairs, a.out) if a.corpus == "juliet" else debian(pairs, a.out, a.lifetime, a.residual, a.extents, a.realigned, a.extended, a.sink_conditions)
    print(json.dumps({k: v for k, v in s.items() if k not in ("by_cwe", "inputs", "checkers")}, indent=2))
