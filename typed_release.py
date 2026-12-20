"""Release of memory whose origin does not match the release routine.

build/typed-release resolves the pointer passed to free / realloc / delete /
delete[] in each calling context (see typed_release.cpp). This module turns
the resolved origin into findings. All are must-tier: the origin holds for
every non-null value the argument can have when the call executes in the
reported context; an origin that depends on unresolved code abstains.
"""
import json
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-release"
TOOLS = [TOOL]
CWES = {590, 761, 762}
SEPARATE_DRIVERS = True     # cases that ship bad and good as separate programs
LINK_SUPPORT = True        # the suite's support routines (globalReturnsTrueOrFalse, ...) are analysed as code
# Also analyse the inlined view (build/leesa-inline): values handed through references, void*, arrays and
# struct fields become SSA values there; findings of both views are joined.
INLINED_VIEW = True
CLAIMS = {
    "release_of_non_heap": "When the release call executes in the stated calling context, every non-null value of its "
                           "argument points into a stack or static object, which the routine did not allocate.",
    "mismatched_release": "When the release call executes in the stated calling context, every non-null value of its "
                          "argument comes from an allocation routine of a different family (C allocation vs operator "
                          "new vs operator new[]) than the release routine.",
    "release_not_at_start": "When the release call executes in the stated context, its argument is the allocation result "
                            "plus a known non-zero constant offset.",
    "release_after_pointer_advance": "The argument is the allocation result advanced by a positive constant on each "
                                     "iteration of the stated loop; whenever that loop body has run at least once before "
                                     "the call, the pointer is not the start of the allocation.",
    "release_origin_varies_by_path": "Every value the argument can have was resolved, they come from different "
                                     "origins, and at least one of those origins does not match the release routine. "
                                     "Potential tier when which path executes is not established; must when the branch "
                                     "choosing among the origins tests an input value (a rand()-derived result), so both "
                                     "paths, and with them the mismatching release, are feasible.",
}
FAMILY = {"free": "c_allocation", "realloc": "c_allocation", "delete": "operator_new", "delete_array": "operator_new_array"}


def bad_pair(origin, release):
    return origin in ("stack", "static") or origin != FAMILY[release]


def judge(r):
    origin, release = r["origin"], r["release"]
    if r.get("mixed_origins"):
        return "release_origin_varies_by_path" if any(bad_pair(o, release) for o in r["mixed_origins"]) else None
    if origin in ("stack", "static"): return "release_of_non_heap"
    if origin != FAMILY[release]: return "mismatched_release"
    if r["offset_exact"] and r["offset"] != 0: return "release_not_at_start"
    if r["advanced"]: return "release_after_pointer_advance"
    return None


def analyze(bitcode, ctx):
    raw = subprocess.run([str(TOOL), str(bitcode)], capture_output=True, check=True, timeout=120).stdout
    out = []
    for r in json.loads(raw):
        kind = judge(r)
        if not r["where"]: continue
        if not kind:
            if r.get("origin") in FAMILY.values() and not r.get("mixed_origins"):
                out.append(dict(file=r["where"][0], line=r["where"][1], kind="release_matches_origin", tier="sanitized",
                                detail=dict(release=r["release"], origin=r["origin"],
                                            sanitizer="the released pointer is the start of a %s allocation released by its own routine" % r["origin"],
                                            context=[c[:2] for c in r["context"] if c])))
            continue
        detail = dict(release=r["release"], origin=r["origin"], offset=r["offset"] if r["offset_exact"] else None,
                      advance_line=r["loop_line"] or None, via=r["via"] or None, context=[c[:2] for c in r["context"] if c])
        # Origins that differ by path are a definite flaw when the branch choosing them tests an input value
        # (both outcomes feasible): on one feasible path the release mismatches its origin.
        tier = "potential" if kind == "release_origin_varies_by_path" and not r.get("input_split") else "must"
        if r.get("mixed_origins"): detail["origins"] = r["mixed_origins"]
        out.append(dict(file=r["where"][0], line=r["where"][1], kind=kind, tier=tier, detail=detail))
        if kind == "release_after_pointer_advance" and r["loop_line"]:
            # The same claim, reported where the pointer is advanced (same file as the PHI's loop).
            out.append(dict(file=r.get("advance_file") or r["where"][0], line=r["loop_line"],
                            kind=kind, tier="must", detail=dict(detail, released_at=r["where"][1])))
    return out
