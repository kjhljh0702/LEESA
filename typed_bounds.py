"""Input-controlled quantities: allocation sizes, sleep durations, write counts,
loop bounds, and assertions an input can fail (build/typed-intconv, same range
engine as typed_intconv.py).

A quantity is "unbounded" when it comes from an input routine and every guard
that controls the operation still admits a value of at least 2**24 (the witness).
"""
import json
from pathlib import Path
import subprocess

import os
TOOL = Path(os.environ.get("LEESA_BOUNDS_TOOL", Path(__file__).resolve().parent / "build/typed-intconv"))
TOOLS = [TOOL]
CWES = {400, 606, 617, 680, 789}
SEPARATE_DRIVERS = True
LINK_SUPPORT = True
HUGE = "2**24"
# Also analyse the inlined view (build/leesa-inline): values handed through references, void*, arrays and
# struct fields become SSA values there; findings of both views are joined.
# The good-side warnings first seen with this view came from the inliner merging same-typed local arrays of
# different inlined callees (fixed in build/leesa-inline: -disable-inlined-alloca-merging).
INLINED_VIEW = True
CR = ("Tier must also requires certain reachability (typed_range_cr.inc): the witness comes from the input routine(s) "
      "alone, and every execution that runs them reaches the operation with their value -- each branch on the way is "
      "decided by a comparison that narrowed the value, by constants, by a fresh rand() value tested only there, by an "
      "allocation's success or by the scanf-family routine's own result, or leads to the operation on every outcome; "
      "loops on the way have constant trip counts and a loop around the routine runs once; calls on the way return "
      "(defined callees are checked, routines outside the module are assumed to); the value is not merged with, "
      "selected against or overwritten by another value on the way. A value fixed to a constant must be that constant "
      "on every path. Otherwise the record is tier potential and detail.not_established says what was not shown.")
CLAIMS = {
    "unbounded_allocation_size": "The allocation size comes from an input routine and every guard controlling the "
                                 "allocation admits the witness, at least " + HUGE + ".",
    "unbounded_sleep_duration": "The sleep duration comes from an input routine and every guard admits the witness, at "
                                "least " + HUGE + ".",
    "unbounded_write_count": "The element count of the write comes from an input routine and every guard admits the "
                             "witness, at least " + HUGE + ".",
    "unbounded_loop_bound": "The loop exits by comparing its induction variable with a value from an input routine that "
                            "every guard admits up to the witness, at least " + HUGE + ".",
    "assertion_can_fail": "The witness, produced by an input routine (or the single constant the value is fixed to) and "
                          "admitted by every guard, satisfies the assert expression's failing condition.",
    "assertion_always_fails": "The assertion failure routine is reached without any condition.",
    "allocation_size_wraps": "The allocation size is an element count from an input routine times a constant element "
                             "size (x * c or x << k in the size type; not the compiler-checked product of new[]), and an "
                             "admitted count (every guard controlling the allocation admits it) makes the product wrap: "
                             "the size requested is smaller than the count's elements. Reported at the allocation and "
                             "where the product is computed. Whether a later write goes beyond the buffer depends on "
                             "the allocation succeeding with the wrapped size, which this kind does not claim.",
}
for _k in list(CLAIMS):
    if _k not in ('assertion_always_fails',): CLAIMS[_k] = CLAIMS[_k] + " " + CR
KIND_CWES = {"unbounded_allocation_size": {789}, "unbounded_sleep_duration": {400}, "unbounded_write_count": {400},
             "unbounded_loop_bound": {400, 606}, "assertion_can_fail": {617}, "assertion_always_fails": {617},
             "allocation_size_wraps": {680}}


def analyze(bitcode, ctx):
    raw = subprocess.run([str(TOOL), str(bitcode)], capture_output=True, check=True, timeout=300).stdout
    out = []
    for r in json.loads(raw):
        where, kind = r.pop("where"), r.pop("kind")
        tier = r.pop("tier", "must")
        if (r.get("would_be") if tier == "sanitized" else kind) not in CLAIMS: continue    # this module's kinds only
        r["context"] = [c[:2] for c in r.get("context", []) if c]
        out.append(dict(file=where[0], line=where[1], kind=kind, tier=tier, detail=r))
    return out
