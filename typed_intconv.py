"""Divisions by zero, negative sizes and value-changing truncations reachable
from input contracts or constants (build/typed-intconv, typed_intconv.cpp).

The witness is a value that the source (constant, or the documented range of
an input routine) can produce and that every comparison of the value with a
constant controlling the operation admits; if the value takes part in any
other comparison, nothing is claimed. The claim is conditional on the
operation executing with that value.
"""
import json
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-intconv"
TOOLS = [TOOL]
CWES = {194, 195, 197, 369, 681}
SEPARATE_DRIVERS = True
LINK_SUPPORT = True
# Also analyse the inlined view (build/leesa-inline): values handed through references, void*, arrays and
# struct fields become SSA values there.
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
    "float_conversion_unchecked": "A floating value that a string-to-number routine produced (any double, or the square root of "
                                  "one: NaN for a negative input), never compared in floating point, is converted to an integer or a "
                                  "narrower floating type that cannot represent every such value.",
    "division_by_zero_reachable": "The divisor can be zero: the witness 0 is produced by its source and admitted by every "
                                  "value guard controlling the division.",
    "float_division_by_zero_reachable": "The floating-point divisor can be 0.0: it is the literal 0.0, the result of a "
                                        "string-to-number routine, a %f-style input, or the conversion of an integer whose "
                                        "admitted range contains 0; no floating-point comparison involves it.",
    "negative_size_argument": "A signed value that can be negative (the witness), admitted by every value guard, is "
                              "sign-extended into the size argument of the routine, where it becomes a huge size.",
    "truncation_changes_value": "The witness value, produced by an input routine or a constant and admitted by every "
                                "value guard, is not representable in the narrower type (signed or unsigned, as the "
                                "narrow value is used; either, when its use does not tell), so the truncation changes it.",
}
for _k in list(CLAIMS):
    if _k not in (): CLAIMS[_k] = CLAIMS[_k] + " " + CR
KIND_CWES = {"float_conversion_unchecked": {681}, "division_by_zero_reachable": {369}, "float_division_by_zero_reachable": {369},
             "negative_size_argument": {194, 195}, "truncation_changes_value": {197}}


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
