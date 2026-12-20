"""Input-controlled array indices (build/typed-index, typed_index.cpp: a clone of the
typed_intconv.cpp range engine with one added section).

A load or store addresses base + constant offsets + index * element size, where
base is an object of constant size created in the module: an array on the stack
(alloca of an array type, or of a constant byte count), a defined global, or a
malloc/calloc/new[] block whose size arguments are constants. The index's range
is computed by the typed_intconv engine: the contract range of an input routine
(atoi/strtol of input text, a scanf-family integer conversion, rand), through
casts and arithmetic, intersected with every comparison against a constant that
controls the access; any comparison with a non-constant, or anything unresolved,
gives no claim. A claim needs a witness that the source can produce (every value
of the range occurs, or the witness is an extreme that occurs), that every such
guard admits, and whose byte offset is computed without wrapping.

When no admitted value leaves the object, the record is a sanitizer naming the
comparisons ("guarded", tier sanitized).
"""
import json
from pathlib import Path
import subprocess

import os
TOOL = Path(os.environ.get("LEESA_INDEX_TOOL", Path(__file__).resolve().parent / "build/typed-index"))
TOOLS = [TOOL]
CWES = {121, 122, 124, 126, 127}
SEPARATE_DRIVERS = True
LINK_SUPPORT = True
# Also analyse the inlined views (build/leesa-inline): indices handed through references, void*, arrays and
# struct fields become SSA values there; findings of all views are joined.
INLINED_VIEW = True
_COMMON = ("The index comes from an input routine, every comparison of it with a constant controlling the access admits "
           "the witness, and no other comparison involves it. The object (a stack array, a defined global, or a heap block "
           "of constant size) is the one the pointer was derived from in this function, so with the witness ")
_TAIL = (" Conditional on the access executing with that index (for a heap block, on the allocation having succeeded).")
CR = ("Tier must also requires certain reachability (typed_range_cr.inc): the witness comes from the input routine(s) "
      "alone, and every execution that runs them reaches the operation with their value -- each branch on the way is "
      "decided by a comparison that narrowed the value, by constants, by a fresh rand() value tested only there, by an "
      "allocation's success or by the scanf-family routine's own result, or leads to the operation on every outcome; "
      "loops on the way have constant trip counts and a loop around the routine runs once; calls on the way return "
      "(defined callees are checked, routines outside the module are assumed to); the value is not merged with, "
      "selected against or overwritten by another value on the way. A value fixed to a constant must be that constant "
      "on every path. Otherwise the record is tier potential and detail.not_established says what was not shown.")
CLAIMS = {
    "input_index_write_exceeds": _COMMON + "the store writes bytes past the end of the object." + _TAIL,
    "input_index_write_precedes": _COMMON + "the store writes bytes before the start of the object." + _TAIL,
    "input_index_read_exceeds": _COMMON + "the load reads bytes past the end of the object." + _TAIL,
    "input_index_read_precedes": _COMMON + "the load reads bytes before the start of the object." + _TAIL,
}
# The weakness class of each kind (as in benchmarks/juliet_buffer_full.py: 121/122 write overflow, 124
# underwrite, 126 over-read, 127 under-read).
CLAIMS["constant_string_copy_exceeds"] = (
    "strcpy / wcscpy (units of 1 byte / the target's wchar_t) copies a constant string -- a constant global array, the "
    "same object on every path -- whose length up to its first zero unit is known, so the copy writes (length + 1) units. "
    "The destination is a stack array, a defined global or a malloc/calloc/new[] block created in this function whose "
    "size is the same constant on every path; at its offset, the copied bytes do not fit, so the call writes past the "
    "end of the object. Conditional on the call executing (for a heap block, on the allocation having succeeded).")
for _k in list(CLAIMS):
    if _k not in ("constant_string_copy_exceeds",): CLAIMS[_k] = CLAIMS[_k] + " " + CR
KIND_CWES = {"constant_string_copy_exceeds": {121, 122}, "input_index_write_exceeds": {121, 122}, "input_index_write_precedes": {124},
             "input_index_read_exceeds": {126}, "input_index_read_precedes": {127}}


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
