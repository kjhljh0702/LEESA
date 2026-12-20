"""Null dereferences, unchecked null-returning results, uninitialised reads.

build/typed-nullinit does the IR work (see typed_nullinit.cpp); this module
assigns tiers and claims. Every claim is about one instruction and holds on
every execution of it in the stated calling context, except where the claim
names a path condition (a loop iteration, the null edge of a test).
"""
import json
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-nullinit"
TOOLS = [TOOL]
CWES = {457, 476, 588, 665, 690, 758, 843}   # 758: never-written heap / alloca reads; 665: strings read from never-written buffers
SEPARATE_DRIVERS = True
LINK_SUPPORT = True        # analyse the suite's own support routines (printIntLine, ...) as code
# Also analyse the inlined view (build/leesa-inline): values handed through references, void*, arrays and
# struct fields become SSA values there; findings of both views are joined.
INLINED_VIEW = True
CLAIMS = {
    "access_beyond_object": "An access at exact constant offsets covers bytes past the end of a local or freshly allocated "
                            "object of known size (e.g. a char read as an int, an int read as a structure).",
    "null_dereference": "Every value the dereferenced pointer can have in the stated context is null (plus a constant offset).",
    "dereference_after_null_test": "The dereference lies on the edge where a comparison of the same pointer with null "
                                   "was true, so whenever it executes the pointer is null.",
    "unchecked_api_result": "Every non-null-constant value of the pointer is the result of a routine documented to return "
                            "null on failure (malloc, calloc, realloc, fopen, ...), and it is dereferenced with no "
                            "comparison with null dominating the dereference in its function, and none in the frames "
                            "that pass it.",
    "null_check_after_dereference": "The pointer compared with null here was already dereferenced, without a check, on "
                                    "every path to this comparison; the dereference is reported separately.",
    "undefined_operand": "The instruction uses the value of a local variable that no path stores to before this use "
                         "(clang/mem2reg replaced the read with undef).",
    "never_written_read": "The read covers bytes of a local or freshly allocated object that no instruction of the program "
                          "writes; for a read in a counted loop, in the iterations reaching those bytes.",
    "uninitialized_on_some_path": "A local scalar whose address is only loaded and stored is read on a path from the "
                                  "function's entry that stores nothing to it (in the IR before mem2reg, which folds "
                                  "phi(undef, x) to x), and every conditional branch on that path tests the result of a "
                                  "different rand / input call (each can go either way, independently of the others) or "
                                  "is decided by constants: on that path the read value is uninitialised.",
    "maybe_undefined_operand": "POTENTIAL: the value used is undefined on at least one incoming path (a local variable not "
                               "stored on that path); whether that path executes is not established. Not complete: "
                               "mem2reg folds most such undefined incoming values away.",
}
TIER = {k: "potential" if k.startswith("maybe_") else "must" for k in CLAIMS}
# Which CWE each kind of finding is evidence for (used only to score Juliet cases;
# findings of other kinds in a case are reported as other-CWE findings).
KIND_CWES = {"null_dereference": {476}, "dereference_after_null_test": {476}, "null_check_after_dereference": {476},
             "unchecked_api_result": {690}, "undefined_operand": {457, 758}, "never_written_read": {457, 665, 758},
             "maybe_undefined_operand": {457}, "uninitialized_on_some_path": {457}, "access_beyond_object": {588, 843}}


def analyze(bitcode, ctx):
    cmd = [str(TOOL), str(bitcode)]
    # the IR before mem2reg (uninitialized_on_some_path), in the normal view only: the inlined views are of the
    # same program, and their unpromoted form is that same module
    if ctx.get("linked") and not ctx.get("view"): cmd.append(str(ctx["linked"]))
    raw = subprocess.run(cmd, capture_output=True, check=True, timeout=300).stdout
    out = []
    for r in json.loads(raw):
        where, kind = r.pop("where"), r.pop("kind")
        # In the inlined view, inlining with constant arguments simplifies undefined behaviour (e.g. x/0) to
        # undef: an undef operand there is not evidence of an uninitialised value.
        if str(ctx.get("view") or "").startswith("inlined") and kind in ("undefined_operand", "maybe_undefined_operand"): continue
        r["context"] = [c[:2] for c in r.get("context", []) if c]
        tier = r.pop("tier", None) or TIER[kind]
        out.append(dict(file=where[0], line=where[1], kind=kind, tier=tier, detail=r))
        if kind == "unchecked_api_result":
            for c in r.get("check_after", []):
                if c: out.append(dict(file=c[0], line=c[1], kind="null_check_after_dereference", tier="must",
                                      detail=dict(dereference=where[:2])))
    return out
