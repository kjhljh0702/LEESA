"""Typestate of resource instances: double release, use after release, family
mismatch and never-released instances (memory, FILE*, descriptors, handles).

build/typed-lifetime does the IR work (typed_lifetime.cpp). All findings are
must-tier claims about one instance, conditional on the instance being
non-null / valid (a failed acquisition yields null or -1, which the release
routines accept or which is not a resource).
"""
import json
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-lifetime"
TOOLS = [TOOL]
CWES = {401, 404, 415, 416, 675, 772, 773, 775}
SEPARATE_DRIVERS = True
LINK_SUPPORT = True
# Juliet puts leak annotations on a comment or ';' line where the release is missing.
FLAW_PROXY = True
# Also analyse the inlined view (build/leesa-inline): values handed through references, void*, arrays and
# struct fields become SSA values there; findings of both views are joined.
INLINED_VIEW = True
CLAIMS = {
    "double_release": "The same instance (one execution of the producer) is released at the first release and again here; "
                      "the first release dominates this one and the producer does not run again in between.",
    "use_after_release": "The instance is dereferenced here after a release of it that dominates this point, with no "
                         "new execution of the producer in between.",
    "release_family_mismatch": "The routine releasing the instance belongs to a different resource family than the routine "
                               "that produced it (e.g. a descriptor from open() passed to fclose()).",
    "never_released": "On no path is the instance released, returned, stored outside a private local/global cell, or passed "
                      "to a function that may keep or release it; it is unreachable when the function's frame ends. Reported at the "
                      "producer, at each return the instance reaches (role frame_end) and at the jump into such a return "
                      "from the last statement of a path (role path_end: a switch arm, loop or branch exit; nothing follows).",
}
CLAIMS["realloc_failure_leak"] = (
    "realloc(p, n) where p is a block this function allocated (malloc / calloc / realloc) and every use of p keeps no copy "
    "of it (a comparison, a load or store through it, a string / memory / output routine): the result is tested against "
    "NULL and no use of p is reachable from the call, so when realloc fails (returns NULL and leaves p allocated) nothing "
    "refers to p any more. A failure path that ends the program is not judged.")
# The same kinds found on a path the decided CFG and independent random branches allow (role *_on_some_path): the
# report states this claim for them.
CLAIMS["double_release_on_some_path"] = (
    "After a release of the instance, a path reaches this release of the same instance: on that path the operand is the "
    "instance (phis resolved by the predecessor the path came from), the producer does not run again, and every branch "
    "is decided by constants or tests the result of a different rand() call (each can go either way independently).")
CLAIMS["use_after_release_on_some_path"] = (
    "After a release of the instance, a path reaches this dereference of the same instance: on that path the operand is "
    "the instance (phis resolved by the predecessor the path came from), the producer does not run again, and every "
    "branch is decided by constants or tests the result of a different rand() call (each can go either way independently).")
CLAIMS["released_on_some_paths_only"] = (
    "A path from the producer to a return of the function releases the instance nowhere, and every branch on it is "
    "decided by constants (the instance assumed non-null after its producer ran) or tests the result of a different "
    "rand() call, so each can go either way independently of the others; the instance does not escape (it is not "
    "returned, stored outside a private cell or passed to a function that may keep it). On that path it is unreachable "
    "when the frame ends. Reported at the producer, at the branch the path takes past the release, and at the return.")
KIND_CWES = {"double_release": {415, 675}, "use_after_release": {416}, "release_family_mismatch": {404, 762},
             "never_released": {401, 772, 773, 775}, "realloc_failure_leak": {401}, "released_on_some_paths_only": {401, 772, 775}}


def analyze(bitcode, ctx):
    cmd = [str(TOOL), str(bitcode)]
    if ctx.get("linked"): cmd.append(str(ctx["linked"]))      # IR before mem2reg: overwritten references
    raw = subprocess.run(cmd, capture_output=True, check=True, timeout=300).stdout
    out = []
    for r in json.loads(raw):
        where, kind = r.pop("where"), r.pop("kind")
        out.append(dict(file=where[0], line=where[1], kind=kind, tier=r.pop("tier", "must"), detail=r))
    return out
