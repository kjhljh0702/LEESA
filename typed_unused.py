"""Unused variables, parameters, values and globals (build/typed-unused, typed_unused.cpp).

The program is compiled again at -O0 with full debug information (-g) and
analysed before mem2reg, so that every access to a source variable is an
explicit load or store and the variables are known by their debug records.
Variables whose address is used in any other way are not judged.
"""
import json
import os
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-unused"
TOOLS = [TOOL]
CWES = {563}
SEPARATE_DRIVERS = True
LINK_SUPPORT = True
# Juliet marks a never-used variable on a comment / ';' line where the use is missing.
FLAW_PROXY = True
CLAIMS = {
    "unused_variable": "The local variable is never read: no load, copy or other use of its storage reads it "
                       "(reported at its declaration, its stores and the returns of its function).",
    "unused_parameter": "The parameter is never read inside the function (must tier for value parameters; a pointer or "
                        "reference parameter, which may be kept for a uniform interface, is potential). Not judged for "
                        "main, functions whose address is taken and virtual methods, whose signature the caller fixes.",
    "unused_value": "None of the bytes this store writes is read on any path before they are overwritten or the "
                    "function returns (reported at the store and at the stores that overwrite it first). The stored "
                    "value is defined: copies of never-written storage, and parameters whose every caller passes such a "
                    "copy, are not judged.",
    "unused_global": "The global variable is never read and its address is never taken anywhere in the program "
                     "(internal globals; any global when the module defines main).",
}
KIND_CWES = {k: {563} for k in CLAIMS}


def _debug_build(ctx):
    tmp = Path(ctx["tmp"]) / "unused-g"
    tmp.mkdir(exist_ok=True)
    flags = [f for f in ctx["flags"] if f not in ("-gline-tables-only",)]
    objects = []
    for i, unit in enumerate(ctx["units"]):
        cc = "clang-10" if Path(unit).suffix == ".c" else "clang++-10"
        obj = tmp / ("%d.bc" % i)
        subprocess.run([cc, *flags, "-O0", "-g", "-emit-llvm", "-c", str(unit), "-o", str(obj)],
                       cwd=ctx["cwd"], check=True, capture_output=True, timeout=120)
        objects.append(str(obj))
    linked = tmp / "full.bc"
    if len(objects) > 1:
        subprocess.run(["llvm-link-10", *objects, "-o", str(linked)], check=True, capture_output=True, timeout=120)
    else:
        os.replace(objects[0], linked)
    return linked


def analyze(bitcode, ctx):
    full = _debug_build(ctx)
    raw = subprocess.run([str(TOOL), str(full)], capture_output=True, check=True, timeout=300).stdout
    out = []
    for r in json.loads(raw):
        where, kind = r.pop("where"), r.pop("kind")
        out.append(dict(file=where[0], line=where[1], kind=kind, tier=r.pop("tier", "must"), detail=r))
    return out
