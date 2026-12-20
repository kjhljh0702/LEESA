"""Independent compile-only allocation-size review; no GT or endpoint rules."""
import json
from pathlib import Path
import subprocess
import tempfile

TOOL = Path(__file__).resolve().parent / "build/allocation-width"


def run(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, check=True, capture_output=True, timeout=120).stdout


def inspect(source, flags, cwd, *, index=False):
    path = (Path(cwd) / source).resolve()
    with tempfile.TemporaryDirectory(prefix="leesa-width-") as tmp:
        obj = Path(tmp) / "unit.bc"
        if path.suffix == ".bc":
            obj = path
        elif path.suffix in (".c", ".cc", ".cpp", ".cxx", ".C"):
            cc = "clang-10" if path.suffix == ".c" else "clang++-10"
            run([cc, *flags, "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only",
                 "-emit-llvm", "-c", path, "-o", obj], cwd)
        else:
            raise ValueError("expected C, C++ or LLVM bitcode: " + str(path))
        ssa = Path(tmp) / "ssa.bc"
        run(["opt-10", "-mem2reg", obj, "-o", ssa], cwd)
        sites = json.loads(run([TOOL, ssa], cwd))
        for s in sites:
            for key in ("sink", "arithmetic"):
                s[key][0] = str((Path(cwd) / s[key][0]).resolve())
        result = dict(file=str(path), sites=sites)
        if index:
            functions = json.loads(run([TOOL.with_name("target-index"), "--instructions-only", ssa], cwd))
            lines = {}
            for f in functions.values():
                for file, ns in f["files"].items():
                    lines.setdefault(str((Path(cwd)/file).resolve()), set()).update(ns)
            result["lines"] = lines
        return result
