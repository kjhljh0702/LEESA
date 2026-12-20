"""Compile explicit translation units to linked LLVM IR, with mem2reg by default."""
import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load(files, flags, *, stderr=None, timeout=None, inspect_ssa=None, promote=True):
    if not promote and inspect_ssa is not None:
        raise ValueError("SSA inspection requires promotion")
    with tempfile.TemporaryDirectory(prefix="leesa-") as tmp:
        objects = []
        for n, name in enumerate(files):
            path = Path(name).resolve(strict=True)
            if path.suffix in (".o",".obj"):
                with path.open("rb") as f:
                    if f.read(4) not in (b"BC\xc0\xde",b"\xde\xc0\x17\x0b"):
                        raise ValueError("native object has no standalone LLVM IR: "+str(path))
                objects.append(str(path))
                continue
            if path.suffix in (".bc",".ll"):
                objects.append(str(path))
                continue
            cc = "clang-10" if path.suffix == ".c" else "clang++-10"
            obj = str(Path(tmp) / ("%d.bc" % n))
            subprocess.run([cc, *flags, "-O0", "-Xclang", "-disable-O0-optnone",
                            "-gline-tables-only", "-emit-llvm", "-c", str(path), "-o", obj], check=True,stderr=stderr,timeout=timeout)
            objects.append(obj)
        linked = str(Path(tmp) / "linked.bc")
        ssa = str(Path(tmp) / "ssa.bc")
        subprocess.run(["llvm-link-10", *objects, "-o", linked], check=True,stderr=stderr,timeout=timeout)
        if promote:
            subprocess.run(["opt-10", "-mem2reg", linked, "-o", ssa], check=True,stderr=stderr,timeout=timeout)
        program=json.loads(subprocess.check_output([str(ROOT / "build/ir-dump"), ssa if promote else linked],stderr=stderr,timeout=timeout))
        if inspect_ssa is not None: inspect_ssa(program,ssa)
        return program
