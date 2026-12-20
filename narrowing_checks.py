"""Compile-only checks for constant implicit narrowing or unsigned arithmetic wrap."""
import json
from pathlib import Path
import subprocess
import tempfile

TOOL = Path(__file__).resolve().parent / "build/narrowing-checks"
FLAGS = ["-O1", "-fno-inline", "-gline-tables-only", "-fno-sanitize=all",
         "-fsanitize=implicit-integer-truncation", "-fsanitize-recover=implicit-integer-truncation"]
WRAP_FLAGS = ["-O1", "-fno-inline", "-gline-tables-only", "-fno-sanitize=all",
              "-fsanitize=unsigned-integer-overflow", "-fsanitize-recover=unsigned-integer-overflow"]


def inspect(job, *, unsigned_wrap=False):
    source, flags, cwd = job
    path = (Path(cwd) / source).resolve()
    row = dict(file=str(path), sites=[])
    if path.suffix not in (".c", ".cc", ".cpp", ".cxx", ".C"):
        return dict(row, status="not_source")
    cc = "clang-10" if path.suffix == ".c" else "clang++-10"
    with tempfile.TemporaryDirectory(prefix="leesa-narrow-") as tmp:
        obj = Path(tmp) / "input.bc"
        try:
            subprocess.run([cc, *flags, *(WRAP_FLAGS if unsigned_wrap else FLAGS), "-emit-llvm", "-c", path, "-o", obj],
                           check=True, capture_output=True, cwd=cwd, timeout=90)
            checked = subprocess.run([TOOL, *(["--unsigned-wrap"] if unsigned_wrap else []),obj],
                                     check=True, capture_output=True, timeout=45)
        except subprocess.CalledProcessError as e:
            return dict(row, status="failed", error=e.stderr.decode(errors="replace")[-2000:])
        except (OSError, subprocess.TimeoutExpired) as e:
            return dict(row, status="failed", error=str(e))
        sites = json.loads(checked.stdout)
        for site in sites:
            site["file"] = str((Path(cwd) / site["file"]).resolve())
        return dict(row, status="checked", sites=sites)
