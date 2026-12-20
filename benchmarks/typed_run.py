"""Run one typed checker module (typed_<key>.py in the LEESA root) on Juliet or Debian.

The module provides ``CWES`` (the Juliet CWE numbers it is scored on),
``TOOLS`` (binaries whose hashes are recorded; may be empty), ``CLAIMS``
(kind -> exact wording of what a finding of that kind asserts) and
``analyze(bitcode, ctx)`` as described in typed_common.py.
"""
import argparse
import importlib
import json
from pathlib import Path

import typed_common


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("key", help="module suffix: typed_<key>")
    p.add_argument("corpus", choices=["juliet", "debian"])
    p.add_argument("out", type=Path)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--limit", type=int, default=0, help="Juliet only: stride sample of about this many cases")
    p.add_argument("--cwe", type=int, action="append", help="Juliet only: restrict to these CWEs of the module")
    p.add_argument("--link-support", action="store_true", help="Juliet only: also link testcasesupport/io.c")
    a = p.parse_args()
    module = importlib.import_module("typed_" + a.key)
    claims = dict(module.CLAIMS)
    if a.corpus == "juliet":
        cwes = set(module.CWES)
        if a.cwe:
            if not set(a.cwe) <= cwes: p.error("CWE outside the module's declared scope")
            cwes = set(a.cwe)
        summary = typed_common.run_juliet(cwes, module.analyze, a.out, a.workers, a.limit,
                                          a.link_support or getattr(module, "LINK_SUPPORT", False), module.TOOLS,
                                          getattr(module, "SEPARATE_DRIVERS", False), getattr(module, "KIND_CWES", None),
                                          getattr(module, "FLAW_PROXY", False), getattr(module, "INLINED_VIEW", False))
    else:
        summary = typed_common.run_debian(module.analyze, a.out, a.workers, module.TOOLS, getattr(module, "INLINED_VIEW", False))
    summary["claims"] = claims
    (a.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
