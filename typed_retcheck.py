"""Return values of library routines that report failure only through their result
(build/typed-retcheck, typed_retcheck.cpp).

Each routine has a documented failure set and success set of result values
(C11 / POSIX): EOF for fputs/fputc/puts/putchar, a negative value for the printf
family, NULL for fgets, a count below nmemb for fread/fwrite (constant nmemb),
EOF or a short count for the scanf family (derived from the literal format:
a matching failure is possible only at a literal character or a numeric /
scanset conversion). Calls in blocks that the decided CFG cannot reach are
ignored. A relational threshold inside the success counts (at least k of n
scanf items with 1 <= k <= n-1, or a printf length / truncation bound) is
reported in the potential tier: it lets failure values through, but it is a
deliberate requirement whose adequacy the code does not tell. Routines whose failure and success sets are complementary single values
(remove, rename: 0 / non-zero) are not judged: whether such a check is wrong
depends on which branch handles the failure.
"""
import json
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-retcheck"
TOOLS = [TOOL]
CWES = {252, 253, 273, 391}
SEPARATE_DRIVERS = True
FLAW_PROXY = True
LINK_SUPPORT = True
CLAIMS = {
    "unchecked_return_value": "The result of a routine that reports failure through its return value is never tested: "
                              "it has no use, or is only passed to library routines that do not report its validity "
                              "(reported at the call and at those uses); for stdio routines, the enclosing function "
                              "does not test the stream's error indicator either (no ferror/feof call).",
    "incorrect_return_check": "The result's only use is this comparison with a constant, and neither outcome of the comparison "
                              "isolates the routine's documented failure values: one outcome admits both a failure and a "
                              "success value (or every value), so the check cannot tell failure from success.",
}
# An unchecked impersonation (ImpersonateNamedPipeClient, RpcImpersonateClient, ...) is also CWE 273: the
# code goes on as if the privilege change happened.
CLAIMS["errno_unchecked"] = (
    "The routine reports an error condition through errno (the strto* conversions: a range error, ERANGE; the math "
    "routines: a domain or range error, EDOM / ERANGE, glibc's math_errhandling; wcstombs / mbstowcs: EILSEQ), its "
    "result is used, and on no path from the call to that use is errno read (no load through __errno_location / _errno, "
    "no perror, no defined function that reads it within three calls), nor is the result itself compared (a comparison, "
    "isnan / isinf / fpclassify: not judged), and the result is not handed back to the caller (returned or stored outside "
    "the frame). Arguments that are constants for which the routine cannot fail are not judged. A math routine with a "
    "non-constant argument is potential: whether an argument outside its domain reaches the call is not established. "
    "Reported at the call and at each use of the result.")
KIND_CWES = {"unchecked_return_value": {252, 273}, "incorrect_return_check": {253}, "errno_unchecked": {391}}


def analyze(bitcode, ctx):
    raw = subprocess.run([str(TOOL), str(bitcode)], capture_output=True, check=True, timeout=300).stdout
    out = []
    for r in json.loads(raw):
        where, kind = r.pop("where"), r.pop("kind")
        if not where: continue
        out.append(dict(file=where[0], line=where[1], kind=kind, tier=r.pop("tier", "must"), detail=r))
    return out
