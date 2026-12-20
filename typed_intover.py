"""Typed checker "intover": integer overflow / wraparound (CWE-190, CWE-191; CWE-680 is analysed but not scored).

The analysis lives in typed_intover.cpp (binary build/typed-intover, LLVM 10,
bitcode only).  This module is the harness adapter described in
benchmarks/typed_common.py: ``analyze(bitcode, ctx)`` runs the binary on the
mem2reg bitcode and returns its findings.  It never looks at ``ctx['side']``.

Repair round 1 (after independent verification): a call that is not known to return no longer merges the values
its branch rejected; an input used as an index/pointer offset, the end pointer of strtol and stores into an input
buffer are dependencies; a wrapped unsigned or narrow result is promoted to must only when it is used unchecked
and unreduced (see CLAIMS).

Repair round 2: every value (of any type, tracked or not) that differs between the outcomes of a decision about an
input carries that decision; external globals are constants only in a closed program (LEESA_OPEN_PROGRAM, indirect
calls); internal functions are analysed only in their callers' contexts; *_const findings are must only on paths
without open undecided branches; library functions are recognised by name AND prototype; unsigned arithmetic that
combines several inputs is must only at size/offset sinks; data the program wrote itself is not input.

Sanitizer records (tier "sanitized"; never a warning, never a claim, passed through by analyze()):
  guarded       an add/sub/mul on free input that cannot overflow with the values the guards of the analysed path
                leave (exact range checks of the input, the allocation-success bound, clamps merged at a join), but
                would with the input's unguarded values.  detail.sanitizer_at lists the guards (file, line, col),
                detail.witness_without_guard an operand pair that would overflow without them.
  wrap_checked  a pending unsigned wrap / narrow conversion of input that is not promoted because a check excluded the
                wrapping values before the use (detail.use), or because the wrapped result is compared with a value
                of its own input ('if (a + b < a)', a post-check).
  detail.would_be is the suppressed kind.  Every finding (all tiers) carries detail.input = [[API, [file, line, col]]]
  for its input operands, and promoted unsigned/narrow findings detail.use = the position of the use.

Run (Juliet; --link-support lets the analysis read the support code it would
otherwise have to treat as unknown externals):
  env PYTHONPATH=.:benchmarks python benchmarks/typed_run.py intover juliet <out> --workers 4 --link-support
  env PYTHONPATH=.:benchmarks python benchmarks/typed_run.py intover debian <out> --workers 4
"""
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
BINARY = ROOT / "build/typed-intover"

# CWE-680 is NOT in the scored set: in all 576 manifest entries the flaw line is
# the out-of-bounds write ``intPointer[i] = 0`` (4 lines below the size
# computation ``data * sizeof(int)``), which belongs to the buffer checkers.
# On LP64 the size computation ``(size_t)data * sizeof(int)`` cannot exceed
# SIZE_MAX for any non-negative int, and a negative ``data`` is a sign
# conversion, which this checker deliberately does not report as a wrap.
CWES = {190, 191}
TOOLS = [BINARY]

_SOURCES = (
    "Operand values are either compile-time constants (kind *_const) or 'free input' (kind *_input): the result of "
    "rand()/random() (any value in "
    "[0, RAND_MAX], RAND_MAX = 2^31-1 on glibc targets), an integer written by fscanf/scanf through an unbounded "
    "%d/%i/%u/%x/%o/%c conversion (any value of the conversion's type), getc/fgetc/getchar (any value in [-1,255]), "
    "atoi/atol/strtol-family applied to the start of a buffer filled by fgets/recv/read/fread that is long enough to hold "
    "every value of the result type, an integer loaded at a constant offset from a buffer filled by recv/read/fread "
    "(any bit pattern; from a line read by fgets only single bytes), and values computed from those by sext/zext/trunc, "
    "+/- constant, shifts and bitwise operations of independent inputs, x % c, x / c, and merges of alternative outcomes "
    "of the input APIs. Library functions are recognised by exact name AND prototype (return type, parameter types, "
    "variadic flag); a declaration that carries a modelled name with another prototype is an unknown function. "
    "Assumption A1 (input contract): the environment can make a modelled input API return each value its contract allows, "
    "independently for each call. The analysis stops treating reads as independent input (no *_input claim on values "
    "read afterwards, and none any more on values read from a stream before, once such a read happens) when a read may "
    "deliver bytes already read or bytes the program wrote itself: after ungetc (always) or rewind, after "
    "recv with MSG_PEEK or non-constant flags, after a stream or descriptor is opened (fopen/open/freopen/fdopen/dup/"
    "popen; not fopen with a constant mode that only writes) when something was read, or written with a modelled output "
    "function to anything but stdout/stderr, before; after tmpfile/fmemopen/open_memstream/pipe/socketpair/mkstemp "
    "(always); and after fseek/fseeko/lseek unless the seek only skips forward "
    "(SEEK_CUR with a constant offset >= 0), is relative to the end (SEEK_END), goes to an offset that is itself an "
    "unchecked input value, or precedes every read and every such write of the context. "
    "Functions that are not analysed are assumed not to reposition, pre-validate or feed the input streams. Not "
    "modelled (outside A1): a program that closes a stream or changes the file system on one outcome of a check of "
    "the input and learns that outcome later from a failing read or open; output written by modelled output functions "
    "is not program state. "
    "Assumption A2 (reachability): the reported instruction is reachable in the reported calling context (detail.context). "
    "Every function is analysed as an entry with unknown parameters and memory, except a function with internal "
    "linkage whose address is not taken and that has callers: it exists only in its callers' contexts and is analysed "
    "inline there (if no analysed context reaches it, it is analysed alone and all its findings are tier potential). "
    "A branch whose condition does not depend on the input is decided only when it compares compile-time constants "
    "(including never-written non-volatile internal globals and, in a closed program, never-written external globals; "
    "a program is closed when the harness does not set LEESA_OPEN_PROGRAM, the module defines main, every declared "
    "function it uses is a modelled library function and it contains no call through a pointer the compiler left "
    "indirect); otherwise both edges are followed and facts must hold on all of "
    "them. A call to a function whose body is not analysed (unknown external, unresolved function pointer, recursion or "
    "depth cut) is assumed to be able to return to the code that follows it, but is never assumed to return when values "
    "are merged: if such a call was executed on one outcome of a decision about an input (e.g. the error handler in "
    "'if (n > LIMIT) fatal(...)'), the values of that outcome are not attainable after the 'if' as far as any claim is "
    "concerned (code that follows the call on the same path, before any merge, is still analysed under the "
    "can-return assumption). Defined "
    "functions, including variadic ones, are executed in the caller's context (arguments passed through '...' count as "
    "inspected by the callee); exit/abort/err/errx/error(status != 0)/__assert_fail/longjmp/throw end the path. "
    "Exception handlers (landing pads) are not analysed: no claim is made for code reachable only through them, and "
    "'every path' below means every analysed path. "
    "What is established for a *_const finding: on the analysed path of the context that the finding belongs to (for an "
    "instruction in a loop: one particular iteration among the first 4) the operands are the reported constants, so "
    "every execution of that path overflows. Tier must additionally requires that the path contains no undecided "
    "branch that is still open at the instruction: every branch the instruction is control dependent on was decided "
    "by compile-time constants or by a comparison of free input with a constant (the instruction is then reached "
    "whenever the context is entered, the calls before it return and the input takes the stated side of those "
    "comparisons). A *_const finding under an undecided branch (a flag, a loop whose trip count is unknown, an early "
    "return on an unknown condition; detail.demoted) or under a branch on an undetermined function of constants (e.g. "
    "sqrt(INT_MAX), opaque(5): possibly a check of those constants) is tier potential. "
    "What is established for an input operand: on every analysed path of the context that reaches the instruction, no "
    "conditional branch, switch, call to a function that is not analysed, feof/ferror test, string inspection of the "
    "source buffer (including through the end pointer of strtol), store to untracked memory, table lookup or address "
    "computation indexed by the value, or comparison of a pointer derived from it depends on the input value, except "
    "comparisons of a sext/zext/trunc/+constant view of that value with a constant; each of those has been applied "
    "exactly and the witness operand value reported in detail.witness satisfies all of them. 'Depends on the input "
    "value' includes every value that records the outcome of an earlier decision about the input: a register or "
    "memory cell of any type (integer, pointer, floating point, unknown) that differs between the outcomes when they "
    "merge, and, when memory was changed under one outcome in a way the analysis does not track cell by cell (a "
    "library function writing a buffer, a store through an unknown pointer, a call that is not analysed), every "
    "memory content that is read as unknown afterwards and every result of a call that can read memory. A branch on "
    "such a value ends all claims about that input. A buffer keeps its input "
    "contract only if nothing is stored into it between the read and the conversion, except the terminator "
    "buf[n] = 0 with n the return value of the read. An allocation (malloc/calloc/realloc/operator new) that the "
    "program continues after is taken to have succeeded only for a size of at most PTRDIFF_MAX: larger values of an "
    "input used as its size are excluded afterwards. Loops are followed for 4 iterations, then all "
    "input facts are dropped; analysis of a root function stops after 400000 work units (one per instruction plus the size of each "
    "merged or forked state; deterministic); no claim is made for code not reached by then. If a wall-clock safety net "
    "(120 s per root, 900 s per module) fires, the adapter reports an analysis error instead of a partial result."
)

_USE = (
    "'Used' means: the value reaches, through casts to the same or a wider type and (unsigned kinds only) add, sub, mul "
    "and division by a constant, in a state where a wrapping input value is still not excluded "
    "(detail.wrapped_value_used_at_line), either (a) a size or offset sink, where a wrapped number is wrong whatever "
    "the intent: a size_t parameter of a modelled library function (allocation size, length of memcpy/memset/strncpy/"
    "fread/fwrite/recv/read/send/write/snprintf ...), the size of fgets, the offset of fseek/lseek, a length or address "
    "of the memcpy/memmove/memset intrinsics, the element count of new T[n] (operand of the overflow-checked size "
    "computation that feeds operator new) or an index of an address computation; or (b) any other argument of a call "
    "that is not analysed inline (an unknown function, printf, a variadic argument), other than the modelled "
    "value-inspecting functions (abs, isdigit, strlen, sqrt, htonl, ...), or an operand of user-written "
    "overflow-checked arithmetic. A use of class (b) counts only if the value derives from ONE input: a value that "
    "add/sub/mul combined from two different inputs (directly or in an ancestor: hash combine h*31+k, additive "
    "checksum, difference of two counters) may be modular by design and is never promoted there. A store is not "
    "a use (the stored value is followed through tracked memory and may be checked later). A comparison of the wrapped "
    "result is a check, not a use (the branch that follows it refines or invalidates the input); a mask, shift, remainder, xor/or or truncation of the result is a reduction "
    "after which the finding is never promoted; for an operation on two inputs any comparison of the result counts as a "
    "check of the wrap. Wraps that later arithmetic can cancel are not promoted: a run of constant additions is judged "
    "on its mathematical sum (n - 8 + 8 is n; c++ followed by c-- is c), and when an addition meets a value wrapped "
    "below zero, or a subtraction a value wrapped above 2^N-1 (a - 1 + b, n * 2 - 2), neither wrap is promoted. "
)

CLAIMS = {
    "signed_overflow_const": (
        "The add/sub/mul instruction carries nsw (signed C arithmetic) and there is an analysed path of the calling "
        "context on which its operands are the reported compile-time constants, whose mathematical result is not "
        "representable in the result type: signed overflow (undefined behaviour) on every execution of that path. "
        "Tier must: the path has no open undecided branch (see below). " + _SOURCES),
    "signed_overflow_input": (
        "The add/sub/mul instruction carries nsw (signed C arithmetic) and at least one operand is free input for which the "
        "reported witness value(s) make the mathematical result unrepresentable in the result type: there is an input, "
        "allowed by the input API's contract and not excluded by any check on the path, for which the instruction has "
        "signed overflow (undefined behaviour). This includes computations whose overflow is formally undefined but "
        "harmless on two's complement targets (e.g. -n for n = INT_MIN, a PRNG step written with int). " + _SOURCES),
    "unsigned_wrap_const": (
        "ALWAYS tier potential. The add/sub/mul instruction on i32 or wider has neither nsw nor nuw (unsigned C arithmetic), "
        "its operands are compile-time constants on an analysed path of the context, and the result of the operation on "
        "the operands read as unsigned numbers lies outside [0, 2^N-1] (a negative literal right operand of add/sub is read "
        "as the opposite operation, x + -1 is x - 1; negation 0 - x and arithmetic on such a negation are not reported). "
        "The wraparound is a fact, but it is well defined in C and a wrap that happens on every execution is normally "
        "intended modular arithmetic (in the Debian control every such line was a loop start like row-1 at row 0 or a "
        "masked counter), so no defect is claimed. " + _SOURCES),
    "unsigned_wrap_input": (
        "The add/sub/mul instruction on i32 or wider has neither nsw nor nuw (unsigned C arithmetic), at least one operand "
        "is free input, and for the reported witness value(s) the result of the operation on the operands read as unsigned "
        "numbers lies outside [0, 2^N-1]: there is an input, not excluded by any check on the path, for which the "
        "computation wraps modulo 2^N, while for other attainable inputs it does not. Tier must claims the defect "
        "'the wrapped (mod 2^N) value is used as if it were the mathematical result' and additionally requires that the "
        "wrapped result is used. " + _USE +
        "A wrap whose result is not used that way (e.g. the final n-- of while (n--), a result that is only compared, "
        "masked or reduced, a hash or checksum of several inputs handed to an ordinary function) stays tier potential. "
        "Never promoted (tier potential): a wrap that happens for every "
        "attainable input value, and x * C with a constant C >= 2^(N/2) (wraps for every x >= 2^(N/2): hash and PRNG "
        "multipliers). Values of signed origin "
        "(%d/%i conversions, atoi/strtol, getc, rand, anything sign-extended) contribute only their non-negative part: a "
        "negative value converted to unsigned is a sign conversion, not a wrap, and is not reported (so (size_t)n * 4 for "
        "negative int n is not reported). Assumption A3 (intent), needed only for uses of class (b): unsigned arithmetic "
        "on ONE input whose result is passed on as a number without any reduction, check or cancelling operation is not "
        "meant to be modular. Known residual of A3: arithmetic on a single input that is modular by protocol and handed "
        "directly to a function (a sequence number seq + 1, a tick counter t + delta) is reported; it has the same shape "
        "as the unchecked 'data + 1' the kind exists for and cannot be told apart. "
        "Negative literal operands and negations as in unsigned_wrap_const. " + _SOURCES),
    "narrow_signed_overflow_const": (
        "Arithmetic of a signed char/short object whose mathematical result is not representable in the signed 8/16-bit "
        "type it is converted to: either add/sub/mul nsw computed in int on operands sign-extended from iN (or literals) "
        "and truncated back to iN, or an iN increment/decrement (add/sub iN with a literal). Tier must requires IR evidence "
        "that the iN result is consumed as a signed quantity (sext, signext argument/return, signed comparison, sitofp) "
        "and a path without open undecided branch (see below); "
        "otherwise the finding is tier potential. There is an analysed path of the context on which the operands are the "
        "reported compile-time constants: the converted value differs from the mathematical result (implementation-defined "
        "conversion, C11 6.3.1.3p3) on every execution of that path. " + _SOURCES),
    "narrow_signed_overflow_input": (
        "As narrow_signed_overflow_const, but an operand is free input and the witness value makes the mathematical result "
        "unrepresentable in the signed 8/16-bit type. Tier must requires the IR evidence of a signed consumer AND that the "
        "converted value is used while an out-of-range input value is still not excluded (so the digit idiom "
        "'c -= 48; if (c < 0 || c > 9) return;' is tier potential). " + _USE + _SOURCES),
}


def analyze(bitcode, ctx):
    run = subprocess.run([str(BINARY), str(bitcode)], capture_output=True, timeout=1200)
    err = run.stderr.decode(errors="replace")
    log = os.environ.get("TYPED_INTOVER_STDERR_LOG")  # development aid: collect the tool's diagnostics (prototype mismatches)
    if log:
        with open(log, "a") as f:
            f.write("".join("%s\t%s\n" % (bitcode, l) for l in err.splitlines() if "roots_cut_by_time" not in l or "roots_cut=0 roots_skipped=0" not in l))
    if run.returncode != 0:
        raise RuntimeError("typed-intover failed: " + err[-300:])
    # The work budget per root is deterministic.  If a wall-clock safety net fired instead, the result would depend on
    # machine load: refuse it rather than report a partial analysis as complete.
    if "roots_cut_by_time=0 " not in err or "roots_skipped=0 " not in err:
        raise RuntimeError("typed-intover hit a wall-clock limit: " + err[-200:])
    out = []
    for line in run.stdout.decode(errors="replace").splitlines():
        if line.startswith("{"):
            out.append(json.loads(line))
    return out
