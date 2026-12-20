"""Typed injection checker (CWE-78/134/90/114/426/427/15/23/36) for benchmarks/typed_run.py.

The analysis is done by build/typed-injection (typed_injection.cpp, an abstract
interpreter over the mem2reg bitcode); this module only runs it and normalises
paths. The checker sees the bitcode only: no flaw lines, labels or sides.

Tier "sanitized" (never a warning): a record of a check that the code passes because of a step of the program
itself. It is emitted (a) next to a potential flow whose must claim is kept from being established by a
validation, filter, replacement or neutralising step - a test of the input's bytes, a write into the buffer,
a copy or choice made under a test of the input, a scanset, a mapping of the bytes, an argv position that is
not parsed by a shell - and (b) for a printf/scanf-family call whose format is a constant while the input is
the data argument of one of its %s conversions (the tainted_format check passes). detail.sanitizer names the
step, detail.sanitizer_at gives its positions [file, line, column], detail.would_be the kind that was not
claimed, detail.source the input calls. A record is dropped where the same flow is must at the same line.
Every finding also carries detail.source (input positions) and detail.context (call sites, outermost first).

With LEESA_OPEN_PROGRAM set (one translation unit of a larger program) the initialiser of a global with external
linkage is not taken to hold when main starts: code of other units may have changed it.

Build the binary (from the LEESA root):
  clang++-10 $(llvm-config-10 --cxxflags) -O2 typed_injection.cpp -o build/typed-injection \
      $(llvm-config-10 --ldflags --libs core irreader analysis support --system-libs)
"""
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
BIN = ROOT / "build/typed-injection"

CWES = {78, 134, 90, 114, 426, 427, 15, 23, 36}
TOOLS = [BIN]
# Juliet: the suite's support routines (printLine, globalReturnsTrue, globalReturnsTrueOrFalse, ...) are analysed as
# code. Certain reachability needs their bodies: a call of an external function that is not a standard routine known
# to return breaks it, and branches on their results are decided only when they are analysed.
LINK_SUPPORT = True

_FLOW = (
    "MUST means: in the calling context given in detail.called_from there is a control-flow path from each input call "
    "listed in detail.sources (recv/recvfrom, fgets/fgetws/gets, read/fread/ReadFile, getline, fgetc-family, "
    "scanf-family %s and scansets that exclude nothing but white space, getenv/_wgetenv/GetEnvironmentVariable) to the "
    "reported call on which (1) the input API wrote into, or returned, exactly one tracked memory object (a stack slot "
    "of that context, a global, the most recent allocation of a heap site, the region returned by getenv/getline), "
    "possibly followed by copies (strcpy/strncpy/strcat/strncat/memcpy/memmove/strdup, sprintf-family %s with a "
    "constant format, byte-store loops, toupper/tolower of a byte) whose destination is again exactly one tracked "
    "object and whose source pointer was neither found by a search in the input nor selected under a condition on its "
    "contents, and (2) the string that starts at the reported operand contains the input: the operand points to exactly "
    "that object at a known offset which either lies inside the input (placed at an exactly known offset by one "
    "contiguous write) or lies at or before its start with every byte in between being a known non-zero constant at "
    "the API's character width; an appended or formatted string of unknown length counts from its own start (not when "
    "a %c conversion, which may write a NUL, precedes the string in the format); an operand or copy source at an "
    "offset that is not known and is computed from the input itself (b + strlen(b), a pointer advanced by a loop "
    "over the input) is not established. Input "
    "whose extent (bounded by the size given to the input API or copy) ends at or before the operand's offset - another "
    "field of the same object - is not reported at all, and an operand at a position chosen by a search in the input is "
    "not established. The same is required of the source pointer of every string copy on the way. "
    "(3) Between input and use the analysis found none of: "
    "(a) a test of the input: a branch (or select) whose condition depends on the buffer's bytes - directly, through "
    "strcmp/strchr/strspn/sscanf/atoi/isalnum-style results, through flags, counters or pointers set under such a "
    "condition, in memory or returned by a callee (the result of a file-system probe - access, stat, lstat and the "
    "like - describes the file system, not the bytes, and is no such test). Any such test other than a test for CR/LF, for NUL, or of a string "
    "length / loop bound counts as soon as ONE analysed path from the input to the use crosses it, on both outcomes, "
    "whether or not the use is control dependent on it and whatever its failure arm does (it may call a function that "
    "does not return), also when other paths bypass it; a CR/LF, NUL or length test counts only when the use itself "
    "is control dependent on it and it is evaluated on every path to the use; "
    "(b) a write into the buffer other than appends, the listed copies, and NUL terminators that are unconditional or "
    "guarded only by tests for CR/LF, NUL or the string length - a modification made under a condition on the input "
    "counts for all paths through the following merge, and so do a non-input byte stored at a position that is not "
    "exactly known, a byte computed from input bytes by arithmetic (other than identities such as x+0 or x&0xff) and a "
    "byte selected between an input byte and another value under a condition on the input; "
    "(c) a call that could change the buffer: the buffer and everything it is reachable from were not "
    "passed to a function that is neither analysed nor a modelled library function, a buffer reachable from a global "
    "saw no such call at all, and no write through an untracked pointer could alias it; "
    "(d) contradictory facts about one tested value at the input and at the use: branch edges that dominate the input "
    "call and branch edges that dominate the use (in their functions and calling frames) constrain the same "
    "expression - the same SSA value, or the same text over SSA values, globals, stack slots, constants and "
    "strcmp/strlen/atoi-style calls, not computed on a CFG cycle, where a formal parameter (or a stack slot that only "
    "holds a copy of one, as for a struct passed by value) stands for the actual argument at the call site of its "
    "frame, a call of an analysed function that writes no memory but its own stack slots and has one return stands for "
    "the expression it returns, and a comparison of two values is also the comparison with swapped operands and the "
    "negation of the inverse comparison - to disjoint sets (== k1 / == k2, different switch "
    "cases, disjoint signed ranges, disjoint unsigned ranges of the value at one bit width, equality with two "
    "different string literals, a truth value and its negation); or the block of the use (or of a call leading to it) "
    "has several incoming edges and each of them, with the edges dominating its source and the facts of the other "
    "frames, contradicts the facts at the input in this way (use under x == 0 || x == 1, input under x > 1); "
    "(e) a flag that rules the use out: a branch edge that every path to the use (in its function or a calling "
    "frame) must take tests a value - possibly after casts and +,-,^,&,| by constants - that is a phi whose incoming "
    "values on every edge reachable from the input fail the test (flag = 1 where the input is read, use under "
    "flag == 0; a non-null address against NULL; a phi on a cycle with the input only when every path from the input "
    "to the test enters the phi's block and passes the test before the use), the result of the call that contains "
    "the input whose returns reachable from the input all fail it (also through the result of a call inside it that "
    "contains the input), a truth value that the edges dominating the input "
    "constrain in the opposite way; or every analysed path from the input to the use is excluded at some branch edge "
    "it takes: the paths on which the input was read are described by at most four alternatives, kept apart by the "
    "values that call results, returned values and loaded flags have on them, and at a branch edge an alternative is excluded when its value of the "
    "tested value - possibly after casts, comparisons with constants and +,-,^,&,| by constants - fails the test, "
    "where that value is known for: a value loaded from one exactly known memory cell - a "
    "stack slot, a global, the most recent allocation of a heap site - on the paths of the alternative "
    "(its value when the input call returned, or a value stored to exactly that "
    "cell afterwards, also one of a few constants chosen by a phi or select, and the bytes of a copy of known "
    "contents into exactly that object), as loaded in the testing block or earlier in the same activation; the result "
    "of a call of an analysed function on those paths: the value its return gives on them (a constant, one of a few "
    "constants, a non-null address, a value loaded from memory in the return block with no write after it, the "
    "result of a nested call, the incoming value of a returned phi on the edge the paths took); "
    "any other value the analysis knows on every path (a constant, one of a few constants, a non-null address). "
    "Any other change of the object after the input (a store at an unknown offset or through a "
    "pointer with several targets, a copy or library write into it other than the copy of known bytes, an unknown "
    "call that can reach it, a write through an untracked pointer that may alias it) makes the cell's value unknown "
    "(then (e) does not apply to it); "
    "(f) loop-carried state: in a function of the calling context the input (or the call leading to it) and the use "
    "(or the call leading to it) lie in one loop, every path from the input to the use crosses a back edge of a loop "
    "containing both, and the use is control dependent on a branch inside such a loop either (1) staying in the loop, "
    "with a condition computed from a phi in the header of such a loop, from a value loaded from a stack slot or "
    "global that the loop changes other than by storing one of a few constants (a store of a computed value, a call "
    "given its address unless it is an analysed function that stores only such constants through it, a call of an "
    "analysed function that stores a computed value to the global), or from the "
    "result of a call of an analysed function on such values - a counter or state variable that the analysis "
    "does not follow across iterations; or (2) leaving the loop, testing a counter (a header phi that starts at "
    "constants and changes only by constant steps of one sign, without signed overflow) such that every counter value "
    "after the first iteration takes the edge away from the use, while the input cannot re-enter that loop from "
    "outside before the use. "
    "Assumptions: every CFG path is feasible unless a branch condition evaluates to a constant in the analysed "
    "context (a function body is followed path-exactly while its conditions are constants, then with joins; the "
    "reported tier is that of the final, most joined evaluation) or (d) or (e) applies; other relations between "
    "different tested values, and values that change around a loop (counters, state variables updated on a CFG "
    "cycle) other than by (f), are not reasoned about; a size, count or precision operand that is not a known constant is taken to "
    "leave room for input unless it is chosen by a phi or select among values of which one leaves no room "
    "(then potential); C++ exception unwinding edges are not followed; execution is single-threaded; "
    "the initialiser of a global holds when main starts (with LEESA_OPEN_PROGRAM only for globals of internal "
    "linkage); modelled library functions behave as documented and other external functions do not write to memory they were "
    "not given and cannot reach; a terminator stored at an offset that is not known (buf[n] = 0) is taken to lie "
    "inside or after the input, and a size or count that is a known constant leaving no room for input (fgets size 1, "
    "read of 0 bytes, strncat of 0 characters, %.0s, a snprintf size filled by the literal text) means no input is "
    "stored. Terminators inside or after the input are not modelled, i.e. the claim is that the string the API reads "
    "runs into bytes written by the input API, not that a particular payload survives. The value of one environment "
    "variable is taken to be the same at every call that "
    "reads it (a test of it at one call counts for the value returned by another). Whether the "
    "input source is trusted in the deployment is not judged (kinds ending in _env are fed only by environment "
    "variables), with these exceptions, reported as potential: a standard environment variable used for the purpose "
    "its definition gives it (HOME, TMPDIR, XDG_* ... inside a path operand or as an element of a search-path "
    "variable; SHELL, EDITOR, VISUAL, PAGER ... as the program to run) and a search-path variable set from its own "
    "previous value (PATH=/opt/bin:$PATH). A sink inside an inline function of an included header that only "
    "forwards its own argument is reported at the calling line in the translation unit (detail.library_wrapper). "
    "POTENTIAL: the same flow, but one of the conditions is not established (detail.not_established lists which)."
)

_WIDTH = (
    "WIDTH MISMATCH kind: the operand buffer is declared with elements of another width than the API's character "
    "type (detail.element_width_mismatch, e.g. a wchar_t array handed to a narrow API). Clause (2) is applied at the "
    "API's character width: a zero byte inside the wide constant text before the input ends the string the API reads, "
    "so such a finding is potential (detail.api_view is the constant text as the API reads it, "
    "detail.input_in_api_string says whether the input lies inside the API's string); it is must only when the input "
    "starts the operand or every byte before it is a known non-zero byte. Decisions that depend on constant text (is "
    "the program a shell and the flag -c, which environment variable is set) are made on what the API reads. "
)

_KINDS = {
    "tainted_command": "The command operand of system/popen/_wsystem/_wpopen, the program operand of an exec*/spawn*/"
                       "posix_spawn/CreateProcess call, the command-string argument (see below) of a constant POSIX "
                       "shell path (sh, bash, dash, ksh, zsh, ...), or an argument after a constant /c or /k of cmd.exe "
                       "(or -Command of PowerShell) in such a call holds input bytes. For a POSIX shell the command "
                       "string is the first operand after its leading constant option clusters, one of which holds "
                       "'c' (sh -c CMD, sh -e -c CMD, sh -ec CMD, sh -c -- CMD); -s, -o, value-taking long options or a "
                       "script operand before it mean no argument is a command string; busybox must run a shell "
                       "applet. For cmd.exe / PowerShell only switches may precede the flag. Later arguments of a POSIX "
                       "shell (positional parameters) and arguments of other programs are potential. ",
    "tainted_format": "The FORMAT operand (not a data argument) of a printf/scanf-family call (narrow, wide, v*, _chk and "
                      "Windows forms, syslog, err/warn) holds input bytes. ",
    "tainted_path": "The path operand of fopen/open/creat/CreateFile/std::[io]fstream::open (or unlink/remove/mkdir/...) "
                    "holds input bytes; detail.traversal tells whether the input starts the path or follows a constant "
                    "prefix. ",
    "tainted_library": "The library name operand of LoadLibrary/LoadLibraryEx/dlopen holds input bytes. ",
    "tainted_ldap_filter": "The filter operand of an ldap_search* call holds input bytes. ",
    "tainted_search_path": "The string given to putenv/_putenv/_wputenv (or the value given to setenv/"
                           "SetEnvironmentVariable/_putenv_s) holds input bytes and the variable being set is a search-path "
                           "variable (PATH, LD_LIBRARY_PATH, LD_PRELOAD, ...) according to the constant text the API reads "
                           "before the input, or the input also chooses the variable name. ",
    "tainted_hostname": "The name operand of SetComputerName/SetComputerNameEx/sethostname/setdomainname holds input bytes. ",
}

CLAIMS = {}
for _k, _text in _KINDS.items():
    CLAIMS[_k] = _text + _FLOW
    CLAIMS[_k + "_env"] = _text + "All contributing inputs are environment variables. " + _FLOW
    CLAIMS[_k + "_widthmismatch"] = _text + _WIDTH + _FLOW
    CLAIMS[_k + "_env_widthmismatch"] = _text + "All contributing inputs are environment variables. " + _WIDTH + _FLOW
for _s in ("", "_env", "_widthmismatch", "_env_widthmismatch"):
    CLAIMS["tainted_env_value" + _s] = (
        "potential only: the value of an environment variable that is not a known search-path variable (or whose name "
        "is not a known constant in the string the API reads) holds input bytes. " + (_WIDTH if "width" in _s else "") + _FLOW)
CLAIMS["relative_library"] = (
    "MUST means: the name operand of this LoadLibraryA/W/ExA/ExW call in the reported calling context is the constant "
    "string detail.library, which contains no directory separator or drive, is not one of the Windows KnownDLLs and "
    "not an API-set contract name (api-ms-win-*, ext-ms-*), so the module is located through the DLL search order "
    "(application directory, system directories, current directory, PATH) rather than at a fixed place. Either the "
    "name holds on every analysed path (detail.on_every_path), or it holds on at least one path into the last "
    "control-flow merge before the call (or for one of several constant targets of the operand) and no branch decides "
    "whether the call executes, in its function and in every calling frame; every CFG path is assumed feasible. "
    "Assumptions: constant content is established by must-reaching stores/strcpy of constants into one tracked buffer; "
    "the LoadLibraryEx flags are constants that neither restrict the search (LOAD_LIBRARY_SEARCH_*: no finding) nor "
    "load the module without running its code (LOAD_LIBRARY_AS_DATAFILE, _AS_DATAFILE_EXCLUSIVE, _AS_IMAGE_RESOURCE, "
    "DONT_RESOLVE_DLL_REFERENCES: potential) nor ask for the undocumented altered search with a relative name "
    "(LOAD_WITH_ALTERED_SEARCH_PATH: potential); "
    "the module does not call SetDllDirectory/SetDefaultDllDirectories/AddDllDirectory (otherwise potential); "
    "a name that is the initializer of a global which a call the analysis does not follow may have changed (an "
    "unmodelled external function for a global of external linkage, an unanalysed call for any global) is potential; "
    "exception edges are not followed; manifests, SafeDllSearchMode and whether the searched directories are writable "
    "by an attacker are not judged.")
CLAIMS["relative_command"] = (
    "The command string of system/popen is a constant whose program word has no directory part and is not a shell "
    "built-in (on Windows a name ends at any of . ( : / + , ; =, as cmd.exe reads it), either on every analysed path of "
    "the reported context, or on some paths while nothing decides whether the call runs; so the program is found by a "
    "search. Must on a Windows target, where the command processor searches the current directory before PATH (a "
    "planted file runs, as for relative_library), when the module never changes its environment or current directory "
    "(no setenv / putenv / SetEnvironmentVariable / chdir / SetCurrentDirectory call, no store to environ) and the "
    "string is not the initializer of a global that a call the analysis does not follow may have changed (an "
    "unmodelled external function for a global of external linkage, an unanalysed call for any global). Potential "
    "on POSIX, where only the inherited PATH is searched and whether its invoker controls it is not established, and "
    "for the file operand of exec*p / spawn*p calls, whose search order is not judged.")

# Kinds whose claim concerns a buffer handed to an API with another character width (see _WIDTH).
WIDTH_MISMATCH_KINDS = sorted(k for k in CLAIMS if k.endswith("_widthmismatch"))


def analyze(bitcode, ctx):
    p = subprocess.run([str(BIN), str(bitcode)], capture_output=True, timeout=900)
    if p.returncode:
        raise RuntimeError("typed-injection rc=%d: %s" % (p.returncode, p.stderr.decode(errors="replace")[-300:]))
    out = []
    for line in p.stdout.splitlines():
        if not line.strip():
            continue
        f = json.loads(line)
        f["file"] = os.path.realpath(f["file"])
        out.append(f)
    return out
