"""Statement-level facts from the clang AST (build/typed-syntax, typed_syntax.cpp).

Each unit of the program is parsed with the same flags it is compiled with.
Only constructs written in the unit itself (not in headers, not produced by a
macro expansion) are reported.
"""
import json
from pathlib import Path
import subprocess


TOOL = Path(__file__).resolve().parent / "build/typed-syntax"
TOOLS = [TOOL]
CWES = {242, 247, 272, 284, 325, 327, 328, 338, 377, 390, 396, 397, 398, 459, 467, 468, 478, 480, 481, 482, 483, 484, 506, 510, 546,
        570, 571, 587, 605, 620, 676, 685, 688, 780, 785}
# CWE 459 marks the comment where the removal is missing; the closing braces that follow are accepted.
FLAW_PROXY = True
SEPARATE_DRIVERS = True
LINK_SUPPORT = False
CLAIMS = {
    "assignment_as_condition": "The controlling expression (or an operand of !, && or || in it) is a plain assignment, "
                               "not wrapped in an extra pair of parentheses: its value is the assigned value.",
    "comparison_as_statement": "An expression statement computes a comparison and discards its result.",
    "misleading_indentation": "A statement after an unbraced if/else/while/for body starts on the next line with exactly "
                              "the body's (deeper) indentation: it looks guarded by the condition but always runs. The "
                              "all-on-one-line form (if (c) a; b;) is reported in the potential tier.",
    "empty_body": "The if/while/for body is an empty statement (';' on the condition's line) directly followed by a "
                  "braced block, which looks guarded and always runs.",
    "no_effect_statement": "An expression statement without side effects whose value is discarded (not a void cast).",
    "self_assignment": "A variable is assigned to itself.",
    "empty_statement": "A stand-alone ';' statement among the statements of a block.",
    "empty_block": "An empty block: a stand-alone {}, an if/else/while/for body {}, or a switch every label of which is "
                   "followed only by break.",
    "empty_function": "A function (not main, not a method) whose body is empty.",
    "error_ignored": "An empty branch handles a failure test (of errno, or of the result of a routine that reports failure "
                     "through it, directly or through a local assigned from such a call), or an empty catch handler.",
    "suspicious_comment": "A comment inside a function body (in code the preprocessor keeps) contains one of the words BUG, "
                          "FIXME, HACK, LATER, TODO or XXX (upper case, as a word).",
    "unbounded_input_read": "Input is read into a character array without a bound: gets/_getws, or an istream >> "
                            "char array extraction with no width() set on that stream earlier in the function.",
    "fixed_address_pointer": "A non-zero integer constant is cast to a pointer: the pointer holds a fixed address.",
    "generic_catch": "The handler catches every exception: catch (...) or catch of std::exception itself.",
    "generic_throw": "std::exception itself is thrown, or a throw specification names std::exception or '...'.",
    "insecure_temp_file": "A file is opened by a name a temp-name routine generated (tmpnam, tempnam, mktemp, "
                          "GetTempFileName), without exclusive creation (O_EXCL, fopen 'x', CREATE_NEW): another process "
                          "can create or link that name between the two calls.",
    "full_access_request": "A Win32 call requests every access right (GENERIC_ALL, STANDARD_RIGHTS_ALL, *_ALL_ACCESS), or "
                           "creates a named pipe without FILE_FLAG_FIRST_PIPE_INSTANCE (another process may own the name).",
    "machine_wide_privilege": "A registry key is opened or created machine-wide (HKEY_LOCAL_MACHINE, SHREGSET_HKLM, "
                              "SHRegOpenUSKey ignoring HKCU), which needs administrator rights.",
    "ambiguous_command_line": "CreateProcess gets no application name and an unquoted command line whose executable path "
                              "contains a space: a shorter path prefix is tried as the executable first.",
    "weak_cipher": "A key is derived or generated for a broken cipher (DES, 3DES, DESX, RC2, RC4, RC5), or such a key "
                   "is used to encrypt or decrypt.",
    "weak_hash": "A hash object is created for MD2, MD4, MD5 or SHA-1.",
    "rsa_without_oaep": "Data is encrypted with an RSA key without CRYPT_OAEP padding.",
    "path_buffer_below_max_path": "A Win32 path routine that writes up to MAX_PATH characters is given an array of fewer "
                                  "than MAX_PATH (260) elements.",
    "password_set_without_old": "NetUserSetInfo with level 1003 sets a user's password without the old password.",
    "weak_prng": "A statistical pseudo-random generator (rand, random, drand48, ...) produces the value.",
    "reverse_dns_decision": "A host name obtained by reverse lookup (gethostbyaddr/getnameinfo) is compared as a string: "
                            "the decision trusts reverse DNS.",
    "pointer_offset_scaled_twice": "A pointer is offset by n * sizeof(its element type): pointer arithmetic already scales by the "
                                   "element size, so the offset is that factor too large.",
    "function_address_compared": "A function's address is compared with NULL (the call parentheses are missing): never equal.",
    "address_reuse_enabled": "setsockopt enables SO_REUSEADDR: another socket may bind the same port.",
    "peer_identity_compared_with_literal": "The peer's address (inet_ntoa) or reverse-lookup host name is compared with a literal: "
                                           "access depends on a hard-coded host.",
    "format_argument_missing": "A printf-family call has fewer arguments than its literal format's conversions consume.",
    "format_argument_type": "A printf-family argument's type does not fit its conversion (%s given a non-pointer, %d a pointer "
                            "or floating value, %f a non-floating value).",
    "crypto_step_missing": "A CryptoAPI step uses a handle that the required earlier step never produced in this function: data "
                           "hashed into a hash never created, a key derived from a hash with no data, or encryption with a key "
                           "never derived, generated or imported.",
    "hidden_payload_executed": "A literal is decoded (CryptStringToBinary) or decrypted in place (CryptDecrypt) and then executed "
                               "(system, WinExec, CreateProcess, ShellExecute, exec/spawn).",
    "file_times_modified": "SetFileTime changes a file's timestamps.",
    "file_contents_sent": "A buffer filled from a file (fgets/fread/ReadFile on a stream other than stdin) is sent over a socket.",
    "screen_capture_saved": "Screen contents (BitBlt/GetDIBits) are captured and written to a file.",
    "temp_file_not_removed": "A temporary file created by mkstemp/tmpnam is never removed in the function (no unlink/remove of "
                             "its name); reported at the closing braces after the creation.",
    "condition_always_false": "The if condition is a compile-time constant false (or compares string literals / unmodified "
                              "literal-initialised arrays that differ).",
    "condition_always_true": "The if condition is a compile-time constant true (or compares equal string literals / unmodified "
                             "literal-initialised arrays).",
    "case_fall_through": "Control reaches this case label from the end of the previous non-empty case, whose last "
                         "statement can complete normally (no break/return/goto/continue/throw/noreturn call/[[fallthrough]]).",
    "switch_without_default": "The switch on a (non-enumeration) integer value has no default label: values without a "
                              "case label skip the whole switch.",
    "sizeof_pointer_allocation": "The allocation size is sizeof of the pointer variable the result is assigned to: the "
                                 "pointer's size, not the size of what it points to.",
}
KIND_CWES = {"assignment_as_condition": {481}, "comparison_as_statement": {482}, "misleading_indentation": {483}, "empty_body": {483},
             "case_fall_through": {484}, "switch_without_default": {478}, "sizeof_pointer_allocation": {467},
             "no_effect_statement": {398}, "self_assignment": {398}, "empty_statement": {398}, "empty_block": {398},
             "empty_function": {398}, "error_ignored": {390}, "suspicious_comment": {546},
             "unbounded_input_read": {242, 676}, "fixed_address_pointer": {587}, "generic_catch": {396},
             "generic_throw": {397}, "insecure_temp_file": {377}, "full_access_request": {284},
             "machine_wide_privilege": {272}, "ambiguous_command_line": {272}, "weak_cipher": {327}, "weak_hash": {328},
             "rsa_without_oaep": {780}, "path_buffer_below_max_path": {785}, "password_set_without_old": {620},
             "weak_prng": {338}, "reverse_dns_decision": {247}, "pointer_offset_scaled_twice": {468},
             "function_address_compared": {480}, "address_reuse_enabled": {605}, "peer_identity_compared_with_literal": {510},
             "format_argument_missing": {685}, "format_argument_type": {688}, "crypto_step_missing": {325},
             "hidden_payload_executed": {506}, "file_times_modified": {506}, "file_contents_sent": {506},
             "screen_capture_saved": {506}, "temp_file_not_removed": {459}, "condition_always_false": {570},
             "condition_always_true": {571}}
_RESOURCE = None


def analyze(bitcode, ctx):
    global _RESOURCE
    if _RESOURCE is None:
        _RESOURCE = subprocess.run(["clang-10", "-print-resource-dir"], capture_output=True, text=True, check=True).stdout.strip()
    out = []
    for unit in ctx["units"]:
        lang = [] if Path(unit).suffix == ".c" else ["-xc++"]
        run = subprocess.run([str(TOOL), str(unit), "--", *lang, *ctx["flags"], "-resource-dir", _RESOURCE],
                             cwd=ctx["cwd"], capture_output=True, timeout=300)
        # The tool always prints a JSON array (also after compile errors); no output means it crashed.
        if not run.stdout.strip(): raise RuntimeError("typed-syntax produced no output (rc %d): %s" % (run.returncode, run.stderr[-300:]))
        for r in json.loads(run.stdout):
            where, kind = r.pop("where"), r.pop("kind")
            out.append(dict(file=where[0], line=where[1], kind=kind, tier=r.pop("tier", "must"), detail=r))
    return out
