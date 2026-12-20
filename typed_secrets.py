"""Credentials and key material (build/typed-secrets, typed_secrets.cpp).

An object is sensitive because of how the program uses it: it is the password
argument of LogonUser, or it is hashed into the hash a key is derived from. It is
never inferred from an identifier. Writers and other calls on the object are
found through every pointer whose origins include it.
"""
import json
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-secrets"
TOOLS = [TOOL]
CWES = {226, 244, 256, 259, 319, 321, 534, 535, 591}
SEPARATE_DRIVERS = True
LINK_SUPPORT = True
FLAW_PROXY = True          # CWE 226 marks the comment before the end of the function that leaves the buffer
# Also analyse the inlined view (build/leesa-inline): values handed through references, void*, arrays and
# struct fields become SSA values there; findings of both views are joined.
INLINED_VIEW = True
CLAIMS = {
    "hardcoded_credential": "The only writer of the LogonUser password is a copy from a string literal.",
    "credential_from_network": "The only writer of the LogonUser password is a network receive, and it is never decrypted.",
    "credential_from_file": "The only writer of the LogonUser password is a read from a file stream (not stdin), and it is never decrypted.",
    "hardcoded_key": "The only writer of the data a key is derived from (CryptHashData -> CryptDeriveKey) is a copy from a "
                     "string literal; reported at the copy and where the derived key encrypts or decrypts.",
    "unlocked_credential": "A writer puts the LogonUser password into memory that no VirtualLock call locks.",
    "released_without_clearing": "The LogonUser password's memory is freed or reallocated and no call ever clears it.",
    "stack_credential_not_cleared": "The LogonUser password is a stack buffer that no call ever clears (at the returns of its function).",
    "credential_logged": "The LogonUser password is a %s argument of fprintf/fwprintf to a file stream.",
    "credential_to_console": "The LogonUser password is a %s argument of printf, or of fprintf to stderr/stdout.",
}
KIND_CWES = {"credential_protected": set(), "hardcoded_credential": {259}, "credential_from_network": {319}, "credential_from_file": {256},
             "hardcoded_key": {321}, "unlocked_credential": {591}, "released_without_clearing": {244},
             "stack_credential_not_cleared": {226}, "credential_logged": {534}, "credential_to_console": {535}}


def analyze(bitcode, ctx):
    raw = subprocess.run([str(TOOL), str(bitcode)], capture_output=True, check=True, timeout=300).stdout
    out = []
    for r in json.loads(raw):
        where, kind, tier = r.pop("where"), r.pop("kind"), r.pop("tier")
        out.append(dict(file=where[0], line=where[1], kind=kind, tier=tier, detail=r))
    return out
