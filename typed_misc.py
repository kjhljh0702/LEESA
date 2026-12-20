"""Assorted program facts (build/typed-misc, typed_misc.cpp): input bytes used as a store address,
socket call order, branches decided by constants or types, pointer differences across objects,
overlapping memcpy, check-then-open by name, stack addresses returned, unconditional recursion,
loops without exit, unsafe calls in signal handlers, file deletion under a time / random / counter
condition. Blocks the decided CFG cannot reach are ignored."""
import json
from pathlib import Path
import subprocess

TOOL = Path(__file__).resolve().parent / "build/typed-misc"
TOOLS = [TOOL]
CWES = {123, 364, 367, 469, 475, 479, 511, 526, 562, 570, 571, 666, 667, 674, 832, 835}
SEPARATE_DRIVERS = True
FLAW_PROXY = True       # CWE 667 marks the comment after the lock that is never released
LINK_SUPPORT = ("io.c", "std_thread.c")     # the suite's thread and lock routines (POSIX threads) are analysed too
INLINED_VIEW = True     # cross-function variants become single-function facts in the inlined view
CLAIMS = {
    "store_to_input_address": "The address of this store is a pointer loaded from bytes that an input routine "
                              "(recv/read/fgets/fread/ReadFile) wrote and nothing else writes: the input chooses where to write.",
    "socket_call_out_of_order": "On this socket accept() is reached before listen(), listen() before bind(), or accept() "
                                "before bind() (the earlier call dominates the later one, or the later one is missing).",
    "condition_always_false": "The branch condition is false on every execution (decided by constants, constant or "
                              "never-written globals, constant-returning functions or string literals, or by the value's type).",
    "condition_always_true": "The branch condition is true on every execution (decided by constants, constant or "
                             "never-written globals, constant-returning functions or string literals, or by the value's type).",
    "pointer_difference_of_distinct_objects": "Two pointers into different objects are subtracted (strchr/strstr results "
                                              "count as pointers into their first argument).",
    "overlapping_memcpy": "memcpy's source and destination ranges overlap (same object, constant offsets and length).",
    "check_then_open_by_name": "A path is checked (access/stat) and then opened by the same name: the file can change in between.",
    "returns_stack_address": "The function returns a pointer into its own stack frame.",
    "unconditional_recursion": "Every path from the function's entry to a return passes through a call of the function itself.",
    "loop_without_exit": "The loop has no exiting edge and no call that can leave it (exit, abort, longjmp, throw); "
                         "other calls are assumed to return.",
    "unsafe_call_in_signal_handler": "A function registered with signal() calls a routine that is not async-signal-safe.",
    "environment_value_output": "The value of an environment variable is written out (printed, logged or sent), directly or "
                                "through a function that passes it to such a routine.",
    "timed_file_deletion": "A file named by a literal is deleted under a branch whose condition depends on time(), rand(), a "
                           "file-time comparison or a loop counter.",
}
KIND_CWES = {"store_to_input_address": {123}, "socket_call_out_of_order": {666}, "condition_always_false": {570},
             "condition_always_true": {571}, "pointer_difference_of_distinct_objects": {469}, "overlapping_memcpy": {475},
             "check_then_open_by_name": {367}, "returns_stack_address": {562}, "unconditional_recursion": {674},
             "loop_without_exit": {835}, "unsafe_call_in_signal_handler": {479}, "timed_file_deletion": {511}, "environment_value_output": {526},
             "handler_object_freed": {364}, "unlock_of_unheld_lock": {832}, "lock_not_released": {667}}
CLAIMS["handler_object_freed"] = (
    "free() releases the object a global G points to while a function registered with signal()/sigset() accesses that "
    "object through G (a load or store through the pointer it loads from G, within two calls): the registration dominates "
    "the free and no signal-family call (signal, sigset, sigaction, sigprocmask, pthread_sigmask, ...) lies on any path in "
    "between, so a delivery of the signal before G is reset makes the handler use freed memory. Reported at the free and at "
    "the null test of G that the free depends on.")
CLAIMS["unlock_of_unheld_lock"] = (
    "pthread_mutex_unlock is called on a mutex that pthread_mutex_init initialised earlier in the same function (the "
    "initialisation dominates the unlock) and on no path in between is it locked: there is no pthread_mutex_* call on "
    "it or on a mutex not known to be another object, no call given a pointer into its object, and no call other than "
    "listed library routines (printf family, puts, malloc, free, time, sleep, ...). The mutex is not held when unlocked "
    "(undefined behaviour for a default mutex, EPERM for an error-checking one). Reported at the call and at each inlined "
    "call site of it.")
CLAIMS["lock_not_released"] = (
    "pthread_mutex_lock is called on a mutex that the function initialised (in an object it allocated with malloc), and "
    "some path from the lock reaches a return of the function with no unlock and no call that could unlock it (as for "
    "unlock_of_unheld_lock); the object does not escape (its pointer reaches only pthread_mutex_* calls, free, field "
    "addresses and comparisons, or is kept in a global of internal linkage used by this function alone), so no other code "
    "can release the lock. Reported at the lock, at its inlined call sites and at the return.")


def analyze(bitcode, ctx):
    raw = subprocess.run([str(TOOL), str(bitcode)], capture_output=True, check=True, timeout=300).stdout
    out = []
    for r in json.loads(raw):
        where, kind = r.pop("where"), r.pop("kind")
        out.append(dict(file=where[0], line=where[1], kind=kind, tier=r.pop("tier", "must"), detail=r))
    return out
