# Do the caller's objects establish the size of the write?

LEESA joins the Clang AST and LLVM instruction on file, line, column and
operation. It rejects ambiguous joins. LLVM mem2reg removes simple pointer
spills; this pass runs separately from the native search. The IR checker
inspects known byte counts at memory transfers, pointer origins and constant
offsets. Storage in the enclosing allocation is an **upper bound** on writable
space, conditional on a live object. It is neither the size of the closest
subobject nor the number of bytes before NUL. String length newly inferred
in IR requires an immutable initializer with a NUL at a known offset.

A context is a specific direct call, or two nested direct calls. An actual
destination, count and formatted argument from different calls are never
combined. Bounded lookback, indirect calls, interposable definitions and
offsets that cannot be evaluated can prevent a result. A callee's write
must lie on the unconditional entry prefix or after a branch where **all**
successors reconverge before exiting or repeating a block. This does not
prove reachability from main or that intervening calls return. There are at
most 64 nonlocal contexts per site; hitting the limit is recorded.

## Juliet, bad/good pairs

The control is the existing AST write checker, rerun on exactly the same
cases and checked against the saved per-case decisions. Compile bad and good
separately; link each side's translation units, not unrelated test programs.
Bad needs an exact annotated site. Good counts a warning anywhere in the
case sources. A warning means the lower bound on the write exceeds the upper
bound on capacity on the stated assumptions, not a reproduced crash.

| Criterion on 1,528 CWE-121/122 pairs | Bad | Good |
|---|---:|---:|
| Existing AST evidence | 268 | 0 |
| AST or same-function IR | 326 | 0 |
| Also include specific calling contexts | 366 | 0 |

Of the 98 new hits, 49 are memcpy and 49 memmove; 66 are CWE-121 and
32 CWE-122. These are repeated generated patterns, not 98 independent bugs.
Relaxing straight-line-only to proven reconvergence increased the number
with caller evidence from 122 to 138 without changing any case's combined
bad or good verdict. [Straight-line control](juliet_direct_call_extents/summary.json) |
[Final counts](juliet_reconverged_call_extents/summary.json) |
[Case transitions](juliet_reconverged_call_extents/rows.json).

## Debian, full denominator

All 405 IDs retained; 157 verified sink TUs serve 402 rows. No new strict
write-size warning. In the previous 43 true buffer rows with an ordered,
active source and sink but unknown length or capacity (32 distinct sink
locations), all 43 sprintf calls matched an emitted instruction. The IR
confirmed destination allocation size in 33, but did not resolve any of the
8 missing destination capacities. In 18/43 it identified storage for at
least one unresolved string input; in **none** did this establish a new
literal length. Only 9/43 had a direct caller of the containing function
in their sink TU; only one had an eligible context. The other 362 IDs are
not counted as true or false based on these 43.
[All-ID summary](debian405_reconverged_call_extents/summary.json) |
[Each alarm](debian405_reconverged_call_extents/rows.json).

Wily contributed four of the eight unknown-destination rows. To test whether
TU boundaries explained the result, use its published object lists and
local configured headers. All 92 listed source objects compiled; the real
linker's map selected 75 objects for the main executable (41 application,
34 archive members). The locally linked executable was never run. Compare
the **same compiled objects** alone vs linked as IR. Of 11 package-labeled
rows, 10 had their sink TU in this executable. At these 10 matched writes,
the number with a direct caller rose from 3 to 10, but none of their writes
passed the callee path condition above. This is not a negative vulnerability
verdict, and it is not a claim about every executable shipped by that package.
[Matched arms and build flags](wily_target_call_extents/summary.json) |
[Object membership](wily_target_call_extents/objects.json).

From LEESA, using the existing inputs and new output directories:

```bash
make -j2 build/size-bounds build/call-extents
env PYTHONPATH=. ../.venv/bin/python benchmarks/call_extent_audit.py juliet build/extent-juliet
env PYTHONPATH=. ../.venv/bin/python benchmarks/call_extent_audit.py debian build/extent-debian
env PYTHONPATH=. ../.venv/bin/python benchmarks/wily_extent_link.py build/extent-wily
```
