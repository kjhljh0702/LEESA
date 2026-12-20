# Measuring string length across a function return

This changes the source-level write-size checker, not the operand-flow rules or
ranking score. A finding needs a lower bound on bytes written that exceeds the
known destination capacity. A string of unknown length is not evidence of an
overflow. All experiments are static; no target program ran.

Two direct, translation-unit-local helper shapes are supported. An immutable
literal return supplies its byte length before the first NUL. For a conditional
choice between two literals the checker keeps the entire interval. Alternatively,
a helper can fill a narrow character buffer, write a NUL at a known index and
return that same parameter. Its exact length can be used after assignment only
if the caller can independently supply enough capacity for both operations.
For allocations, this is conditional on a **defined normal return** from the
initializer, which must have stored through that very argument. Capacity comes
from the array or allocation expression, not from assuming the fill was in
bounds. The backwards check accepts a bounded number of plain pointer copies;
opaque calls, releases, conflicting paths and unknown capacities curtail it.

## Measured effects

Both arms inspected the same Clang AST and had to visit the same file, line,
column and callee with the same multiplicity. The only switch was availability
of return facts. In Juliet, a bad match must be at a manifest annotation; a good
warning anywhere in the case sources counts against the checker.

| Juliet CWE-121/122 family | Bad/good pairs | Bad matches before | Bad matches after | Good warned after |
|---|---:|---:|---:|---:|
| memcpy | 580 | 100 | 104 | 0 |
| memmove | 580 | 100 | 104 | 0 |
| snprintf | 368 | 56 | 60 | 0 |
| Total | 1,528 | 256 | 268 | 0 |

No previously matched case was lost; 1,260 remained unmatched. The 12 gains
are **all variant 42**, six stack and six heap examples. They are repeated
generated patterns, not 12 independent vulnerability mechanisms. The earlier
array-only/limited-origin comparison recovered three of these cases; the
verified live allocation and copy check recovered nine more.
[First comparison](juliet_returned_bounds_ab/summary.json) |
[Final paired counts](juliet_returned_bounds_live_ab/summary.json) |
[Individual cases](juliet_returned_bounds_live_ab/rows.json).

On Debian the full source audit again read both coordinates of **405/405**
alarms (193 files; 77 with at least one parse error; both positions mapped
to functions in 363). The write checker replayed all **157** verified sink
units for 402 rows (354 true, 48 false); the three absent from the named
executable remained explicit abstentions. Every baseline assessment agreed
with the previous ledger. No alarm changed assessment or gained a strict
capacity warning. This is not an incremental gain over the existing flow or
compiler review queue (136/354 true and 6/51 false).

Among **all** true buffer alarms with unresolved length, 14 (13 distinct
file/line locations) had an unbounded string conversion of a call result:
13 alarm rows had only a declaration in the sink's translation unit and
one had a nonlocal definition. In the earlier subset of 27 visited,
lowest-tier true buffer alarms with unresolved length, the corresponding
counts are 12 declaration-only and one nonlocal. This is a limitation of the
available call-body evidence, not proof that every declaration is an external
library or that its result is arbitrarily long. For these rows, verify the
actual linked provider or a valid API contract before inferring a bound.
[Source audit](debian405_returned_bounds/source_check/summary.json) |
[Debian counts](debian405_returned_bounds_live_ab/summary.json) |
[Per-alarm decisions](debian405_returned_bounds_live_ab/rows.json).

From LEESA, with existing corpus/configuration receipts and fresh output paths:

```bash
make build/size-bounds
env PYTHONPATH=. ../.venv/bin/python benchmarks/return_bound_pairs.py debian build/returned-debian
env PYTHONPATH=. ../.venv/bin/python benchmarks/return_bound_pairs.py juliet build/returned-juliet
```
