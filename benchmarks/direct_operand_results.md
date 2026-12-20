# What was checked on the Debian 405

| Stage | GT true (354) | GT false (51) |
|---|---:|---:|
| Both source coordinates inspected | 354 | 51 |
| Containing sink compilation unit replayed | 354 | 48 |
| Native value-flow search ran | 348 | 46 |
| Native value flow matched both endpoints | 120 | 6 |
| Earlier review criterion (native match or separate compiler evidence) | 136 | 6 |
| Earlier criterion or new confirmed string operand | 140 | 6 |

These are overlapping stages, not additive counts. The 11 rows without a
value-flow search break down as follows: endpoints in different executables
(4), absent from the named executable (3), no applicable endpoint rule (3),
and missing an IR endpoint (1). Neither a scope mismatch nor a missing rule
means the alarm was disproved. [Source coverage](debian405_returned_bounds/source_check/summary.json),
[counts](debian405_direct_operand_coverage/summary.json),
[decisions for each of the 405 IDs](debian405_direct_operand_coverage/rows.json).

## What the four additional matches mean

Clang finds a known-capacity destination and an unbounded string conversion
in a literal format. Independently, LLVM verifies that the return from the
declared input API is the exact value passed to the corresponding argument
at the reported source and sink. Only then is it added to the review set.
This does not show that any particular input is longer than the destination.
There was **no change** in strict capacity warnings or native value-flow matches.
All four gains were at distinct sites. Debian GT was used to investigate
earlier misses, so this is a retrospective comparison, not held-out performance.

Ten other alarms in the same unresolved-return cohort had a project function
rather than a verified input API. Using the GIS library's own make flags and
version data, all 29 candidate objects compiled. Six distinct definitions
accounted for all 17 argument occurrences in separate partial links; none
establishes the returned string length. These ten alarms are not counted as
new matches. The benchmark label refers to a source package mapping;
the documentation package is not a target executable.
[Partial-link receipts](grass_return_objects_configured/summary.json).

## Independent controls

On 1,768 paired Juliet cases (1,528 buffer cases and 240 environment/format
cases), no case met the specific new operand rule on either the bad or good
side. This set provides no estimate of its positive sensitivity. The existing
strict write check still matched 268 bad buffer cases at an annotated line,
with no warnings in their 1,528 good counterparts.
[Paired counts](juliet_direct_string_operands/summary.json).

To replay from LEESA with the local corpus, existing input receipts and fresh
output directories (no target programs are executed):

```bash
make build/size-bounds build/target-index build/ir-dump
env PYTHONPATH=. ../.venv/bin/python benchmarks/direct_operand_review.py build/operand-debian
env PYTHONPATH=. ../.venv/bin/python benchmarks/direct_operand_review.py build/operand-juliet --juliet
env PYTHONPATH=. ../.venv/bin/python benchmarks/grass_return_providers.py build/operand-gis
```
