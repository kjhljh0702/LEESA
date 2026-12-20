# Integer conversion evidence and the 228 unmatched Debian searches

Narrowing is not the same event as overflow in an arithmetic operation.
On the tested target, a signed char holding 127 is promoted to int before
addition; 128 fits in int but not in signed char. The checker builds
instrumented bitcode and inspects it statically; no source program or runtime
handler is run or linked. It keeps only compiler-emitted implicit truncation
checks with both values constant, integer type descriptors, matching low bits,
and an original mathematical value outside the destination's range. It walks
only unconditional successor blocks from each defined function's entry.
It does not assert that a process actually enters or returns from the function.
Explicit casts, dynamic values, and checks behind unproven branches are not
reported. A defined or intentional conversion can also lose a value.

## Juliet

All 159 CWE-190/191 variant 01 cases were compiled with the same platform
as their earlier paired evaluation. The original arithmetic checker was
rerun at 10,000 states per entry; all 159 outcomes agreed with the frozen
ledger. The additional compiler check builds bad and good bodies separately.
Bad requires the annotated file and line and matching out-of-range direction.
A good warning counts anywhere in the case sources.

| Family | Pairs | Bad: original / union | Good: original / union |
|---|---:|---:|---:|
| CWE-190 | 90 | 10 / 20 | 1 / 2 |
| CWE-191 | 69 | 8 / 16 | 0 / 0 |

The 18 new bad matches are variations of signed char/short boundary arithmetic.
The additional good warning is retained: the guard in the unsigned-int square
case passes a long to an int parameter and the mathematical value changes.
It is not a claim that the intended bad multiplication occurred in the good
implementation. [Paired outcomes](juliet_01_narrowing_paired/rows.json).

## Debian

The complete 405-ID ledger was retained; all 157 eligible sink translation
units compiled independently (402 rows). Across these units the checker
emitted three conversion records, but **no integer alarm matched both its
exact sink and its direction**. No native detection or review-score change.
[Summary](debian405_narrowing/summary.json) | [Per-ID stages](debian405_narrowing/rows.json).

Of 348 searched true rows, 120 had exact flow; the other 228 break down
as follows. Each row appears in exactly one stage. An unobserved order
means no such prefix was recorded within the bounded run, not impossibility.

| Latest observation in the native run | True rows |
|---|---:|
| At least one endpoint location not visited | 101 |
| Both visited but no source-before-sink prefix observed | 69 |
| Ordered locations but not both modeled endpoints active in order | 12 |
| Both active in order, no exact operand-value match | 46 |

Of the last 46, 45 are labeled BufferOverflow and one IntOverflow. For the
45 buffer rows the existing write audit reports unknown length in 35,
unknown destination capacity in 8, unsupported format in 1, and a write
that fits in 1. These are overlapping research samples (not independent
defects). CFG order by itself cannot establish operand flow or byte extent.

From LEESA, with the existing corpus and receipts, use fresh output directories:

```sh
make build/narrowing-checks
env PYTHONPATH=. ../.venv/bin/python benchmarks/narrowing_audit.py juliet build/narrowing-juliet
env PYTHONPATH=. ../.venv/bin/python benchmarks/narrowing_audit.py debian build/narrowing-debian
```
