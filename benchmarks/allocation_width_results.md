# Allocation-size review on all Debian 405 IDs

This is a compile-only replay of a labeled alarm benchmark, not a blind
whole-program scan. No target executable was run. The detector operates on
an entire unit before evaluation joins warnings to exact allocation lines.
An allocation warning is neither a proven overflow nor an exact source-to-sink flow.

## What ran

The width check compiled 158 distinct translation units covering all 405 sink
rows. For 402 rows we replayed the 157 existing target-unit receipts. Three
rows labeled mlock refer to a source file included in the same package's
c-client library but absent from the mlock executable. In a temporary copy
we used upstream's source setup and Linux IPv6 osdep generator with TLS and
password authentication disabled. The original file hashes and all four
distinct source/sink lines for these three rows were verified in generated
IR. They count as checks of library source only, not mlock detections.

The original target-level search was **not** rerun or reclassified. It ran
for 394 IDs. Four others span independent executables, three are absent from
the named executable, three lack applicable endpoint rules, and one lacks an
IR endpoint. These are abstentions, not predictions of safety.

## What the new signal measures

An O0 + mem2reg pass checks the size arguments of externally declared standard
malloc, calloc and realloc calls. It follows an integer extension and optionally
up to four intervening constant positive scales/additions. It uses LLVM's
operand ranges at the call to distinguish a narrow addition, subtraction or
multiplication whose mathematical result may exceed the narrow type from one
known to fit. It records both the operation and the allocation location.
The sign interpretation comes from the extension, not recovered source types.
An unconstrained operand may produce a warning. Correlated values, conditions
in callers, checks the range analysis cannot establish, and intentionally
modular operations can all cause false positives.

| Criterion | GT true / 354 | GT false / 51 |
|---|---:|---:|
| Existing exact native value-flow match | 120 | 6 |
| Previous flow or stronger independent review evidence | 140 | 6 |
| Above or new width signal | 175 | 10 |
| Any previous evidence, including weaker syntax leads | 209 | 18 |
| Any previous evidence or new width signal | 215 | 22 |

The extra 35 true and four false rows over the stronger criterion cover 35
distinct sink lines in total. Of the 35 true rows, 29 already had a syntax
lead. Thus six true and four false alarms were entirely new to the review
queue. These are alarm IDs, not counts of independent defects.

As a development-set control we preserved the original high tier, then placed
width signals above syntax-only leads. Full-cohort, half-credit-for-ties ROC
AUC **fell from 0.653789 to 0.644760**. We keep the feature opt-in; it did
not improve the default ranking or the native flow detector. Thresholds or
weights should not be picked on this result and then reported as independent
test performance.

[Per-ID ledger](debian405_allocation_width/ledger.tsv) |
[Measurements and receipt](debian405_allocation_width/summary.json).
To reproduce from LEESA with the archived package sources and build flags:

```sh
make build/allocation-width build/target-index
env PYTHONPATH=. python3 benchmarks/allocation_width_audit.py build/width-replay
```
