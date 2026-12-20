# Callee lifetime evidence and Debian 405 coverage

The two experiments below use static compilation and analysis, not execution
of a benchmark binary. A ground-truth alarm is an evaluation unit, not
necessarily a distinct bug or physical location.

## Juliet: did the typed checker improve?

In each arm the analyzer links the same actual suite support file, enters the
same bad/good functions and uses the same 10,000-state budget per entry.
An added witness requires the same modeled allocation to be released before a
direct local call, bound to its pointer parameter, then used inside that
particular invocation. A call name or a pointer argument alone is not evidence.
The manifest is consulted only after analysis. The option emits a separate
`callee_lifetime.json`; existing terminal events retain their definition.

| Family | Pairs | Original terminal matches | First-release-only matches | Additional caller matches | Good cases warned, before / after |
|---|---:|---:|---:|---:|---:|
| Double free (415) | 962 | 508 | 312 | 0 | 0 / 0 |
| Use after free (416) | 459 | 286 | 0 | 154 | 0 / 0 |

All 1,421 pairs compiled and all prior categories were retained. In 66 of the
154 added bad cases the callee contains a load from the released argument;
in 88 it passes that argument to a standard string-output operation with a
verified immutable format. The latter relies on the library contract, not an
observed machine load or a runtime crash. The terminal-only metric remains
794; the broader, explicitly attributed metric changes from 1,106 to 1,260.
These are generated variants, not independent real-world defects.

[Paired counts](juliet_callee_lifetime_ab/summary.json) |
[Per-case evidence](juliet_callee_lifetime_ab/cases.json).

## Debian: did the improvement transfer?

The 405 frozen alarm IDs comprise 354 true and 51 false. Source inspection
covers 405. In a separate pass, every defined function of each verified
sink translation unit is a hypothetical entry; it does not require a modeled
input API or claim reachability from the target executable's main.
Arithmetic and lifetime warnings are compared to the original sink file and
line. A generic `Free.` qualifier is not assumed to mean use-after-free.
No GT label, qualifier or hypothesized input is passed to the checker.

| Stage | Alarm IDs |
|---|---:|
| Source locations inspected | 405 |
| Independent checker run on containing unit | 402 (354 true, 48 false; 157 units) |
| Exact sink line had IR in those units | 366 |
| Exact sink line visited, shared unit budget | 316 |
| Exact sink line visited, including function-entry retry | 336 (301 true, 35 false) |
| Additional exact-line integer or lifetime warnings | 0 |

The independent pass used 16,000 states and 12 seconds per unit; 144/157
units had at least one search cut. For **all 50** IR-present, unvisited alarm
rows (25 units), the retry started at the corresponding function entries,
never at the marked instruction, with up to 40,000 states and 15 seconds per
entry. Twenty additional rows were visited; the other 30 remain unvisited.
Three rows have no containing unit in the named binary (`mlock`); the ledger
records them as out of executable scope, not as analyzer-proven negatives.
Of 11 alarms without a prior native operand search, eight received the new
unit check. This does not change the original operand-search count (394).

The previous [review ledger](debian405_caller_extents/review/summary.json)
therefore stands: exact value flow for 120/354 true and 6/51 false; value flow
or a compiler warning for 136/354 true and 6/51 false. Neither is proof of a
vulnerability. Of the previous tier-0 true alarms, the new pass visited the
sink line in 50 buffer-overflow and 43 integer-overflow rows, among others.
This is a cohort for checking size/range semantics separately from missed
locations or path budget; it does not establish that all 93 failures have the
same cause. No thresholds or ranking scores were changed.

Joining just those 50 visited tier-0 true buffer rows back to the independent
[write checker](debian405_caller_extents/alarms.json), its exact-line
assessments were: unresolved write length (27), unknown capacity (11), no
modeled write at that line (8), unsupported format (2), and the particular
write fit its capacity (2). The last two fits do not certify the whole alarm
as false. For the 43 analogous integer-overflow rows, the *original* flow
ledger reports bounded search without a match (20), missing direct endpoint
rule (12), and missing IR for at least one of the two endpoints (11). The
independent sink visit is compatible with an unmatched or absent source.

[Unit results](debian405_independent_unit_checks/summary.json) |
[Retry results](debian405_independent_function_retry/summary.json) |
[All 405 rows after retry](debian405_independent_function_retry/alarms.json).

Run from the LEESA directory with the native backend built; use new output paths:

```bash
env PYTHONPATH=. ../.venv/bin/python benchmarks/juliet_callee_uses.py build/lifetime-ab
env PYTHONPATH=. ../.venv/bin/python benchmarks/debian_unit_checks.py build/unit-pass
env PYTHONPATH=. ../.venv/bin/python benchmarks/debian_unit_checks.py build/function-retry --retry-missed-from build/unit-pass --budget 40000 --timeout 15
```
