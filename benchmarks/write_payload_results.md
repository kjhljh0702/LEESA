# Where the value went in a formatted write

A report about the *format string* and a report about the *data written
through a format* answer different questions. In the prior Debian ledger,
46 true alarms had both rules active in order on a path but no exact match
to the configured sink operand. 45 were labeled BufferOverflow. We added a
separate, opt-in observation of string data. It does not change the ordinary
rules, taint transfer, alarm list, scheduling or default rankings.

The frontend recognizes direct calls with the external narrow
`sprintf`/`snprintf` ABI and a NUL-terminated literal in internal, immutable
storage. Only text, `%%`, and bare `%s` are recognized; an unrecognized
directive rejects the whole call. Unused extra actuals are not fields. The
engine observes each field's first modeled cell only if the base and offset
are unique and known; wildcard memory and pointer-value taint do not count.
Known size zero or one for `snprintf` does not copy payload. A pair requires
the recorded source at the specified coordinate on the same explored prefix.
This is abstract value provenance, not an exact string length, guaranteed
write, feasible path, or proof of memory corruption.

## Debian 405

All 405 IDs were screened by compiling their sink code (157 target TUs for
402 IDs, c-client source component for three additional IDs, not the mlock
binary). 55 true IDs had an eligible call, **no false IDs did**. In the
sink TU alone, 41/55 had an executable native search and 33/55 had both a
search and emitted source coordinate. This is not a full linked-program
rerun on every package. The previous whole-cohort ordinary-flow reference
still has 394/405 IDs with a search.

| Measured on the 405 IDs | GT true (354) | GT false (51) |
|---|---:|---:|
| Existing exact flow to ordinary modeled sink | 120 | 6 |
| Source matched to a string payload cell | 28 | 0 |
| New against the ordinary-flow reference | 27 | 0 |
| Either kind of flow evidence | 147 | 6 |

All **27** newly connected IDs are in the prior 45 BufferOverflow misses
with active ordered endpoints. They span **nine packages and 18 distinct
sink coordinates**. One additional payload match is a FormatString-labeled
alarm already in the original 120; it is not a new format warning. In the
46-row true miss group, 40 had a supported literal, 33 had a local native
search, 30 reached the tagged source and field in order, 29 had at least one
resolved payload cell, 28 had a source in one, and 27 matched the designated
source. Counts are per alarm and cumulative by stage, not per distinct bug.

Of the 27, 17 were already review leads under other non-flow checks and
10 had no prior review signal under the existing tier policy. Comparing
the independent *line-level* write-size assessments, 22 had unresolved
length, four had unknown capacity, and one fit the modeled capacity. No
capacity violation was established by these 27 new connections.

For a development-only ranking control, keep existing review tiers and
place newly observed payload matches in the existing strong-evidence tier.
With half credit for ties over all 405 IDs, AUC changes **0.653789 to
0.671236**. This was designed after inspecting these misses, and no false
row even met the literal eligibility gate. Do not report this as held-out
performance, a validated classifier or independent evidence of specificity.

Doubling the state limit per pass from 90,000 to 180,000 (120 to 240 s)
changed no matched IDs. One ordinary non-match status changed from capped
to not capped. 156/157 named bitcode hashes initially agreed; we recompiled
the remaining unit once and checked both budgets on the exact same bitcode.
No worker timed out. As a separate scope control, we also rebuilt the
documented wily executable: all 92 object receipts matched, 75 were actually
linked. For its 11 IDs the same six had payload evidence in the local and
linked runs. With payload observation off versus on over identical linked
bitcode the ordinary search outcomes were unchanged.

[405-ID outcomes](debian405_literal_write_payload/rows.json) |
[Wider limits](debian405_literal_write_payload_wide/summary.json) |
[Paired-budget check](debian405_payload_budget_control/summary.json) |
[wily link control](wily_literal_write_payload_checked/summary.json) |
[Review tier control](debian405_payload_review/summary.json).

## Juliet control

Recompiled all 478 variant-01 C/C++ pairs from seven families on their
previously recorded host/Win64 platforms. Nine modules contained an eligible
call; four bad entries and nine good entries visited one. Five good entries,
all CWE-134, passed input-derived string data through a supported field;
no bad entry did. Keeping the format fixed while passing input as *data*
is compatible with safe formatting. All 478 pairs retained their prior
ordinary and typed outcomes (81 bad typed matches, one good typed warning).
[Per-pair results](juliet_literal_write_payload/cases.json).

## Reproduce

From LEESA, with the recorded source, SDK and native toolchain, use fresh
output directories. Review, budget verification and full-target control
read the named archived outputs above and verify their inputs.

```sh
env PYTHONPATH=. ../.venv/bin/python benchmarks/write_payload_replay.py build/payload-debian
env PYTHONPATH=. ../.venv/bin/python benchmarks/write_payload_replay.py build/payload-wide --wide
env PYTHONPATH=. ../.venv/bin/python benchmarks/write_payload_replay.py build/payload-juliet --juliet
env PYTHONPATH=. ../.venv/bin/python benchmarks/write_payload_replay.py build/payload-link --linked-wily
env PYTHONPATH=. ../.venv/bin/python benchmarks/write_payload_replay.py build/payload-budgets --verify-budgets
env PYTHONPATH=. ../.venv/bin/python benchmarks/write_payload_replay.py build/payload-tiers --review
```
