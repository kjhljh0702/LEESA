# Debian 405: coverage and search quality

All 405 existing GT IDs are retained (354 true, 51 false). This is a check
on known coordinates, not a blind whole-Debian vulnerability scan.

| Metric | Previous standard | Configured audio TU |
|---|---:|---:|
| Source pairs inspected | 405 | 405 |
| Native search ran on the module | 388 | 390 |
| Both lines emitted within the same target | 319 | 321 |
| Both lines visited by the native search | 266 | 268 |
| Exact source-to-sink value flow on GT true | 160 | 162 |
| Exact source-to-sink value flow on GT false | 6 | 6 |

For both rows of libmjpegutils the plain compiler receipt excluded the OSS
audio implementation. Debian's configure options and an actual system-header
probe restored it. A same-engine, same-budget two-arm replay reproduced the
old status without the header and the two exact matches with it. We verified
header inclusion from compiler depfiles; no benchmark source was edited.
The package-wide configure stops while emitting an unrelated missing Debian
makefile template. The successful config.status targets cover *this TU*, not
a complete build of the package.

There are 325 rows with both coordinates emitted somewhere, of which four
span separate programs. Of the 15 without a module-level value search,
seven lack a modeled input/output API combination, four span independent
executables, three are absent from the actual mlock executable, and one has
missing endpoint IR in the baseline module. A missing search or a missing
match is not a finding of safety. In all seven missing-API cases the
structural control did find an order between the coordinates. It is the
modeled source or sink that is missing, not evidence of value propagation.

The [405-row review queue](debian405_audio_configured/review_queue.tsv)
lists module search and source inspection independently. Of the 354 true
rows, 162 have an exact flow, 69 more have a source syntax warning only, and
123 have neither. Of the 51 false rows, the respective counts are 6, 12 and
33. None of these tiers establish an exploitable bug. The source checks use
the original files before preprocessing; 77 of the 193 files had a parser
error somewhere, not necessarily at the annotated line.
[Audio receipts and both arms](debian405_audio_configured/comparison.json) |
[Source audit](debian405_audio_configured/source/summary.json).

## Matched search controls

In the **pre-audio** ledger, 69 missed true rows had both coordinates visited
and both endpoint rules present. For 37 a direct-call, matched-return
structural query could order the coordinates but the bounded value search
did not observe them in order. For four more it observed the order without
the required value link. The remaining 28 had no such structural order in
this abstraction (24 reached from independent roots only; four from at
least one common root). This is not proof about all real callbacks, all
translation units or all concrete executions. All 166 then-exact true/false
control rows had structural order. [Full structural control](debian405_balanced_order_final/summary.json).

We reran all 154 IDs in seven selected packages, including 15 GT-false
controls, on identical bitcode in each arm. Group selection was exploratory,
but scheduling uses only the configured API roles, not GT IDs or labels.

| Arm | Exact true / 139 | Exact false / 15 | States across passes |
|---|---:|---:|---:|
| Standard | 63 | 0 | 7,950,497 |
| Wider state, depth and deterministic-loop budgets | 64 | 3 | 15,612,348 |
| Wider + ordered-root retry | 64 | 3 | 15,612,348 |

No arm timed out. Ordering narrowed the retry roots in five of the 53 module
groups, without changing these outcomes. The wider configuration is not the
new default. [Matched runs](debian_order_budget_pilot/summary.json).

## Juliet controls

On 2,880 paired CWE-134 cases, proving a full wide NUL in a local buffer
raised bad hits with a known cell at the annotated line from 1,566 to 1,876
(310 gained, none lost). Either-tier bad hits stayed at 2,146; good warnings
stayed at zero. This improved evidence precision, not detection coverage.
[Paired comparison](juliet_format_wide_zero_paired/summary.json).

Across all 581 CWE-758 cases, strict compilation produced the specific bare
return diagnostic at the bad annotation in two cases and no such warning on
good. Recompiling only those two with the diagnostic downgraded from error
to warning allowed separate good/bad IR checks. The resulting 64,123-case
ledger has 63,997 evaluated pairs, 102 bad-only cases, and 24 missing or
ambiguous source inputs. [Build and diagnostic counts](juliet_return_checked/summary.json).

## Replaying the Debian build comparison

From LEESA with the recorded source tree and SDK:

```sh
b=benchmarks
cfg=build/mjpeg-config-local  # use a new directory
bash "$b/configure_mjpeg.sh" ../debian_source_refetch_20260514/sources/mjpegtools-2.1.0+debian "$cfg" build/jammy-sdk/sysroot
python3 "$b/configured_package_tu.py" "$b/debian405_target_inventory" "$b/debian405_format_strings" "$b/audio-replay" "$cfg/lavtools" "$cfg/config.h" --package libmjpegutils-2.1-0
PYTHONPATH=build/source-parser ../.venv/bin/python "$b/source_inventory.py" "$b/audio-replay" --output "$b/audio-replay/source"
python3 "$b/review_queue.py" "$b/audio-replay/alarms.json" "$b/audio-replay/review_queue.tsv" --source-inventory "$b/audio-replay/source"
```
