# Debian 405: what actually improved?

The unit is one previously labeled alarm, not an entire Debian program. There are
405 IDs (354 true, 51 false) across 78 packages. Native rules and search ordering
do not use the labels. The benchmark uses the annotated coordinates to select
translation units and evaluate hits. Exact means the modeled source value
reached the modeled sink operand at those two coordinates. It does **not**
mean that the sink is unsafe.

| Configuration | IDs | Native search ran on the module | Compile-blocked IDs | Exact on true | Exact on false |
|---|---:|---:|---:|---:|---:|
| Previous paired-header baseline | 405 | 294 | 99 | 128 | 7 |
| Repaired build, original state/time budget (90,000 / 120s) | 405 | 368 | 23 | **151** | **7** |
| Wider budget, same build inputs | 405 | 294 | 99 | 129 | 11 |
| Wider budget, restored SDK/configs, observe interval contradictions | 405 | 356 | 35 | 140 | 11 |
| Same, prune contradictory prefixes | 405 | 356 | 35 | 140 | 11 |
| Also restore gv, nickle and nmap build flags/headers | 405 | 370 | 19 | 152 | 11 |

The wider budget is 180,000 states, 240 seconds and 4 GiB per worker, with one
optional retry. All previously exact rows remained exact. The 24 additional
true matches came from gv (12), hugin-data (5), zangband-data (2), and
darktable, drawxtl, libquicktime2, xbuffy, xfig (1 each). All four additional
false matches came from grass-doc. Raising the budget alone explains just
one of the true gains and all four false gains. Repairing the build inputs
explains most of the improvement. Restoring nickle and nmap made both TUs
compile, but did not produce additional exact matches.

For this development set, use the repaired standard run as the first review
queue. It finds 151/354 (42.7%) true rows against 128/354 (36.2%) before;
both match 7/51 (13.7%) false rows. All 158 standard hits persist in the wide
run. The wide-only tier adds one true and four false rows. These measurements
do not establish the same tradeoff on new packages. The standard control
precedes the nickle/nmap-only supplement, which contributes zero exact matches.

## What got checked

* Build-free source analysis inspected 405/405 pairs across 193 files. Both
  locations map to lexical function definitions for 363 pairs: 101 in the
  same definition and 262 in different definitions. The other 42 have at
  least one unmapped location. There were no matches for the more specific
  adjacent-definition/argument check. None of these structural results are
  counted as LLVM detections.
* For 35 IDs, native exploration did not run: 19 compiler failures,
  4 pairs with separate executable entry points, 3 missing or ambiguous
  including units, 6 without a direct endpoint rule, and 3 without an
  IR endpoint. The 370 searched figure is module-level: some searched
  modules also have individual annotated lines with no emitted instruction
  or applicable rule.
* The remaining 202 true rows without an exact match comprise 91 bounded
  misses, 66 without an exact IR endpoint, 27 without an endpoint rule, 13
  compile failures, 3 missing/ambiguous including units and 2 separate
  executables. A miss is not a verdict of safety.
* Among non-exact rows, 69 true and 9 false have an independent syntax
  warning at the annotated sink. They are leads, not additional true or false
  source-to-sink matches. Neither adjacent-line substitution nor linking
  separate programs was used to turn a missing coordinate into a hit.

## Where false rows come from

The 11 false rows with exact flows are not 11 proven impossible paths. The
interval audit found a non-disproved witness for **every** one. Four true
rows had both a contradicted witness and a non-disproved one. Strict pruning
removed 20,552 contradictory branch transitions across both passes in the
full run but did not change which coordinate pairs were reached. This check
handles only same-SSA integer comparisons with literals; non-disproved does
not mean concretely executable.

| False rows | What the evidence supports |
|---|---|
| libplib1 #18, #19; opentyrian #0 | Clang types bound the allocation arithmetic **at this sink** to at most 393,210, 2,359,260 and 2,359,260 bytes respectively on this ABI. The arithmetic observation and a real value flow are compatible. |
| libplib1 #13, #14 | The sink consumes a previously computed table length. Its type at the allocation is insufficient to prove the earlier computation or the pre-allocation range. |
| rapmap #0; snap #0 | The former shrinks a word range; the latter uses matching allocation/copy size expressions. Safety also depends on the prior capacity and the earlier value. These are conditional explanations, not automatic exemptions. |
| grass-doc #8, #9, #10 | The reader checks a record count before allocation. Connecting that guard to later field reads requires facts about the same object and intervening callbacks; a post-allocation check is not an arithmetic bound. |
| grass-doc #7 | Different writer site. Do not borrow the reader's guard without establishing its caller/object invariant. |

Two **true** rows (gap-guava #0 and #1) also have bounded local allocation
arithmetic. Demoting all five locally bounded flows would put 150 true and
8 false rows in the first queue, and 2 true and 3 false in the second. This
is a review aid, not a justified suppression policy.

## XSane scope control

All 35 annotated pairs reached their individual locations in the deeper
endpoint experiment; only 1 had an exact value flow. Increasing to 350,000
states and depth 2,600 did not change that. Compiling all 17 objects declared
for the application raised common direct-call ancestry from 29/35 to 35/35;
the exact count stayed at 1/35. This rules out missing common ancestry as a
sufficient explanation, not all missing memory, call, or callback semantics.
This control is reported separately, not substituted into the full run.

## Artifacts

* [Review queue, all 405 IDs](debian405_final_review/review_queue.tsv),
  [paired ledger](debian405_final_review/alarms.tsv) and
  [stage counts](debian405_final_review/summary.json).
* [Compiler failures by ID and translation unit](debian405_final_review/compiler_blockers.json)
  and [build-independent source inventory](debian405_source_context/summary.json).
* [App-wide XSane control](debian405_xsane_caller_scope/summary.json),
  [local size arithmetic](debian405_final_size_full/alarms.json).

The paired ledger replaces **whole packages**, not favorable individual
alarms. It verifies GT hash, IDs, labels, source/sink coordinates, source
roots, inventory input hash and package completeness. Per-row run names
identify where each effective native result came from. These are development
measurements on known coordinates, not held-out vulnerability detection.

To regenerate the paired artifacts from the measured runs, from LEESA:

```sh
cd benchmarks
python3 compare_recovery.py debian405_verified_pairs debian405_wide_control4g \
  debian405_wide_audit4 debian405_wide_prune4 debian405_final_size_full review-new \
  --source-inventory debian405_source_context --standard debian405_repaired_standard \
  --replace-package debian405_gv_flags debian405_final_size_gv \
  --replace-package debian405_nickle_nmap debian405_final_size_nickle_nmap
python3 review_queue.py review-new/alarms.tsv review-new/review_queue.tsv
```
