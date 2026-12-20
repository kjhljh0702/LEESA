# LEESA

LEESA traces how values move through C and C++ programs without running them. It builds control-flow graphs from LLVM IR, follows values across calls and exports paths for inspection. Separate checkers examine conditions such as out-of-bounds writes and integer overflow. A path tells you where a value can travel. The checker explains what could go wrong there.

## How well does it work?

**LEESA finds most labeled flaws in synthetic Juliet cases, but confirms few real-package alarms under its strictest rule.** These are [recorded development results](benchmarks/leesa_alarm_report.md). Rules were refined on both datasets. The two tasks use different criteria.

| Evaluation | Recorded result | Interpretation |
|---|---:|---|
| Juliet, flaw-line detection | 54,914 / 64,123 (85.6%) | 54,863 paired detections and 51 bad-only detections |
| Juliet, missed or unscored | 9,209 | 8,892 missed, 291 unsupported, 26 unscored |
| Juliet, good sides | 0 must-tier warnings | Lower-confidence warnings are outside this count |
| Debian, path search | 362 / 405 (89.4%) | Known alarm endpoints guided the search |
| Debian, confirmed | 6 true, 0 false | Requires both flow and a matching must condition |
| Debian, confirmed or likely | 113 true, 3 false | 97.4% precision and 31.9% recall if both verdicts count as positive |

The Debian set contains 354 true and 51 false alarms. The combined rule leaves **241 true alarms** outside the review shortlist. Use it to prioritize inspection. A missing finding cannot establish safety. Branch limits, incomplete memory models and source revision differences can hide paths.

[Native vs Python](benchmarks/native_results.md) on one pinned CPU, newmail/main, 90,000 states each, gave median times of 6.01 s and 9.19 s respectively over three runs per engine. The 1.53× speedup applies to that workload.

## Quick start

Run from the repository root. The example exercises the flow engine. The [typed checker report](benchmarks/leesa_alarm_report.md) describes a separate evaluation pipeline. External corpora, generated ledgers, build products and machine-specific dependencies are excluded. Historical reports refer to some of those external files.

Required: Python 3.8+, make, clang/clang++ 10, LLVM 10 tools and development headers. The reference Python backend has no pip dependencies.

```bash
make test
python3 leesa.py analyze examples/main.cpp examples/helper.c \
  --config examples/config.json --output build/my-run --export-dot
```

For the compiled engine, install Cython (tested: 3.0.12) as a **build tool**
and use the development headers of the Python that will load the extension:

```bash
make test-native
python3 leesa.py analyze examples/main.cpp examples/helper.c --backend native --search corridor \
  --config examples/config.json --output build/native-example
```

`--backend native` never silently falls back to Python. Both engines use the
same transfer rules; the native extension compiles the search loop, uses a C++
priority queue and fast-paths concrete-address memory reads. States and graph
records still use Python containers. LLVM IR still crosses the frontend as JSON.
`--search corridor` biases root ordering using the direct call graph, without
pruning roots or reading GT. Defaults remain `python` and `guided` for compatibility.
See the [controlled Debian engine results](benchmarks/native_results.md) and
the [paired Debian build-coverage comparison](benchmarks/release_profiles.md).

Add `--write-checks` to `leesa.py analyze` to export `write_checks.json` for
C/C++ source inputs. This optional pass reports call-local write sizes and,
with GCC/g++ available, possible destination-overflow warnings. It does not
change CFGs or treat a compiler warning as a source-to-sink match.
[Debian 405 coverage, write checks and their limits](benchmarks/write_extent_results.md).
Build `build/size-bounds`, `build/call-extents` and `build/target-index` for the optional
direct string operand check. Its output identifies the actual input argument;
it does not say the destination is too small. See the [405-alarm coverage
breakdown and Juliet controls](benchmarks/direct_operand_results.md).

`--write-checks` also emits `call_extents.json`. To run that pass without
the GCC warning checks, use `--call-extents`. It keeps the actual arguments
of each direct call together across up to two calls in the supplied program,
and distinguishes storage capacity from actual string length.
[Paired Juliet and Debian extent results](benchmarks/call_extent_results.md).

For an independent integer-size check, build `build/allocation-width` and add
`--allocation-width` to `analyze`. It reports narrow arithmetic subsequently
widened for a libc allocation, separately from native value-flow alarms.
See [all 405 Debian IDs, review yield and ranking control](benchmarks/allocation_width_results.md).

With `make build/narrowing-checks`, `leesa.py analyze --narrowing-checks`
also writes `narrowing_checks.json` for C/C++ inputs. It reports a known
value lost in an implicit integer conversion, **not** a signed arithmetic
overflow verdict. [Paired Juliet results and Debian search stages](benchmarks/narrowing_results.md).

`--unsigned-wrap-checks` writes a separate `unsigned_wrap_checks.json`
for independently verified constant unsigned add/subtract/multiply wrap.
It does not flag every unsigned operation as a vulnerability. The optional
engine settings `switch_checks` and `constant_global_reads` (the latter
requires `integer_constants`) refine branch exploration separately.
[405-ID test, missed-flow breakdown and matched Juliet controls](benchmarks/control_precision_results.md).

`leesa.py analyze ... --write-payload-checks` records a separate
`write_payload.json`: for a supported literal `sprintf`/`snprintf` format,
which modeled source, if any, reached the first cell of each bare `%s`
argument. It neither treats the format as tainted nor asserts an overflow.
[New Debian flow evidence, bounded search controls and paired Juliet results](benchmarks/write_payload_results.md).

For stand-alone writes the Clang checker also looks back along a unique
reachable sequence of basic blocks for a proven string length, byte count,
or local destination capacity. Joins, unknown mutating calls, destructors and
the lookback budget can prevent a conclusion. Absence of a diagnostic does
not imply safety. The optional `cfg_string_length`, `cfg_strlen_count` and
`cfg_local_capacity` fields distinguish such facts from call-local facts.

## Inspect basic blocks and paths

`cfg_paths.py` works without a source/sink rule file. Give it C/C++, LLVM
bitcode/IR, or an existing `functions.json`. `functions` lists defined LLVM
linkage names; `blocks` lists each block's ID, instruction count, terminator,
incoming and outgoing blocks, and exact debug file/lines (not an inferred
line interval). The C++ example has three blocks in `inspect(int)`:

```bash
python3 cfg_paths.py functions examples/main.cpp examples/helper.c
python3 cfg_paths.py blocks examples/output/functions.json --function _Z7inspecti
python3 cfg_paths.py paths examples/main.cpp examples/helper.c --function _Z7inspecti \
  --from-line "$PWD/examples/main.cpp:5" --to-line "$PWD/examples/main.cpp:8"
python3 cfg_paths.py flow-blocks examples/output --alarm A00000
```

**Two different questions.** `paths` finds structural reachability *within one
function*. It returns a shortest block path and the forward/reverse reachable
subgraph (including cycles on possible walks). It also enumerates loop-free
block sequences, preserving successor order but merging duplicate destinations
in the sequence listing. `--max-paths` and `--max-steps` bound only enumeration:
the shortest path and subgraph are unaffected. Check `enumeration_complete` and
`stop_reason`; a CFG route does not prove branch feasibility, instruction order
within a block, or value propagation. Calls are not expanded in this view.
Line selectors require an exact debug path and exactly one matching block;
use `--from-block` / `--to-block` to disambiguate. IDs refer to one build.

`flow-blocks` instead projects an *already reported data-flow path* into block
visits, retaining call/return, call context, loop re-entry and the first/last
instruction event in each visit. It reads the existing enumeration without
rerunning analysis, discovering additional paths, or hiding the original
truncation and feasibility status.

Use a new or empty output directory. List all desired translation units from **one build target**, passing common include/define flags with repeated `--flag=-I...`. For real builds with distinct per-file flags, supply matching LLVM 10 bitcode files compiled with the project's own flags, debug locations and optimization disabled. LEESA does not guess build flags or read compilation databases. Default C++ ABI linkage names can be found with `llvm-nm-10` on bitcode. Exceptions are not fully modeled. Do not disable exceptions merely to get a successful report.

All function names in the config are exact LLVM linkage names. Entries must be definitions. Indices are **zero-based IR argument positions** (including ABI-generated arguments, not necessarily source argument positions). Configure:

| Section | Kind | Meaning |
|---|---|---|
| sources | return_value | fresh provenance on a configured call's return value |
| sources | parameter | fresh provenance on the parameter upon function entry |
| sources | pointee | external call writes source provenance to the argument's memory cell |
| sources | return_pointee | model the memory cell at the base of the returned buffer; not the pointer value or the full byte range |
| sources | variadic_pointees | possible writes to pointer-valued variadic actuals, starting at the first variadic position; no format or conversion-success proof |
| sinks | argument | inspect provenance of the actual argument value |
| sinks | pointee | inspect the cell addressed by the actual argument |

A pointer value and its contents are distinct. Do not use a pointer-return rule to mean all bytes reachable from the pointer. Source and sink calls without definitions are boundary models; they are not also passed through the unknown-call summary. On a variadic function, an argument or pointee rule can select an actual beyond the fixed formals. Calls without that position do not match that rule and are counted in the diagnostics. This does not interpret format strings or implement va_arg inside variadic function bodies. Byte ranges and category-specific library semantics need additional models.

## How it works

1. `frontend.py` compiles C/C++ to bitcode, links it and promotes eligible stack locals to SSA. `ir_dump.cpp` uses LLVM's IR APIs for instructions, operands, block successors, PHI predecessor labels, debug locations and direct calls. Branch controllers are calculated using the postdominator tree (successor-to-immediate-postdominator walk). Clang can remove unreachable source statements even at O0.
2. `engine.py` explores execution prefixes from the entries with a worklist. A state contains a call stack, SSA environments, abstract memory, condition facts and edge-visit counts. Each value carries producer events, source occurrences, possible addresses and a limited symbolic identity. The engine checks the selected sink operand's provenance, **not** just whether the CFG reaches a sink. It continues after a sink.
3. A call pushes a frame with bound actuals; a return writes only into that invocation's caller. PHIs select values from the actual predecessor's saved environment. Distinct branch states do not share mutable memory. Branches are pruned for literal outcomes and contradictions in tracked equality/inequality predicates over unchanged symbolic values. Other constraints are not solved. An observed propagation has **unknown concrete feasibility**.
4. `export.py` groups hits by static source site/role and sink site/argument. The occurrence graph takes the union of the **observed source-to-sink intervals**, preserving separate call contexts and prefixes. A second graph folds identical labelled suffixes bottom-up (site, invocation context, accepting flag, outgoing labelled successor classes). This compacts the output, not the search. Loops are cyclic in the static CFG but unfolded in the bounded occurrence graphs.
5. The backward slice walks producer, memory, control and call-context edges from the observed sink occurrences. It may include prerequisites **before** a source. A call that validates without modifying the value or controlling the sink can remain in the path space without appearing in the slice. Use both artifacts for subsequent labeling. A guard's name does not establish protection.

## Output schema v1

| Artifact | Interpretation |
|---|---|
| metadata.json, statistics.json | config, versions, timestamps, limits, cuts, approximations and counts |
| functions.json, cfg/F*.json | static function/block/instruction inventory; predecessors, successors, controllers, SSA operands and linked IR |
| callgraph.json | static callsites plus executed argument/formal bindings and producer occurrences |
| sources.json, sinks.json | source and sink occurrences encountered during exploration |
| alarms.json | candidate flow index, site, operand and artifact paths, **not confirmed bugs** |
| path_space/A*.json | execution occurrence nodes and NEXT/BRANCH/CALL/RETURN transitions |
| graphs/A*.json | compact path language for the explored intervals; start/accepting states, occurrence-to-class map |
| slices/A*.json | dependency edges from producer/controller to consumer; same occurrence IDs as path space |
| lifetime.json, arithmetic.json | optional abstract lifetime and no-wrap observations, separate from source/sink hits |
| enumerated_paths/A*.json | up to max-paths observed occurrence-ID lists; truncation flag and observed instance count |

A static instruction site is `[linkage_name, block_operand, zero_based_instruction_index]`. Resolve file/line/column against functions.json when debug metadata exists. IDs are build- and configuration-local, not portable identifiers. Context 0 is an entry; other IDs are the call event plus one. A node's parent is provenance in the exploration tree and can lie outside the exported interval; only the graph's edges are local transitions. Branch index 0 on a conditional LLVM br means true, 1 false; the destination records its originating condition operand. CFG and dependence edges have different meanings. DOT output accompanies the three per-flow graphs when requested.

## Precision and limits

- Default bounds (0.2): 1,024 executed instructions per prefix, 3 simultaneous frames of the same function, 64 total frames, 60,000 explored instructions across entries, and 90 seconds of exploration. The loop option limits **each directed CFG edge per invocation** to `1 + max-loop-unroll` visits; it is not a source-level loop trip count. A cut in any entry marks all reported alarms as partial. A cut with **zero alarms** is still visible in statistics. Timeout excludes compilation and export. No hard resident-memory bound; isolate resource-intensive jobs externally.
- Default `--search guided` uses reverse graph distances to the configured source operations, then to configured sink operations after a source was encountered on a prefix. It also penalizes repeated visits. The prepass uses direct calls, assumes calls can fall through and estimates returns using the prefix's actual caller stack. These are scheduling hints only: no guessed edge enters the path graph, an unreachable-looking suffix is not pruned, and no GT locations are supplied. `--search coverage` prioritizes less-visited instruction sites instead. Use `--search dfs --max-depth 512 --max-states 20000 --timeout 60` for the original search policy and bounds. Different orders can visit different parts of a program under a cut; a larger depth limit need not yield a superset at finite budget.
- `--max-paths` defaults to 32 per flow. Setting it to zero suppresses path lists, not graph discovery. Finished abstract exploration means the worklist drained without a recorded resource/control-flow cut. It never means all concrete flows were discovered or that an unreported location is safe.
- Memory cells use dynamic stack allocation or global symbol plus constant byte offset. Unknown offsets and unknown pointers may overlap multiple cells. Definite singleton writes replace a cell; other writes weakly join. Access widths, overlapping fields of different sizes, global initializers, heap lifetimes, partial copies, type punning and pointer arithmetic through integers are not fully modeled. Aliasing may both invent and miss dependencies.
- Indirect calls can resolve function addresses propagated through locals/arguments/stores. Incomplete target sets, virtual dispatch, function tables and separate libraries can hide callees. The configurable unresolved summary either stops that prefix (`stop`) or joins arguments and visible pointed-to cells into its result and weakly writes pointer arguments (`arguments_and_memory`). This is **not** a conservative model of all possible callbacks/global side effects.
- Scalar arithmetic tracks explicit operand provenance, not exact integer semantics. Unmodeled value instructions generally join operands. No SMT solver, full constraint system, implicit-flow taint, concurrency, inline assembly semantics, UB model or language-wide C++ guarantee. Switch successors may be spurious. Invoke follows the normal successor and records an unexplored exception edge; callbr and unsupported terminators cut the prefix. Non-local jumps, atomics, LLVM intrinsics, constructors and destructors require care. Libraries without bitcode are external; unvisited unsupported behavior does not necessarily generate a diagnostic.
- Capturing exponentially many distinct path states can exhaust bounds before the second branch is explored. Inspect cuts before comparing graphs or measuring recall. Conditions, uncertain edges and calls should not be treated as ground-truth sanitizer labels. A project-wide alarm-free scan would still require a policy for choosing entries and analysis criteria.

## Verification

Run `make test`. Tests compile real source fixtures and check path alternatives, multiple sources/sinks, calls/returns, cross-TU C/C++, pointers and overwrites, struct/array offsets, branch-only validation, unrelated instructions, recursion/loop/state limits, contradictions and unknown calls. The two-path fixture compares against a manually specified set of call sequences and checks that both survive an enumeration limit of one. Five independent branch decisions have 32 expected propagation instances.

The checked-in `examples/output/` is a 0.1 smoke benchmark: 2 defined functions, 4 CFG blocks, 13 explored instruction occurrences, one candidate flow, two paths, no cuts. Read metadata.json for the measured duration and tool versions. For the controlled Debian pilot comparing search order and limits, see [benchmarks/pilot_v02.md](benchmarks/pilot_v02.md).

For all 405 Debian rows, including build failures, the separate full-core-library control and an engine profile, see [Debian 405 audit](benchmarks/debian405.md).

For the subsequent build recovery, cross-translation-unit checks, bounded retry, and separate build-free source inspection, see [Debian 405 coverage review](benchmarks/debian405_coverage_review.md).

For the latest 405-row comparison, including both true and false GT rows,
compiler blockers, typed size evidence and the whole-application XSane control,
see [Debian 405 path review](benchmarks/debian405_path_review.md).

For the subsequent package repairs, paired exact-location checks and synthetic
bad/good controls, see [Debian and Juliet validation](benchmarks/paired_validation.md).

For the follow-up Debian 405 controls (bounded buffer reads, ordered path
evidence, search scheduling, and configured headers), the individual alarm
ledger, and the full cross-platform Juliet build accounting, see
[coverage and exact-flow results](benchmarks/platform_prefix_validation.md).

For the separate format-operand check, matched Juliet bad/good controls and
what the Debian measurements do (and do not) establish, see
[format-string validation](benchmarks/format_validation.md).

For the current 405-row review queue, the configured audio build, the
controlled wider-search trial, and Juliet wide-cell results, see
[coverage versus detection](benchmarks/order_and_width_validation.md).

For the directory-input and read-only format controls on Debian, and the
platform-matched Windows CRT test on Juliet, see
[library ABI validation](benchmarks/library_abi_validation.md).

For the 405-row evidence ranking, the rule-independent structural fallback
for unsearched alarms and paired Juliet write checks, see
[the write-extent and review-tier results](benchmarks/write_extent_results.md#all-405-evidence-tiers).

For exact source lines before and after preprocessing and LLVM register
promotion, the matched Juliet control, and first-release versus terminal
locations, see [endpoint stage validation](benchmarks/endpoint_stages.md).
`analyze --ir-form emitted` omits the additional mem2reg pass; it cannot
undo optimizations in supplied bitcode. The default remains `promoted`.

The optional `callee_lifetime_checks` (requires `lifetime_checks`) attributes
a callee's use of a released argument to the caller, separately from terminal
instruction warnings. See [paired Juliet results and the 405-row Debian transfer check](benchmarks/callee_lifetime_results.md)
for the difference between checking a file, visiting a line and detecting a defect.

For the independent buffer-write checker, see [return-length evidence in Debian and Juliet](benchmarks/returned_bounds.md).

Many Debian alarm coordinates do not fit the locally fetched source revision
(a later quilt patch or upstream release shifts the lines). Re-anchoring each
alarm from its own Infer trace, and labelled alternative scopes for the
alarms outside one executable, raise the alarms with a path search between
both endpoints from 289 to 362 of 405. Flow alone does not separate true from
false alarms. See [coordinate alignment and the per-alarm ledger](benchmarks/debian405_alignment_results.md).

Typed checkers add the vulnerable *condition* per CWE family (release kind,
null/uninitialised use, resource lifetime, integer conversion and bounds,
return-value and errno checks, unused values, statement facts, locks and signal
handlers, plus the buffer, injection and integer-overflow checkers). Each IR checker
also analyses two inlined views of the program (with a model of std::vector / list /
map). Across all 64,123 Juliet cases, 63,806 are scored by a typed checker and 54,914
(85.6%) are detected at the flaw line, with no must-tier warning on any good side. On Debian, condition evidence of the
alarm's own kind exists for 7 true and 0 false alarms, and potential-tier evidence for 168 true
and 15 false; every alarm gets a verdict and its evidence. The Infer-style reports (alarms
with trace, source, sink; sanitizer records for the checks that pass) are described in
[the alarm report](benchmarks/leesa_alarm_report.md).
`build/size-bounds --compare-return-bounds` emits both the old and new
assessments at each call in one parse, with no change to operand-flow ranking.
