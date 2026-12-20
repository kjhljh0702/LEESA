# Format operand validation

The previous Debian metric asks whether **any modeled operand** at the GT
sink line depends on the GT source. Formatted *data* passed to a constant
format can meet this definition. It is not evidence of CWE-134.

With `"format_checks": true` in the LEESA analysis config, `format.json`
separately records the modeled source, sink, format argument number and
evidence tier. Only external formatted-output declarations of the expected
arity/variadic shape and actual pointer arguments are eligible. Local
lookalikes are not automatically treated as libc. The checker requires one
identifiable buffer and concrete offset at the sink. **Cell** means there is
input provenance on that offset; **offset_unknown** means an input write to
the same buffer at an unresolved offset may overlap. Neither means a defect
was reproduced. The checker does not assert that all characters, later format
specifiers, custom wrappers, unmodeled inputs, or indirect calls were checked.

An independently switchable `"string_models": true` (requires
`"libc_models": true`) models the first code unit for selected external
string copies, appends and length queries. It recognizes a directly addressed
read-only literal through LLVM global initialization, a narrow string known
empty at a concrete cell, and zero dynamic GEP indices. It does not infer
that one zero byte proves a wide NUL, or treat unknown append positions as
definite. The benchmark input profile also recognizes external `fgetws` and
`_wgetenv` declarations of compatible arity. The string experiment is a
combined change; individual improvements are not attributed to one function.

## Juliet

All **2,880** CWE-134 manifest IDs paired with both good and bad roots:
2,764 native builds and the same 116 cases retried with Windows headers in
each variant. Same source tree, per-case budget and annotations. The bad
metric requires the correct CWE **and file and line**. A good warning at
*any* inspected line counts against the paired case.

| Criterion | Format operands alone | Plus string summaries |
|---|---:|---:|
| Bad, concrete cell at annotated line | 1,300 | 1,566 |
| Bad, either evidence tier at annotated line | 1,490 | 2,146 |
| Good with a format warning, either tier | 201 | 0 |

At the case level, 656 gained an either-tier hit, none lost one. 580 of the
2,146 final either-tier cases had only uncertain-offset evidence; 734 had
neither. Neither run recovered a typed hit on the 116 Windows retries. Good
and bad results are from synthetic programs and are not a Debian precision
estimate. [2,880 paired rows](juliet_format_paired/cases.tsv) |
[Hashes and changes](juliet_format_paired/summary.json).

## Debian

All 405 original IDs were retained. For the endpoint-TU benchmark with the
same configured-header fallback as before, 386 had a module search, 318 had
both GT lines present in IR, and 265 had both visited. The standard generic
metric stayed **159/354 true, 6/51 false**, with no alarm changing exact
status. **None of the 20 GT-true FormatString rows** had provenance at the
specific format operand from the specific GT source. These are corpus
coordinate checks, not blind whole-program precision/recall or AUC.

An independent source parse of the annotated sink lines found a recognizable
format call with a nonliteral expression in 15 GT-true rows (8 ToME, 7
Zangband), a literal in one, another direct call in one, and no recognized
call starting on the line in three. The only previously generic-exact true
FormatString row had the literal. The one GT-false FormatString case also
had a nonliteral expression: that fact alone is not a positive. All source
forms are before macro expansion and do not establish external linkage.
[405-row comparison](debian405_format_strings_configured/paired.tsv) |
[Matched control](debian405_format_abi/paired.json).

### Whole-target structural control

For Zangband the build was configured in a private copy with its Debian
configure arguments. Its own host generator produced the eight Lua binding
sources from the release specifications; hashes are recorded. All 127
objects named in the executable link recipe were compiled to analysis
bitcode; `llvm-link` linked the objects. The game was not executed.
Unlike the two-endpoint module, this module has a common direct-call
ancestor for **all seven** GT-true format rows; for all seven, both endpoint
functions are directly or transitively reachable from main in the static
graph. This does not impose an execution order or transfer any data.
[Build receipts](debian_zangband_linked_format/builds.json) |
[Structural results for every Zangband GT row](debian_zangband_linked_format/structural.json).
The subsequent all-root value-flow search visited 90,000 instruction states,
and 90,000 more on its eligible-root retry (469 roots). It found **no ordered
prefix for any of the seven**. Across all 11 package alarms, the search
covered 11 rather than 10. It gained one true generic match and lost two
previous true matches whose two annotated lines were not both present in
this configuration's IR, for 1 true / 0 false exact versus 2 / 0 before.
The full-target build is therefore a separate control, not an improvement
folded into the 405 totals. [All 11 rows](debian_zangband_linked_format/alarms.json) |
[Search budget and cuts](debian_zangband_linked_format/worker.json).
The original ToME configure attempt stopped at Jansson. With the private
Focal SDK, its CMake configuration now completes; this is not a whole-ToME
analysis result.

A separate bounded-input, fixed-point structural query now observes **7/7**
ordered Zangband format-site pairs from main allowing normal, matched
call/return transitions. The bounded value exploration still gave **0/7**
source-to-format data witnesses. Calls through an unknown target, exceptions,
path constraints and memory effects limit interpretation. In the paired Juliet
control, the structural query found ordering on **2,390/2,880 bad** (at the
annotation) **and 2,390/2,880 good** (any site). All 2,146 bad value hits
had an ordered pair. Ordering alone demonstrably does not identify a bug.
[Zangband](debian_zangband_order/results.json) |
[Juliet control](juliet_format_order/results.json).

## Debian 405: build recovery and detector comparison

All 405 original IDs have both a source-level inspection and an explicit IR
location inspection; neither means all source lines emitted instructions or
all rows have an executable value-flow test. Comparing the configured baseline
to the [final row ledger](debian405_target_inventory/paired.tsv):

| Evidence | Before | After |
|---|---:|---:|
| Native value-flow search ran | 386 | 388 |
| Both annotated lines in the same module/target | 318 | 319 |
| Both locations visited in the search | 265 | 266 |
| Generic exact source-to-sink: GT true / 354 | 159 | 160 |
| Generic exact source-to-sink: GT false / 51 | 6 | 6 |
| Source syntax warning at GT sink: true / false | 120 / 13 | 123 / 14 |

The raw inventory has 323 pairs with both lines emitted somewhere; four of
these have endpoints in **different executables** and are not same-target
pairs. MiniDLNA was compiled against an actual generated configuration and
host-compatible libraries; its GT source line still lacked an IR instruction.
Linking all 81 C++ TUs of the plibssg library recovered a GT-true
IntOverflow row, including ordered active endpoints and data provenance at
the recorded sink. That is **not** a proof of numeric overflow. All reported
gains here are on the development corpus, not an independent test.

The 17 without a value-flow search consist of 7 without the modeled API
endpoint combination, 3 with missing endpoint IR, 4 from the independent
dcraw-family executables, and 3 whose GT positions are absent from the mlock
executable. The latter's link recipe contains only mlock.o; this does not
rule out those positions in the separate c-client library. For the 194 GT-true
rows without a generic exact match, the largest single category is both
locations visited without matching value provenance (69). They are not
automatically classified as infeasible.

The syntax warning adds explicit arithmetic in GLib allocation-size operands
and, in C, a bounded local assignment chain across simple statements. Calls,
branches and indirect writes block that local search. In the paired comparison
all four additional warnings came from GLib calls in one package (three true
and one false); there was no additional Debian hit from the local-chain rule.
These are lexical names before preprocessing, not resolved functions, and the
warnings are not added to the 160 native matches. [Source before](debian405_minidlna_abi/source_before/summary.json)
| [Source after](debian405_target_inventory/source/summary.json)
| [Paired changes](debian405_target_inventory/paired.json)
| [Package build receipts](debian405_target_inventory/builds.json)
| [MiniDLNA build recipe](configure_minidlna.sh).
