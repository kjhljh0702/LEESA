# Debian and Juliet: what was actually checked?

## Debian 405

Static, labeled-coordinate evaluation of 78 packages, 354 true and 51 false
alarms. The source inventory inspected all 405. The following stronger
criteria are different and must not be counted interchangeably:

| Configuration | Module searched | Both locations visited | True exact | False exact | Compile errors |
|---|---:|---:|---:|---:|---:|
| Early paired-header baseline | 294 | 226 | 128 | 7 | 99 |
| Repaired, standard budget | 368 | 262 | 151 | 7 | 23 |
| Wide budget with whole-package build repairs | 376 | 272 | 152 | 11 | 12 |
| Standard budget with integer constants | 369 | 255 | 149 | 4 | 22 |
| Recovered builds, constants, POSIX executable-name endpoints | **384** | **264** | **155** | **6** | **4** |

Visiting both locations does not imply visiting them on the same prefix.
Exact requires provenance from the annotated source at the annotated sink
operand, not just CFG reachability. It does not prove that the use was unsafe.
These are development measurements on the same labeled corpus, not blind
whole-package detection or an AUC evaluation.

The final wide build supplement restored all 9 endpoint translation units
in six previously compile-blocked packages: gettext, krb5, mailutils, sa-exim,
seaview and w3m. Six of their seven rows now have a module search; none has
a new exact flow. Package programs were not run. Generated build inputs and
their digests are recorded separately from the original sources.

In the historical wide run the 29 without a module search comprise 12 compile failures, four
pairs across different executables, three unresolved including translation
units, seven without applicable direct endpoint rules and three without
endpoint IR. Joining independent executables would not repair their coverage.
[All 405 paired rows](debian405_repair4_review/alarms.tsv) |
[Remaining compiler diagnostics](debian405_repair4_review/compiler_blockers.json).

The integer control keeps 149 true and four false matches from the standard
run and adds no exact matches. Of the five no longer exact, two are true and
three are false; all five become bounded no-match, not proven safe. The newer
build flags also recover seaview without an exact match. Raising the ordinary
loop bound from 3 to 12 on the four affected *whole packages* (24 alarms)
restores just one false exact match, not either lost true match.
[Paired types and changes](debian405_integer_control/paired_by_qualifier.json) |
[Loop control](debian405_integer_changed_packages_loop12/summary.json).

### Current 405-row comparison

The last row is one full run, not a union of individually best results.
It uses the same 90,000-state/120-second module search settings as the
repaired standard row, with a second bounded pass on eligible roots.
269/271 required compilation units built. Both endpoint locations exist in
LLVM for 318 alarms; 264 had both visited. Relative to the repaired standard
run six true matches were gained and two lost; two false matches were gained
and three lost. No qualification labels are supplied to the propagation
rules. The GT still determines the evaluation files, not a blind search.

| Reported type | GT true | Exact before | Exact now | Exact now on GT false |
|---|---:|---:|---:|---:|
| Integer overflow | 239 | 108 | 109 | 3 / 30 |
| Buffer overflow | 81 | 41 | 41 | 2 / 14 |
| Command injection | 10 | 1 | 4 | 1 / 4 |
| Format string | 20 | 1 | 1 | 0 / 1 |
| Free | 2 | 0 | 0 | no false examples |
| Integer underflow | 2 | 0 | 0 | 0 / 2 |

In the [single-change POSIX control](debian405_posix_control/paired_by_qualifier.json)
three additional true command flows and one additional false flow came from
recognizing the executable-name argument of external process APIs. It does
not treat the argument vector as a shell command. SANE and DVBStreamer
each gained one true exact match after build restoration. Dia gained four
module searches but no exact match.

All 405 have a build-free source inspection. 77 of 193 endpoint files
contain at least one parser error; a syntax signal alone is not counted as
a proven flow. Of 21 without a native search, seven lacked a direct endpoint
rule, four were across separate executables, four had compile errors
(MiniDLNA and UW IMAP), three lacked endpoint IR and three lacked a verified
including translation unit. Of the true alarms, **54 integer overflow and
15 format string** rows had both locations visited and both direct rules
present, without an exact flow. This identifies a better next control than
blindly increasing all budgets; it does not identify why each flow was missed.

The [independent structural replay](debian405_checked/unsearched_cfg.json)
accounts for all 21 without value-flow search. Ten had replayable modules:
five had an entry-reachable intraprocedural block route, two had both
locations in different functions, and three lacked one or both IR locations.
The other eleven lacked a usable joint module. Reachability within a block
does not establish instruction order, path feasibility or value propagation.
None of these ten are added to the 384 or to the exact-match totals.

[405-row source/IR/visit/exact comparison](debian405_checked/alarms.tsv) |
[Per-type reasons and changes](debian405_checked/paired_by_qualifier.json) |
[Run settings and artifact hashes](debian405_checked/summary.json) |
[Build diagnostics](debian405_checked/builds.json).

## Juliet

The manifest contains 64,123 C/C++ cases organized under 118 CWE IDs. The
harness emits LLVM IR and never runs test binaries. Each manifest case is
compiled from its listed translation units. Bad/good roots come from the
driver. Separate drivers are never silently combined into one executable.
Missing inputs, build failures, ambiguous wrappers and bounded searches are
retained. Flaw annotations are used for matching only after analysis.

Lifetime uses allocation identity, release and later release/access on the
same modeled path. It does not infer a bug from a function name, or suppose
that an unmodeled call used a pointer. The integer checker reports violations
of modeled LLVM no-wrap promises on known scalar values, not all C/C++
overflows. Neither checker recognizes all library implementations. Fixed
source coordinates and CWE must both match to count as a typed bad hit; a
good-side warning counts separately even if it occurs at another line.

| Lifetime cohort | Paired cases evaluated | Bad type and line match | Good with lifetime warning |
|---|---:|---:|---:|
| v1, basic lifetime | 1,418 / 1,421 | 794 | 20 |
| v2, constant branch folding | 1,421 / 1,421 | 640 | 0 |
| v3, larger budget on deterministic edges only | 1,421 / 1,421 | 794 | 0 |

All 154 lost v2 matches had an edge-visit cut. v3 recovers them, rather than
forcing an impossible early loop exit. v3 matches 508/962 double-free and
286/459 use-after-free cases. On the full integer cohorts, v3 matches
398/3,960 CWE-190 and 316/2,952 CWE-191 cases, with 82 and zero good-side
arithmetic warnings respectively. All 82 are from two square-guard families.
The shared support library is not linked in these runs. Generic flow at a
flaw location is kept separate from a typed diagnostic.

[v1](juliet_paired_v1/summary.json) | [v2](juliet_paired_v2/summary.json) |
[v3 cumulative results and per-CWE denominators](juliet_paired_v3/summary.json).

### Complete v4 manifest pass

[Results by CWE](juliet_paired_v4/summary.json): all **64,123** distinct
manifest cases were attempted; **55,033** had both bad and good entries
analyzed. Of the other 9,090, 8,998 failed to build, 68 did not have a
unique pair of driver entries, and 24 had missing or ambiguous source files.
Missing `windows.h` (3,547 cases) and `process.h` (2,862) are the two most
common first compiler diagnostics. Among analyzed cases, 8,260 bad and
10,454 good sides encountered a recorded search cut.

Detection and coverage have different denominators. Across the four fully
evaluated typed cohorts, v4 matched 398/3,960 integer overflow,
316/2,952 integer underflow, 508/962 double free and 286/459 use after free
at the labeled file, line and CWE. Compared to v3, the integer total
remained 714, while good arithmetic warnings fell from 82 to 41 after
modeling selected numeric library operations. The lifetime total stayed
794 with zero warnings on the good sides of that cohort. Across all 118
CWE groups, generic value flow reached an annotated bad line in 3,035
cases. This last count is not a typed detection count and must not be
added to the others.

From LEESA, resume v3 with its frozen harness; omit `--next` to process the
remaining manifest. The SQLite ledger commits finished groups. It rejects
different input hashes, analyzer builds and budgets.

```sh
python3 benchmarks/juliet_paired_v3/replay/benchmarks/juliet_suite.py \
  --suite ../JulietDB/C --output benchmarks/juliet_paired_v3 \
  --workers 10 --next 2400
```
