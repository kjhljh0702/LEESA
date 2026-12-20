# Debian 405: coverage versus flow evidence

All comparisons use the same 405 alarm identities, GT labels (354 true, 51
false), source revisions and source/sink lines. GT identifies which files
to evaluate; it does not add propagation rules or guide traversal inside
the module. Exact means that an operand at the annotated sink has provenance
from the annotated source on one explored path. It is neither proof that the
operation is unsafe nor a blind vulnerability detection rate.

| Measurement | Modules searched (alarms) | Both GT lines present in IR | Both visited | True exact | False exact |
|---|---:|---:|---:|---:|---:|
| [Previous standard run](debian405_checked/paired_by_qualifier.json) | 384 | 318 | 264 | 155 | 6 |
| [External input prefix, 8 bytes](debian405_input_prefix8/paired.json) | 384 | 318 | 264 | 158 | 6 |
| [Same prefix, wide search](debian405_input_prefix8_wide/paired.json) | 384 | 318 | 270 | 160 | 9 |
| [Standard budget, phase-fair retry](debian405_phase_fair/paired.json) | 384 | 318 | 265 | 159 | 6 |
| [Phase-fair plus two configured-header searches](debian405_configured_header_replay/paired.json) | 386 | 318 | 265 | 159 | 6 |

**Inputs:** With `--libc-models --input-prefix-bytes 8`, selected external
reads with a known size and concrete destination weakly mark up to eight byte
positions. Short reads are possible. Unknown lengths are not expanded; the
terminating slot of `fgets` is not attributed to input. At the same budgets
three previously unmatched true integer alarms in a single package gained
flows, with no exact matches lost. The [one-byte control](debian_libpano_prefix1_control/summary.json)
on that entire package did not recover them. This is not evidence of a
three-package or cross-CWE improvement.

**Search:** Standard uses 90,000 states, 120 seconds, depth 1,536 and ordinary
loop unroll 3; wide uses 160,000, 240 seconds, depth 2,400 and unroll 5.
Both allow a second bounded pass on eligible roots. Wider search added two
true and three false exact matches. Using `--root-retry --phase-retry` at the
standard budget rotates roots and favors post-input over pre-input prefixes
3:1 while both are available. Compared with ordinary retry it added one true
command flow and no false matches. These are separate measured alternatives,
not a union of the best results per alarm.

**Build coverage:** The headless gnuplot configured build compiled its actual
`src/term.c` object with clang-10, `-O0 -Xclang -disable-O0-optnone
-gline-tables-only -emit-llvm`. Its compiler depfile lists the terminal
driver through a transitive include. The out-of-tree configure stopped on a
missing BeOS Makefile template; the generated config.status successfully
produced config.h explicitly, and the generated src/Makefile built this TU.
This is not a verified build of the original Debian binary. Only the two
previously unassigned gnuplot rows were replayed; worker hashes and budgets
match the frozen 405 run. Neither row had both endpoint lines in the emitted IR.
[Compiler receipt](debian405_configured_header_replay/build_receipt.json) |
[Replay settings and counters](debian405_configured_header_replay/summary.json).

**Remaining 19 without native value-flow search:** 7 had no applicable
endpoint rule in their module, 4 were in separate executables, 4 were blocked
by two uncompilable TUs, 3 lacked endpoint IR, and 1 had ambiguous including
TUs. There is a separate build-free source inspection for all 405:
[final row-level ledger](debian405_configured_header_replay/paired.tsv).
Of 193 source files inspected, 77 contained parser errors somewhere in the
file. Source inspection does not substitute for path evidence.

**Where search misses:** In the standard eight-byte run,
[post-search prefix audit](debian405_parent_audit/paired.tsv) found 69 true
misses in which both modeled endpoints were individually visited. In 65 of
these, no explored prefix even had the two locations in the required order.
Of those 65, 40 were in different functions with a common direct-call ancestor
in the available module, 24 were in different functions without one, and
one had an intraprocedural block path. This latter group of 24 includes all
15 format-string cases in this subset. Direct-call topology omits indirect
calls and other build units: lack of such an ancestor is not proof of
infeasibility. See [structural replay](debian405_parent_audit/structural.json).
Blank ordered-prefix cells mean no audited search, not an audited negative.

## Juliet, counted once per manifest ID

[Full platform ledger](juliet_all_platforms/cases.tsv) |
[Summary, denominators and hashes](juliet_all_platforms/summary.json).
Of 64,123 cases, 63,995 had bad and good analyzed: 55,033 native, 8,932
using x86-64 Windows headers, and 30 using i686 Windows headers after
failed 64-bit builds. A further 102 had only a usable bad entry; these were
analyzed but never counted as pairs. Of the remaining 26, 24 reference
51 distinct filenames also absent from the original release ZIP. Two C++
cases still fail to compile. No target binary was run.

Compared with the native-only run, generic flow to a bad flaw line increased
from 3,035 to 3,089. Typed CWE-and-line matches on the paired cases stayed
at 714 integer and 794 lifetime. Good-side warnings in those cohorts stayed
at 41 integer and zero lifetime. A [paired 8,333-case control](juliet_suite_io/paired_cohorts.json)
linking the suite's real shared I/O unit also did not change the typed matches.
Improving compilability alone did not improve these typed checks.
