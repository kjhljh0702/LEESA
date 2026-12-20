# Debian 405: inspecting an alarm versus detecting it

The source replay read the 405 distinct annotated source/sink pairs (193 files).
This is a development benchmark at known locations, not a blind scan of Debian.
The same 354 true and 51 false labels are used throughout. The all-sinks run
does not select translation units based on an alarm's qualifier or label.

| Evidence on the annotated coordinates | True (354) | False (51) |
|---|---:|---:|
| Existing exact interprocedural value flow | 120 | 6 |
| Additional possible destination-overflow warning on exact sink line | 16 | 0 |
| Either kind of evidence, for manual review | 136 | 6 |

All 16 additions are in the BufferOverflow group. They represent **7 distinct
file:line locations**, not 16 independent bugs. Within this group the old
flow signal covered 1/81 true and 2/14 false; the union covers 17/81 and
2/14. The flow model itself is unchanged. No type-specific warning means neither
safe nor definitively unreachable. Source reachability, an unsafe argument
and the absence of an effective guard are not established by a compiler warning.

* **405/405** source pairs inspected; in 363 both locations mapped to a function.
* **402/405** sink locations had a verified containing translation unit compiled
  with both Clang and GCC (157 units). Three locations are absent from the
  target executable. Header rows require an actual include; Clang overlays
  replayed for GCC require byte-identical Clang preprocessor output.
* **394/405** had a native value-flow search, not 402. The other 11 are 4
  across separate executables, 3 absent from the executable, 3 without an
  endpoint rule and 1 without an IR endpoint. Only 272 searches visited both
  locations. The new sink check does not connect different executables.
* The strict Clang checker found **zero definite excessive writes** on these
  exact lines. Of the 81 true buffer rows it lacked a write-length bound on
  44 and the destination capacity on 14; 7 had an unsupported format, 13 no
  modeled write at the start line, and 3 fit for that particular call only.
* The separate GCC signal uses only primary warnings for possible formatted
  writes or string operations, matched by exact file and line; notes, nearby
  lines and truncation warnings do not count.
  [GCC 9.4 warning semantics](https://gcc.gnu.org/onlinedocs/gcc-9.4.0/gcc/Warning-Options.html).
* A paired Juliet check of all 368 narrow-character `snprintf` cases in
  CWE121/122 compiled both variants. Neither checker flagged a bad annotation
  or warned on the good side. The positive side of this test fails as a
  detector: tracing runtime string length and allocation capacity across
  statements is still needed. This is not a result for the entire Juliet suite.

[Full per-alarm ledger](debian405_all_write_extents/gcc_verified/ledger.tsv) |
[Compiler summary](debian405_all_write_extents/gcc_verified/summary.json) |
[Clang assessments](debian405_all_write_extents/summary.json) |
[Source replay](debian405_write_extents/source_replay/summary.json) |
[Juliet paired control](juliet_write_extents/summary.json).

From LEESA, using the local source/configuration receipts and new output directories:

```bash
make build/size-bounds
python3 benchmarks/write_extent_audit.py --all-sinks build/all-sinks
python3 benchmarks/compiler_extent_review.py build/all-sinks build/all-sinks/gcc
python3 benchmarks/juliet_write_extents.py build/juliet-write-check
```

## Follow-up: local string facts along the CFG

The previous tables above are the call-local baseline. The new pass inspects at
most 32 blocks and 256 recorded statements before a stand-alone write. It stops
at ambiguous joins and effects it cannot model, and rejects narrowing or
wrapping count expressions. A mutable array initialized from a string literal,
or a proven nonzero fill followed by a matching terminator on a
defined prefix, can supply a string length. Local facts describe the write
conditional on reaching it with defined prior operations; they do not prove
that all prior writes were in bounds. A direct array assignment can supply
destination capacity; a recognized constant-size allocation also requires a
subsequent nonempty use of that pointer with no intervening invalidation.

Both policies inspected the same Clang calls, in one translation unit parse,
with identical case IDs and separate bad/good builds. Bad hits require a
compiler location that matches a manifest flaw; good warnings count anywhere
in the case's compiled source files.

| Juliet narrow-char family (CWE121/122) | Paired cases | Bad at annotation: call-local | Bad at annotation: CFG | Good cases warned: CFG |
|---|---:|---:|---:|---:|
| memcpy | 580 | 36 | 100 | 0 |
| memmove | 580 | 36 | 100 | 0 |
| snprintf | 368 | 0 | 56 | 0 |
| Total | 1,528 | 72 | 256 | 0 |

All 72 prior hits remained; 184 cases gained a hit, and 1,272 still had no
strict hit. These are generated case variants, not independent real bugs.
[Paired counts](juliet_cfg_write_families/summary.json) |
[Per-case control and treatment](juliet_cfg_write_families/cases.json).

On Debian, all 405 row IDs, coordinates, flow statuses, exact-line assessments
and GCC warnings matched the previous all-sinks run. All 157 eligible TUs
compiled again. No additional true or false alarm acquired evidence: the union
remains 136/354 true and 6/51 false. Of 44 true buffer rows with an unresolved
length (34 distinct sink lines), 22 contain an unresolved parameter or return
value (21 distinct sink lines). The remaining forms include locals, members
and arrays; a local variable can still have an interprocedural origin. This
breakdown describes the expression at the call, not its ultimate provenance.
[Clang results](debian405_cfg_write_families/summary.json) |
[Final per-alarm ledger](debian405_cfg_write_families/gcc/ledger.tsv).

```bash
python3 benchmarks/juliet_write_extents.py --api memcpy --api memmove --api snprintf build/paired-cfg-writes
python3 benchmarks/write_extent_audit.py --all-sinks build/cfg-debian-writes
python3 benchmarks/compiler_extent_review.py build/cfg-debian-writes build/cfg-debian-writes/gcc
```

## All 405 evidence tiers

The compiler checks run on each eligible TU before any join on the exact
sink line. A new same-TU caller pass keeps the actual arguments of each
direct internal call together. Its bounds apply to that call context only.
It recovered **no additional annotated warnings** on the 1,528 paired Juliet
cases (still 256 bad, 0 good) or on Debian. A separate GCC format-security
warning channel passed C and C++ positive/negative controls, but added no
exact-line warnings here. Neither change increased exact Debian flow hits.

We separately ranked the 405 existing alarms without using their labels or
qualifiers to assign scores. Tier 2 is an exact operand flow or a relevant
compiler warning at the sink; tier 1 is a syntax-only review lead on the
exact sink line, such as variable size arithmetic or a nonliteral format
operand. Tier 0 is everything else, including abstentions. The syntax rule
is not promoted for separate executables or sources absent from the target.
Scores are tied within each tier; GT is used only for evaluation.

| Reviewed through | Alarms reviewed | True / 354 | False / 51 | Precision |
|---|---:|---:|---:|---:|
| Flow or compiler evidence | 142 | 136 | 6 | 95.8% |
| Also include syntax-only leads | 223 | 205 | 18 | 91.9% |

ROC AUC on all 405 changes from 0.633267 (binary evidence score) to
0.646810 (three-tier score, half credit for ties). This changes review
order, not the truth of any alarm. The remaining 149 true rows include 78
integer-overflow and 58 buffer-overflow alarms. These are development-set
measurements, not performance on unseen programs or blind scans.

All 405 source pairs were inspected again; 402 sink rows compiled in their
target context. The native operand-flow ledger is reused (394 searched).
For the other 11, an independent replay with no endpoint rules used the
verified containing TU when both IR coordinates existed. One same-function
pair had connected blocks and two spanned different functions. These three
are **not** additional operand-flow hits. One row lacks an IR endpoint, four
span executables, and three belong to sources absent from the target binary.

[405-row tier ledger](debian405_caller_extents/review/ledger.tsv) |
[Metrics and residuals](debian405_caller_extents/review/summary.json) |
[11-row fallback](debian405_caller_extents/remaining_cfg.json) |
[Juliet paired results](juliet_caller_extents/summary.json).

After the all-sinks Clang and GCC commands above, using fresh output directories:

```bash
N=benchmarks/debian405_ncat_abi
D=build/cfg-debian-writes
env PYTHONPATH=build/source-parser ../.venv/bin/python benchmarks/source_inventory.py "$N" --output "$D/source"
env PYTHONPATH=. ../.venv/bin/python benchmarks/unsearched_cfg.py "$N" "$D/fallback.json" --current-sink-builds "$D"
python3 benchmarks/evidence_tiers.py "$N" "$D/gcc" "$D/source" "$D/review"
```
