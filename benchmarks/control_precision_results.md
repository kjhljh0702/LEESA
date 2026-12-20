# Coverage is not detection

All runs are static: no target program or input was executed. Debian is a
development-set check against known alarm coordinates, not a blind scan of
every function in a package. GT labels are for counting outcomes, not for
deciding which arithmetic or branches are valid.

## What was actually checked on Debian?

* **405/405** distinct IDs had the constant unsigned-arithmetic pass run on
  their sink source: 402 in the 157 original target translation units, three
  in a separately built c-client source component. Its generated translation
  unit hash and flags matched the earlier coverage receipt. Those three
  locations are absent from the named mlock executable; this is not evidence
  of a flow in mlock. No qualifying constant-wrap site was found in either scope.
* **394/405** had native path exploration in the reference ledger. Of the
  eleven abstentions, four pairs span separate executables, three belong to
  the separate library, three have no applicable direct endpoint rule and
  one lacks an endpoint instruction. Never count these as safe.
* The following categories are mutually exclusive, one per alarm ID. An
  exact flow is propagation between the modeled operands at the two exact
  coordinates, not proof that an operation is unsafe. The label-by-stage
  counts come from the frozen native ledger, not a fresh full native run.

| Last observed stage | GT true | GT false |
|---|---:|---:|
| No native search | 6 | 5 |
| At least one location not visited | 101 | 21 |
| Both visited; source-before-sink order not observed on a path | 69 | 15 |
| Order observed; both endpoint rules not active on that path | 12 | 3 |
| Order and both rules observed; no matching value propagation | 46 | 1 |
| Exact value propagation | 120 | 6 |
| Total | 354 | 51 |

Among the 101 true rows missing a visit, 69 lack at least one coordinate in
the emitted IR (37 source only, 21 sink only, 11 both). Of the other 32,
23 have rules at both coordinates. Separately, the 46 true rows where both
rules were active but the modeled values did not match span 15 packages and
35 distinct sink coordinates. **45 are labeled BufferOverflow and one
IntOverflow.** This identifies a group for reviewing buffer argument and
memory propagation; it does not establish that any particular library model,
alias, or branch is wrong. The corresponding single false row is FormatString.

[All 405 row outcomes](debian405_unsigned_wrap_all/rows.json) |
[Compilation scope and stage totals](debian405_unsigned_wrap_all/summary.json) |
[Prior allocation-width review, including component preparation](allocation_width_results.md).

## Controlled changes

* **Switches.** Restrict successors using known LLVM value ranges or an
  explicit literal passed through a verified local direct call. Preserve
  successor indices and default edges when the remaining range requires them.
  Unknown selectors do not justify dropping a branch.
* **Immutable reads.** Use an internal integer initializer only when direct
  loads are non-volatile, the address does not escape, and the global is
  never written. Evaluate separately from switch pruning.
* **Unsigned arithmetic.** Inspect Clang instrumentation without executing
  it. Require an unconditional block chain from the function entry, known
  typed operands and an independently verified unsigned add/subtract/multiply
  that exceeds the type range. This is distinct from value loss on conversion.
  Intentional modular arithmetic is possible and caller reachability is not
  established.

The Debian exploration pilot included all same-file rows in eligible units
with a previously unvisited but emitted, modeled pair: **55 rows in 11 units
(44 true, 11 false)**. Within each experiment both arms used identical
bitcode and budgets. Switch pruning removed 262 alternatives at 90,000 states
per pass. At 180,000 states per pass the local-global policy used four reads.
All four arms visited both locations for 31/44 true and 2/11 false rows and
found exact flow for 2/44 and 0/11 respectively. No arm timed out. There
is no measured gain in Debian detection or ranking from these changes.
[Switch pilot](debian405_switch_pilot/summary.json) |
[Wider local-global pilot](debian405_readonly_integer_wide/summary.json).

On Juliet C/C++, variant 01, all **159** CWE-190/191 bad/good pairs were
compared to the prior native-plus-conversion criterion. For bad, a hit needs
the annotated line and matching overflow direction; for good, any typed
warning in case sources counts. Results are numbers of implementations, not
numbers of instructions:

| Paired outcome | Before | Including unsigned arithmetic |
|---|---:|---:|
| CWE-190 bad matched | 20 | 25 |
| CWE-191 bad matched | 16 | 19 |
| Good warned, both families | 2 | 2 |

All eight new bad hits were new against that union and none of the earlier
hits were lost. One good produced an unsigned-wrap warning and was already
counted by the earlier checks. [Per-case results](juliet_unsigned_wrap_01/rows.json).

On variant 07 of seven families (478 paired implementations, 10,000 states
per entry), immutable reads reduced explored states from 1,990,519 to
385,471 and entries capped by the state limit from 101 to 3. Typed outcomes
did not change (81 bad matched, one good warned). This is an 80.6% reduction
in *states*, not a wall-time claim. On variant 15 no switch was visited in
the measured exploration; the unchanged typed counts (101 bad, one good)
are not evidence for or against switch pruning on exercised switches.
[Variant 07](juliet_readonly_integer_07/summary.json) |
[Lower-budget control](juliet_readonly_integer_07_1k/summary.json) |
[Variant 15](juliet_switch_15/summary.json).

From LEESA, with the project native worker, Clang/LLVM, original source
trees, SDK and recorded build inputs available, use fresh output paths:

```sh
make build/narrowing-checks
env PYTHONPATH=. ../.venv/bin/python benchmarks/narrowing_audit.py debian build/deb-wrap --unsigned-wrap
env PYTHONPATH=. ../.venv/bin/python benchmarks/narrowing_audit.py juliet build/jul-wrap --unsigned-wrap
env PYTHONPATH=. ../.venv/bin/python benchmarks/switch_replay.py debian build/deb-switch
env PYTHONPATH=. ../.venv/bin/python benchmarks/switch_replay.py debian build/deb-global --local-globals --wide
env PYTHONPATH=. ../.venv/bin/python benchmarks/switch_replay.py juliet build/jul-global --local-globals
env PYTHONPATH=. ../.venv/bin/python benchmarks/switch_replay.py juliet build/jul-switch
```
