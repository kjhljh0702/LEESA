# Debian 405: were the alarm coordinates on the code we analysed?

Every Debian alarm is an Infer trace: an input API call, intermediate steps
and a sink call, each with a file and a line. The local source trees were
fetched on 2026-05-14 with `apt-get source` from Ubuntu jammy. For many
packages that is a different Debian revision from the one the traces were
recorded on. One extra quilt patch is enough to shift every line below it.

**Finding.** Of the 109 alarms that the frozen run reported as *no IR at an
endpoint* (77) or *no endpoint rule* (32), most were not analyser failures.
Their recorded lines land on a brace, a comment, a blank line or an unrelated
statement in the local tree. `dcraw` is the clearest case: its six alarms name
`fread` and `malloc`/`calloc` lines that are exact in the tree *before* the
last Debian patch (`iowrap.diff`) and meaningless after it.

## Re-anchoring uses only the alarm's own trace

[`debian_realign.py`](debian_realign.py) reads the callee name of each trace
step (`fread`, `createVector`, `malloc`, ...) and the source text. It never
reads a label or an analysis result.

1. **Quilt state.** Per package, undo the last *k* applied patches from `.pc/`
   and keep the *k* at which most named steps sit on a line that calls their
   callee (ties: smallest *k*).
2. **Line offset.** Per file, take the single offset that puts most named steps
   on such a line (ties: smallest offset). A step still unmatched may move to
   the nearest such line within 20 lines.

Comments, string literals and preprocessor lines are blanked before matching.
An endpoint moves only if its callee is called on the new line. A recorded
line that already calls something else is treated as a possible project
wrapper and is left alone unless at least two steps of that file support the
offset. If one endpoint cannot be explained, neither endpoint is moved.

| Outcome for the 405 alarms | All | GT true | GT false |
|---|---:|---:|---:|
| Recorded lines fit the local tree | 276 | 242 | 34 |
| Re-anchored | 73 | 66 | 7 |
| Left alone, possible wrapper or no callee name | 27 | 20 | 7 |
| Not recoverable from the trace | 29 | 26 | 3 |

Patches undone: `dcraw` 1, `plib` 1, `sweed` 1, `w3m` 5. The 29 unrecovered
alarms are mostly `siril` (13): there the upstream sources themselves differ,
not just the patch set. `tome` (8) is counted here but already uses a prepared
coordinate-compatible tree in the reference run.
[Per-alarm alignment](debian405_realigned/alignment.json).

## Paired effect on the path search

The modules of the 73 re-anchored alarms (endpoint translation units, verified
build receipts, standard budget: 90,000 states, 120 s, one retry) were searched
**once**. The same hits were then scored against the frozen and the
re-anchored coordinates, so nothing but the coordinates differs.

| On the 73 re-anchored alarms | Frozen coordinates | Re-anchored |
|---|---:|---:|
| Path search ran between the two endpoints | 1 | 59 |
| Exact value flow, GT true | 0 | 31 |
| Exact value flow, GT false | 0 | 2 |

Of the 14 that still have no search: 4 are `dcraw` rows whose source is in a
sibling executable (handled below), 7 have no IR at one endpoint in this build
configuration and 3 have no endpoint rule.
[Summary](debian405_realigned/summary.json) | [Rows](debian405_realigned/rows.json).

## The alarms that never reached the operand search

Eleven alarms had no search at all in the frozen scope. Each now has one in a
named alternative scope ([`debian_residual_paths.py`](debian_residual_paths.py),
[`debian_lifetime_endpoints.py`](debian_lifetime_endpoints.py)). None of these
results is merged into the frozen-scope counts.

| Alarms | Why the frozen scope cannot contain the path | Alternative scope | Result |
|---|---|---|---|
| dcraw 0-3 | source in a sibling executable; coordinates one patch back | sink executable in that patch state; input call in the same-named function | flow to the sink for 3 (1 true, 2 false); 1 true bounded |
| mlock 0-2 | both lines are in the c-client library, not in `mlock` | generated c-client component | exact flow for all 3, **all GT false** |
| rawtherapee 0-1 | input is read by project functions that overload `fread`/`getc` | those definitions modelled as the readers they shadow | searched, no flow within budget |
| zangband-data 1 | source is conditional code the configured build omits | unit compiled with its two guard macros, linked with the sink unit | exact flow (GT true) |
| mailutils 0 | allocation -> free trace; not an input-to-sink flow | lifetime checker on the containing function | allocation (110), release (115), use after release (118) |

Four more alarms (`dia`) were searched after adding glib allocation sizes,
`v*printf` formats and `exec*` program names as endpoint rules
([`debian_extended_rules.py`](debian_extended_rules.py)); no flow within budget.

## All 405, one row each

[`unified_ledger.py`](unified_ledger.py) joins these results per alarm.
"Path search between the endpoints" is stricter than the earlier "module was
searched" (394): both lines must be in the IR, carry an endpoint rule, and the
search must have run.

| Per alarm | All 405 | GT true (354) | GT false (51) |
|---|---:|---:|---:|
| Module searched, frozen scope (earlier measure) | 394 | 348 | 46 |
| Path search between the endpoints, frozen coordinates | 289 | 256 | 33 |
| ... plus re-anchored coordinates | 347 | 311 | 36 |
| ... plus alternative scopes | **362** | **320** | **42** |
| No path search between the endpoints | 43 | 34 | 9 |
| Flow evidence, frozen coordinates (exact or string payload) | 153 | 147 | 6 |
| Flow evidence, all labelled scopes | **194** | **181** | **13** |

## What this does and does not establish

Coverage improved: 73 more alarms have a real search between their endpoints,
and 34 more true alarms have flow evidence (147 -> 181 of 354).

Discrimination did **not** improve from flow alone. Flow evidence on false
alarms rose from 6 to 13 of 51. The three `mlock` rows show why: input from
`getenv` does reach `sprintf`, but through `%.80s` into a 1,024-byte buffer.
The flow is real and the alarm is false. Separating true from false needs the
vulnerable condition (size, range, guard), not more flow.

Re-anchoring was designed after inspecting why these alarms failed, on the
same 405 alarms. It is a corpus correction, not a held-out result.

## Reproduce

From the LEESA directory, with fresh output directories:

```sh
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/debian_realign.py build/realigned --search --workers 8
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/debian_residual_paths.py build/residual
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/debian_lifetime_endpoints.py build/lifetime --alignment build/realigned/alignment.json
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/debian_extended_rules.py build/realigned build/extended
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/unified_ledger.py debian build/ledger \
  --realigned build/realigned --residual build/residual --lifetime build/lifetime --extended build/extended
```
