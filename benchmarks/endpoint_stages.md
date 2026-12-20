# Do the annotated endpoint lines survive compilation?

The input remains the full 405-ID Debian development ledger. The location
experiment selects **all 77** rows whose native status is `no_endpoint_ir`
(70 true, 7 false), not just the 63 true rows in the lowest review tier.
The unit below is a missing side of an alarm; one physical line may recur.
No neighboring lines, other executable, GT qualifier or runtime input are
substituted. These are source-mapping observations, not new detections.

| Observation at exact file:line | All missing endpoints | In lowest-tier true rows |
|---|---:|---:|
| File entered; no expanded token starts on the line | 37 | 30 |
| Only delimiter tokens; no instruction assigned the line | 29 | 27 |
| Other token present; no instruction assigned the line | 19 | 14 |
| Instruction in emitted IR; gone after mem2reg | 3 | 3 |
| Total occurrences (distinct physical positions) | 88 (58) | 74 (49) |

Recompiled 53 distinct TU/configurations; all succeeded. Every known-present
control endpoint reproduced (66/66). Token locations are physical macro
expansion locations in non-system files; LLVM locations are debug file:line,
excluding debug intrinsics. A token with no instruction location does not
prove that the surrounding code has no effect. Of the 30 lowest-tier missing
token lines, 21 were blank and 8 were comments in the source inventory.
The 14 non-delimiter positions are distinct and belong to 7 files.
Only one alarm had both IR coordinates before promotion. None of the three
recovered positions contained a call instruction, so disabling promotion
did not restore a modeled direct API endpoint. Flow and ranking ledgers were
not changed.

For 19 of 88 missing occurrences the source-side TU used earlier successful
build flags, not the sink audit's build receipt. The replay uses the current
source tree, not a claim about the exact historical source revision used to
produce an Infer report. It does not realign presumed filenames from
`#line` directives or import locations from another executable.

[Stage counts](debian405_endpoint_stages_final/summary.json) |
[Per-side evidence and build receipt selection](debian405_endpoint_stages_final/alarms.json) |
[Compiler settings](debian405_endpoint_stages_final/builds.json).

## Paired Juliet controls

The IR experiment selects every C/C++ variant 01 in CWE-78, 121, 134,
190, 191, 415 and 416. 418/478 cases built natively in both arms. All 60
joint failures lacked the Windows `process.h` header; all 60 were evaluated
under the real Win64 SDK in both arms. The case IDs, manifest annotations,
bad/good entries and 10,000-state budget are the same. No platform or
representation was chosen by which produced a hit.

| Cases (478 pairs) | Promoted (default) | Before promotion |
|---|---:|---:|
| Bad, typed diagnostic at exact annotated line | 81 | 64 |
| Good, any typed diagnostic in case sources | 1 | 1 |
| Bad, generic flow at annotated line | 75 | 75 |
| Good, generic flow in case sources | 55 | 55 |

Before promotion lost 16 format cases and one lifetime case, with no new
typed bad hits. Typed here covers lifetime, modeled arithmetic and format
cell checks; it is not a typed detector for every one of the seven families.
Generic flow is not a vulnerability verdict. [Paired results](juliet_01_ir_forms_paired/summary.json).

For a two-event lifetime violation, also keep both source coordinates. Only
an observed later release/use of the **same modeled allocation on the same
path** qualifies the first release as evidence. A first release is not by
itself a fault. Retain terminal file:line:CWE matches as the original metric;
count first-release-only matches separately. At 10,000 states:

| Juliet family | Bad/good pairs | Terminal match | First release only | Neither | Good warnings |
|---|---:|---:|---:|---:|---:|
| CWE-415 | 962 | 508 | 312 | 142 | 0 |
| CWE-416 | 459 | 286 | 0 | 173 | 0 |

Of the 315 unmatched bad cases, two had lifetime events at other locations.
The 312 first-release-only cases reflect attribution of already generated
events, not new alarms. [Per-case witnesses](juliet_lifetime_coordinates_v1/cases.json).

Changing only the per-entry state budget from 10,000 to 40,000 preserved
the category of **every one of the 1,421 pairs**, not just the totals.
Among the 315 unmatched bad cases in the wider run, 214 had no recorded
cut, 60 still reached the state limit, and 78 reached the edge-visit
limit (cut reasons overlap). This is not evidence that every path was
covered; it argues against a blanket state-budget increase for this cohort.
[Paired transition counts](juliet_lifetime_coordinates_40k_paired/summary.json).

## Reproduce

Run from LEESA using new output folders:

```bash
make -j2 build/size-bounds build/target-index
python3 benchmarks/location_stages.py benchmarks/debian405_ncat_abi benchmarks/debian405_caller_extents build/location-stages
env PYTHONPATH=. ../.venv/bin/python benchmarks/juliet_ir_forms.py build/juliet-ir-host
env PYTHONPATH=. ../.venv/bin/python benchmarks/juliet_ir_forms.py build/juliet-ir-paired --recover-from build/juliet-ir-host --windows-sdk build/juliet-windows-sdk
env PYTHONPATH=. ../.venv/bin/python benchmarks/juliet_lifetime_coordinates.py build/lifetime-10k
env PYTHONPATH=. ../.venv/bin/python benchmarks/juliet_lifetime_coordinates.py build/lifetime-40k --compare-to build/lifetime-10k --max-states 40000
```
