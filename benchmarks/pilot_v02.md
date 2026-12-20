# Debian pilot: search order versus budget

Three previously selected Debian build targets, five labeled pairs (two positive,
three negative). Exact match requires the configured value flow between both
matching source file:line and sink file:line; visiting both individually is
not a match. Unlabeled flows are not scored. The programs, GT, entries and
rule lists were unchanged. This is a development pilot, not a held-out score.

| Start at main | Budget (states/depth/seconds) | vacation positive | newmail positive | hbpldecode negative pairs reported |
|---|---:|---:|---:|---:|
| DFS | 20k/512/60 | no | no | 0/3 |
| DFS | 60k/1024/90 | no | no | 0/3 |
| Coverage | 20k/512/60 | no | yes | 0/3 |
| Coverage | 60k/1024/90 | no | yes | 0/3 |
| Guided | 20k/512/60 | yes | yes | 0/3 |
| Guided | 60k/1024/90 | yes | yes | 0/3 |

The three hbpldecode negatives share a sink. Only the guided runs visited
both endpoints for all three from main. No main run exhausted its worklist;
non-detection is not proof of safety. Unknown external routines can propagate
values conservatively (including the formatting operation in vacation).
An exact match is evidence for a possible flow, not proof of an exploitable
bug or an independently confirmed label.

GT-informed diagnostic entries were run separately: guided wide also matched
both positives there. In particular, DFS from add_default_folder already
matches newmail after fixing variadic rule registration. Do not combine these
local runs with main as independent observations.

The `pilot_v02_{dfs,coverage,guided}_{standard,wide}.json` reports record
per-endpoint visits, matches, static site coverage, elapsed analysis time and
cuts for both entry policies. All six use the same variadic support and state
copy implementation. The original pilot is preserved in debian_pilot_results.json.

Reproduce after `make`, from LEESA, using a **new** filename:

```bash
python3 benchmarks/debian_pilot.py --db-include /tmp/leesa-vacation-headers/usr/include \
  --search guided --wide --output build/debian-guided-recheck.json
```

The include directory must contain db_185.h from the matching Berkeley DB
development package. Omit --wide for the smaller budget. Compilation produces
IR only; target executables, exploits and dynamic tests are not run.
