# LEESA native backend: controlled results

Offline static analysis only. Each of the 405 alarm identities is kept in the ledger,
including rows without a build. The main audit uses GT endpoint **files** to
select translation units. An exact flow matches both endpoint locations via
modeled data provenance; it does not establish that a vulnerability exists.

| Configuration (90k states per module) | Rows searched | Exact flow on true GT / 354 | Exact flow on false GT / 51 | Core library control / 41 |
|---|---:|---:|---:|---:|
| Python, guided, previous build | 142 | 76 | 0 | 0 |
| Native, guided, same build | 142 | 76 | 0 | 0 |
| Native, guided, GL SDK | 159 | 86 | 2 | 0 |
| Native, corridor, same GL SDK | 159 | 93 | 2 | 2 |

The first two ledgers, module state/cut inventories and library results are
identical. Adding the SDK gained 12 matched rows without losing any; changing
only the scheduler gained another 7 true rows without losing earlier matches.
The 159 searched rows include 139 true and 20 false alarms. **219 rows still
failed to compile.** Do not count unexamined false alarms as successful rejections.
The last column is a separate run with all 99 core libquicktime translation
units and 1,197 potential roots; do not add its results to the main ledger.
All library runs hit the state ceiling. This is a development corpus, not a
held-out performance estimate.

## Speed

[A/B measurements](debian_backends_ab.json) use the original build scope, guided
search and one pinned CPU. On newmail/main, three alternating runs per engine
gave median 9.19 s (Python) vs 6.01 s (native), **1.53x**. Each visited 90,000
states and produced the same SHA-256 over the evidence, dependency edges, hits,
bindings and diagnostics. The 830 hits are instances, not unique vulnerabilities.

Separately, the 63 precompiled modules representing 146 GT rows were offered
in filename order, for **120 seconds total per backend** (one trial per arm).
The end-to-end timed stage includes IR JSON loading and scoring, not source compilation;
finishing the current score after the cutoff took roughly another 0.13 s.
Python started 26 modules, visited 2,242,620 states and matched 26 true rows.
Native started 40, visited 3,339,168 states and matched 53 true rows, including
all 26 Python matches. Neither matched a false row in this timed prefix.
This measures throughput at that order and budget, not an intrinsic doubling of recall.

## Reproduce

Use the same source bundle, isolated libquicktime build and Berkeley DB include
described in [debian405.md](debian405.md). Build with `make test-native`.
For the SDK run, the optional external headers were extracted into a private
directory (no system install) from Ubuntu focal's libgl-dev, libglx-dev and
libglvnd-core-dev 1.3.2-1~ubuntu0.20.04.2, and libglu1-mesa-dev 9.0.1-1build1.
Their path is only added after a required external header is missing.

```bash
python3 benchmarks/compare_backends.py --output build/new-ab.json
python3 benchmarks/debian_corpus.py --backend native --search corridor \
  --workers 4 --output build/new-corridor --db-include /tmp/leesa-vacation-headers/usr/include \
  --libquicktime-build build/debian-libquicktime-1.2.4 --sdk-include build/debian-gl-headers/sysroot/usr/include
```

[Prior Python](debian405_configured/summary.json), [native parity](debian405_native/summary.json),
[SDK guided](debian405_sdk_guided/summary.json), [SDK corridor ledger](debian405_sdk_corridor/alarms.json),
[core control](debian405_sdk_corridor/libquicktime_core.json).
The earlier `debian405_native_gl` directory is an **invalid interrupted-version
comparison** with 43 worker-error rows; it is not used in this report.
The final SDK arms pin hashes and copies of worker code and binaries at launch
and return a failure status for incomplete workers.
