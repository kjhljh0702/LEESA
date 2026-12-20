# Debian 405: coverage and evidence

The unit is one of the 405 existing GT alarms in 78 packages (354 true, 51
false). This is an endpoint-localization audit: GT selects files, not rules or
worklist priorities. An exact hit requires modeled propagation between both
annotated file:line coordinates. It does **not** prove that an operation is
unsafe; a false alarm may have real data flow and a valid bounds check.
An uncompiled or unvisited row is not negative evidence. This is a development
benchmark, not held-out performance on entire packages.

## Measured results

| Run | Rows with native search | Exact on 354 true rows | Exact on 51 false rows |
|---|---:|---:|---:|
| Previous XSane-image baseline | 244 | 107 | 2 |
| Recovered build environments and tome source, original flow policy | 286 | 122 | 3 |
| Also enable libc models and bounded retry, without paired headers | 287 | 124 | 5 |
| Verified paired headers and libc models, first pass only | 294 | 126 | 7 |
| Same inputs, union with retry | 294 | 128 | 7 |

All previous exact hits were retained. Newly matched true rows by package:
wily 8, nedit 5, libplib1 4, libquicktime2 2, crafty 1, libaudio2 1.
The newly matched false rows were libplib1 2, opentyrian 1, rapmap 1, snap 1.
The two retry-only matches were true libquicktime2 rows. The retry ran on
104 endpoint modules: a total of 8,980,059 extra states. It is opt-in.

Of 111 rows without native search, 99 failed to compile, four had distinct
executable entry points, three lacked an identifiable header translation unit,
and five lacked an IR endpoint or runnable API profile. The biggest remaining
compile blockers are siril (25), gv (12), and hugin-data (9). Of the
already searched true rows, 87 had no exact match before a search cut;
34 of these were in xsane-common. Do not interpret cuts as safe paths.

Build-free inspection ran for 405/405 using 193 files. Both exact locations
mapped to a function for 363 rows. In 21 of the other 42, at least one
endpoint was a blank line. 77 files had a parse error somewhere; this does
not mean that every matched location in them was erroneous.

| Highest kind of evidence on the annotated coordinates | True | False |
|---|---:|---:|
| Native exact source-to-sink match | 128 | 7 |
| No native match; syntax signal on sink line only | 70 | 10 |
| Neither | 156 | 34 |

The native hit fraction increased from 30.2% to 36.2% of true alarms, but
also from 3.9% to 13.7% of false alarms. These data do not establish better
true/false discrimination. The syntax-only rows are leads, not additional
native detections or proven vulnerabilities.

[Paired ledger: one row per alarm](debian405_verified_source/coverage.tsv) |
[Native summary](debian405_verified_pairs/summary.json) |
[Per-row native diagnostics](debian405_verified_pairs/alarms.json) |
[Source summary](debian405_verified_source/summary.json) |
[Compiler diagnostics](debian405_verified_pairs/builds.json)

## What changed

* Added real development headers and isolated project configurations. Never
  synthesize a configuration to suppress a compiler error. The source package
  candidate for the eight tome rows is Debian 2.4~0.git.2015.12.29-1.2:
  both files match the [Debian Sources file checksums](https://sources.debian.org/data/non-free/t/tome/2.4~0.git.2015.12.29-1.2.checksums).
  Old paths and labels remain in the input; the new paths and original paths
  appear side by side in the output. This is not proof of historical build identity.
* For header locations without a unique direct including translation unit,
  use the translation unit containing the other endpoint only when Clang's
  actual include trace confirms it. Modules with competing executable entry
  points are not treated as a single program.
* Optional libc models track the destination returned by fgets and the length
  used by LLVM memory intrinsics. For a bounded first search, the optional
  retry rotates among roots with direct-call reachability to both configured
  API roles. All first-pass matches are retained. A retry can use an additional
  90,000 states or 120 seconds per affected module. This is not an equal-cost
  scheduling comparison.
* Source inspection parses the complete endpoint files and separately records
  simple variable-size arithmetic and nonliteral format arguments on the exact
  sink line. It does not traverse a source-to-sink path or evaluate guards.
  When a location is inside a comment, blank, outside a function or affected
  by a parser error, the ledger reports that explicitly.

## Reproduce

Run from LEESA with the local source collection, LLVM 10, native backend and
the original audit's private SDK, libquicktime build, vacation headers and
XSane configuration available. Prepare missing extras once:

```sh
python3 benchmarks/prepare_jammy_sdk.py --header-pack build/jammy-extra
sh benchmarks/configure_optional.sh ../debian_source_refetch_20260514/sources build/optional-configs
python3 benchmarks/prepare_tome.py build/tome-2015
```

Use fresh output paths. The source parser uses its own Python environment;
install the versions in `benchmarks/source-requirements.txt` there.

```sh
python3 benchmarks/debian_corpus.py --backend native --workers 4 --search corridor \
  --output build/flow-review --libquicktime-build build/debian-libquicktime-1.2.4 \
  --db-include /tmp/leesa-vacation-headers/usr/include \
  --sdk-include build/debian-gl-headers/sysroot/usr/include --jammy-sdk build/jammy-sdk \
  --xsane-config build/xsane-host-image-libs/config.h --header-pack build/jammy-extra \
  --optional-configs build/optional-configs --tome-source build/tome-2015/source \
  --libc-models --root-retry --paired-headers
env PYTHONPATH=build/source-parser ../.venv/bin/python benchmarks/source_inventory.py \
  build/flow-review --output build/source-review
python3 benchmarks/coverage_ledger.py benchmarks/debian405_xsane_image \
  build/flow-review build/source-review build/coverage.tsv
```
