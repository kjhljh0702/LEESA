# Debian 405: bounded flow audit

All 405 unique (package, alarm index) keys and their labels were checked against
the input manifest. The general audit chooses translation units using the GT
endpoint **files**; this is a localization diagnostic, not blind package
detection. Generic function rules and the analyzer do not take GT lines or
labels as input. A match requires provenance from the same resolved file and
line at the source to the same resolved file and line at the sink. A match is
not proof of vulnerability. An unexamined row is not a true negative.

| Development run | Rows | Rows searched | Exact matches |
|---|---:|---:|---:|
| First full run | 405 | 98 | 40 |
| Corrected headers, source models and invoke handling | 405 | 101 | 50 |
| Plus configured libquicktime endpoint units | 405 | 142 | 76 |

The initial run admitted a nested tools/python/config.h in wily that was not
the project's build configuration. Its figures are historical, not a baseline
to use in a paper. In the final run 76/354 true rows and 0/51 false rows matched;
only 124 true and 18 false rows reached flow analysis. Of all 405, 236 had
compilation failures, 15 no unique direct including TU, and 8 a cross-tree
source mapping. Of the remaining 146, 4 had no runnable source/sink profile.
The final ledger assigns one primary status per row; an absent direct rule,
absent debug line or exhausted budget is not evidence of safety.

**Library-scope control:** compiled all 99 C translation units in the
configured libquicktime core library's declared source list. The all-functions
run started from a set of 1,197 defined functions and exhausted 90,000 states
with 0/41 exact matches; smaller endpoint-selected modules matched 26/41.
The larger program and entry set compete for the same budget. These results
are reported separately, not pooled. Plugins, optional features and the
original Debian builder environment are not replicated.

## Reproduce

From LEESA, with Clang/LLVM 10 and the local corpus present:

```sh
make test
sh benchmarks/configure_libquicktime.sh ../debian_source_refetch_20260514/sources/libquicktime-1.2.4 build/lqt-fresh
python3 benchmarks/debian_corpus.py --output build/audit-fresh --workers 6 \
  --libquicktime-build build/lqt-fresh --db-include /tmp/leesa-vacation-headers/usr/include
python3 benchmarks/profile_engine.py --output build/newmail-profile.json
```

Use new output directories. The optional vacation include directory needs the
real Berkeley DB compatibility header. Bubblewrap runs only the upstream
libquicktime configuration and toolchain probes with no network; the source
mount is read-only. No target package binaries, tests or crash inputs are run.
The corpus runner isolates compilation/analysis failures in subprocesses with
an address-space cap and a wall-clock deadline.

Final [summary](debian405_configured/summary.json), [alarm ledger](debian405_configured/alarms.json),
[compiler results](debian405_configured/builds.json), [module cuts](debian405_configured/modules.json),
[library control](debian405_configured/libquicktime_core.json) and
[newmail Python profile](newmail_engine_profile.json).
