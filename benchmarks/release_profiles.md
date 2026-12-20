# Debian 405: build coverage at fixed search budget

The comparison changes compilation inputs, not the search algorithm. It uses the
same 405 labeled alarms, endpoint files, native engine, corridor search, 90,000
states per module and 120-second worker timeout as the [prior run](native_results.md).
An exact flow is a modeled connection between both recorded endpoint locations.
It is neither proof of a vulnerability nor a whole-package discovery result.

## Measured result

| Metric | Previous SDK | Release profiles |
|---|---:|---:|
| Built endpoint translation units / 263 | 167 | 198 |
| Alarms blocked by compilation / 405 | 219 | 133 |
| Alarms reaching search / 405 | 159 | 244 |
| Exact flow on true GT / 354 | 93 | 107 |
| Exact flow on false GT / 51 | 2 | 2 |
| Separate libquicktime core control / 41 | 2 | 2 |

Of the 244 searched rows, 210 are true and 34 false. No previously searched
row or exact match was lost. The 41 individual core-control statuses remained
identical. Neither run had a worker error or timeout.

| Package | Compile-blocked rows recovered | Newly searched | New exact matches on true GT |
|---|---:|---:|---:|
| GRASS | 32 | 31 | 6 |
| R lpSolve | 7 | 7 | 7 |
| COIN-OR Cgl and Clp | 12 | 12 | 0 |
| XSane | 35 | 35 | 1 |

For XSane, 13 rows lack an endpoint in the emitted IR, and 21 have no matching
flow within the modeled search and budget. Treat neither status as a true
negative. Siril (25 rows), gv (12) and wily (11) are the largest remaining
compile blockers. Across all packages there are 45 rows without endpoint IR.

[Final summary](debian405_release_profiles/summary.json),
[paired changes](debian405_release_profiles/build_delta.json),
[405-row ledger](debian405_release_profiles/alarms.json),
[compile flags and failures](debian405_release_profiles/builds.json).

## Build inputs

- GRASS: `grass-dev=7.8.7-1` matches the source release and supplies generated
  headers absent from the unpacked source. Module-specific definitions come
  from the package makefiles. The R and COIN-OR profiles use dependency headers;
  local Clp and Cgl headers take precedence over the COIN-OR SDK.
- XSane 0.999: regenerate configure from the Debian-patched `configure.in`
  and configure out of tree with the real gettext tools. Use Clang's VFS
  overlay only for `include/config.h`: the source includes it via a relative
  path. Use the configured system gettext, not the stale source-side
  `intl/libintl.h`. The build has GIMP 2, JPEG and PNG support; TIFF and LCMS
  are off. This is **one configuration**, not a bit-identical Debian build.
- The 66 Jammy packages are a private compile SDK; the two Focal host packages
  supply the version of the gettext tools compatible with this host. The
  downloader verifies each archive against the signed release index before
  unpacking, without installing packages. XSane configuration runs with
  read-only input mounts and no network. No benchmark application is executed.

## Reproduce

From the LEESA directory on the original Focal/Clang 10 host, use fresh SDK,
configuration and result directories. The GL headers, Berkeley DB include
and configured libquicktime directory are the same inputs as the control run.

```sh
make test-native
python3 benchmarks/prepare_jammy_sdk.py build/jammy-sdk
python3 benchmarks/prepare_jammy_sdk.py --focal-gettext build/focal-gettext
sh benchmarks/configure_xsane.sh ../debian_source_refetch_20260514/sources/xsane-0.999 \
  build/jammy-sdk/sysroot build/new-xsane-config build/focal-gettext/sysroot
python3 benchmarks/debian_corpus.py --backend native --search corridor --workers 4 \
  --output build/new-release-profile-audit --db-include /tmp/leesa-vacation-headers/usr/include \
  --libquicktime-build build/debian-libquicktime-1.2.4 --sdk-include build/debian-gl-headers/sysroot/usr/include \
  --jammy-sdk build/jammy-sdk --xsane-config build/new-xsane-config/config.h
python3 benchmarks/compare_build_coverage.py benchmarks/debian405_sdk_corridor \
  build/new-release-profile-audit --output build/new-release-profile-audit/build_delta.json
```

The comparison rejects mismatched GT, endpoints, engine hashes, budgets or
interrupted workers. Build profiles are opt-in; keep build failures in the
denominator. The separate full-core libquicktime control is not added to the
main ledger.

## XSane image-library control

The source and engine are unchanged. A second XSane configuration links its
configure probes against the host's installed LCMS2/TIFF SONAMEs rather than
depending on dangling development symlinks in the private SDK. Both probes
must succeed; the optional profile verifies the generated feature definitions.
This tests the two features together, not each one's separate contribution.

The 13 previously missing XSane endpoints are all sink **lines**. With the old
flags, none of those coordinates mapped to a nonempty preprocessed line; with
the new flags all 13 did, and all 13 have an exact debug location in the IR.
Both endpoints satisfy the existing endpoint rules in every case. But the
endpoints of each pair belong to different functions. In nine rows both
endpoints were visited, not necessarily on the same prefix; in four only the
source was visited. All 13 changed from `no_endpoint_ir` to `bounded_no_match`.

Across 405 rows the missing-endpoint count falls from 45 to 32. The searched
count (244), exact true (107), exact false (2) and compile-blocked count (133)
do not change. Restoring IR is not recovering a data-flow path.

To reproduce, append `--host-image-libs` to the configure command above, use
fresh build/result directories and point `--xsane-config` at the new header.
Given the two result directories:

```bash
python3 benchmarks/endpoint_cfg_audit.py benchmarks/debian405_release_profiles \
  benchmarks/debian405_xsane_image --package xsane-common \
  --output benchmarks/debian405_xsane_image/endpoint_cfg.json
```

The audit replays flags from trusted local build receipts, not from downloaded
reports. It supports direct C translation units only and rejects groups that
were not analyzed together. [Paired statuses](debian405_xsane_image/build_delta.json),
[structural audit](debian405_xsane_image/endpoint_cfg.json),
[full ledger](debian405_xsane_image/alarms.json).
