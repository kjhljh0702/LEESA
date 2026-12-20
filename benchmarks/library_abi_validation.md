# Checking the library operand, not just the call name

## Juliet: the target ABI matters

The particular question here is whether input reached the **format argument**
at the annotated bad file and line (CWE-134), not whether it reached any
part of a formatted-output call. Any typed warning anywhere in the good
driver counts against that case. No target executable was run.

For all 480 manifest IDs with the Windows CRT sink token, both arms use the
same MinGW x86-64 headers, actual suite I/O support bitcode, backend, source
hash and 10,000-state budget per entry. Previously, 430 of these cases had
stayed on the Linux path because their native compilation happened to succeed.
We tested the entire named group on Windows, without selecting cases by
success. The new rule verifies the declaration, target, calling convention,
pointer widths, format position and the direct call. It also recognizes the
header's single-call `vsnprintf` wrapper **only** when all four parameters
are forwarded in order and its return value is returned unchanged.

| Fixed platform policy | Pairs | Bad typed hit, before | After | Good warned, before / after |
|---|---:|---:|---:|---:|
| Windows CRT cohort, Windows in both arms | 480 | 0 | 365 | 0 / 0 |
| Entire CWE-134 group, Windows CRT policy above, normal build policy for others | 2,880 | 1,949 | 2,314 | 0 / 0 |
| Entire CWE-134 group, legacy native-first policy in both arms | 2,880 | 2,146 | 2,157 | 0 / 0 |

The two full-group rows are alternative policies, not additive counts. Of
the 365 Windows hits, 309 have provenance on the specific memory cell; 56
only have a may-overlap hit at an uncertain offset. The good control does
not guarantee zero false positives on real software. Generic value flows on
these 480 cases are a different measurement: in the new run 394 bad cases
had such a flow at the annotated line, but 395 good cases also had a flow
somewhere, which illustrates why that number is not the typed result.
[All paired cases and hashes](juliet_format_crt_platform_paired/summary.json) |
[Native-first control](juliet_format_crt_paired/summary.json).

## Debian: checking coverage without inventing an endpoint

The optional `--dirent-inputs --libc-models` profile treats the first byte
of a directory entry name as external data, not the pointer, inode, file
type, or an entire directory record. It requires the Linux GNU x86-64 ABI,
an external typed readdir/readdir64 declaration and a compatible call.
The name offset is taken from the IR data layout, not from a benchmark
coordinate. Subsequent directory operations retire the borrowed storage
conservatively even if the stream is ambiguous; earlier copies can survive.
This is a limited success-path model, not a proof about every stream or byte.

Of 163 same-target module groups, four referenced the relevant symbols
(nine alarm IDs). Other groups cannot gain the rule; four cross-executable
IDs and three positions absent from the named executable retain their
original statuses. Replaying identical bitcode with/without the rule
raised the number of rows getting a native search from **390 to 392** and
both endpoints visited from **268 to 270**. The raw generic metric first
rose from 162 to 163 GT-true, with six GT-false in both arms. The extra
generic hit was on a formatted call with a constant format, not a confirmed
format-operand hit. Do not interpret that increase as a newly detected
vulnerability. [Matched directory-input control](debian405_dirent_abi/summary.json).

The separate `--immutable-formats --format-checks` switch prevents the
generic unknown-memory fallback from treating a verified immutable character
array as an influenced format operand. It does not classify other arguments
as formats and does not make writable buffers immutable.

On the same 405 IDs, 142 module groups (360 rows) were replayed for this
switch. Every one had identical state and cut counts in the two arms. **43**
previous generic matches disappeared, all GT-true, across 13 packages, with
Infer qualifier BufferOverflow for every one. None had a typed format
warning. The GT labels remain true: an input may affect the data being
printed without changing the format literal. The previous operand match
is not evidence for that other data flow or for a destination overrun.
These changes concern the **LEESA** metric, not previously published
Tracer or embedding AUC. [Controlled comparison](debian405_immutable_formats/summary.json).

### Why some native searches never started

The [five-row compiler inventory](debian405_dirent_abi/missing_api/rows.json)
uses exact debug coordinates from the three actual translation units. The
two NCAT rows call a project receiver that has only a declaration in the
endpoint module. Two RawTherapee rows instead call an already-defined C++
overload on an in-memory stream, not the libc FILE reader. The mailutils
source coordinate emits a calloc, not an external input primitive. Treating
all five alike or treating every function named like a reader as a new source
would change the meaning of the benchmark.

For NCAT both the original HTTP TU and the receiver implementation appear
in the target's own SRCS list. The two-object replay verifies that the receiver
symbol is undefined in the first arm and defined in the second. It does not
claim to build all of NCAT. In the linked arm the engine can visit both
annotated positions in order for both rows; neither caller coordinate becomes
a synthetic source of provenance.

| Debian 405 policy | Module searched | Both positions visited | Exact / GT true (354) | Exact / GT false (51) |
|---|---:|---:|---:|---:|
| Previous configured-audio baseline | 390 | 268 | 162 | 6 |
| Add directory name only (legacy format handling) | 392 | 270 | 163 | 6 |
| Also exclude immutable formats | 392 | 270 | 120 | 6 |
| Also link actual NCAT receiver | 394 | 272 | 120 | 6 |

The final 11 without a native module search consist of four independent
executables, three pairs absent from the named executable, three without
the API role combination and one missing IR coordinate. The source-only
pass still inspected 405; it is not a substitute for native value flow.
[Final 405-row review queue](debian405_ncat_abi/review_queue.tsv) |
[Partial target control](debian405_ncat_abi/summary.json).

### Replay

From LEESA, with the prepared SDK and corpus on disk. Use fresh output names:

```sh
python3 benchmarks/juliet_suite.py --cwe 134 --format-checks --string-models --link-suite-io \
  --workers 9 --windows-sdk build/juliet-windows-sdk --windows-case-token _w32_vsnprintf_ \
  --output benchmarks/wincrt-new
python3 benchmarks/dirent_replay.py benchmarks/debian405_format_strings \
  benchmarks/debian405_format_strings_configured benchmarks/debian405_target_inventory \
  benchmarks/debian405_audio_configured benchmarks/directory-new
python3 benchmarks/dirent_replay.py benchmarks/debian405_format_strings \
  benchmarks/debian405_format_strings_configured benchmarks/debian405_target_inventory \
  benchmarks/debian405_audio_configured benchmarks/literal-new --literal-control benchmarks/directory-new
python3 benchmarks/ncat_library_control.py benchmarks/debian405_format_strings \
  benchmarks/literal-new benchmarks/ncat-new
```
