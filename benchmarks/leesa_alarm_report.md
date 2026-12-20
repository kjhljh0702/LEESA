# LEESA alarm report: every Juliet case, every Debian alarm

[`final_report.sh`](final_report.sh) builds four things from one set of checker result directories:

- the per-case Juliet ledger;
- the per-alarm Debian ledger;
- an Infer-style alarm report for each corpus ([`leesa_report.py`](leesa_report.py)).

The report is meant to be read like Infer's `report.json` / `report.txt`. Every alarm names:

- the exact claim (the checker's `CLAIMS` text) and its tier;
- where it is: file, line and procedure;
- its source and sink, when the claim has them;
- a bug trace built from the positions the checker recorded (calling context, producer, first release,
  allocation, input call, ...).

A check that the code passes because of a sanitizer is reported too, as a `sanitized` record. That covers
a guard bounding a value, a result compared with its failure value, a buffer cleared before release, a
compiler overflow check, exclusive file creation, a quoted path, an SHA-2 algorithm, and so on. The record
names the sanitizer and where it is, and never counts as a warning.

## Files

| File | Content |
|---|---|
| `juliet-report/report.json` | every must / potential alarm on both sides of every case, with trace, source, sink |
| `juliet-report/report.txt` | the same, as text (alarms of the case's own CWE; one entry per claim and line, with the number of other calling contexts / views that gave it) |
| `juliet-report/sanitized.json` | every sanitizer record (guard, check, clear, ...) with its position |
| `juliet-report/cases.json`, `cases.txt` | per manifest case: verdict, the alarms at the flaw line with their traces, and for the good side each sanitizer, the check it replaces (`instead of ...`) and where it is |
| `debian-report/report.json`, `report.txt` | per Infer alarm: Infer's own trace, LEESA's verdict, flow and condition evidence, sanitizers |
| `debian-report/evaluation.json` | verdict x ground-truth label (labels are joined only here) |
| `juliet-ledger/`, `debian-ledger/` | the per-case / per-alarm ledgers the reports are built from |

## How a finding becomes "must", "potential" or "sanitized"

- **must**: the claim holds on the analysed program under the assumptions in the checker's docstring.
  Examples: a witness value an input routine can produce passes every guard and wraps; a released
  pointer is the start of a stack object; the only writer of a LogonUser password copies a literal.
- **potential**: the claim depends on something the analysis cannot see, such as a value it cannot
  resolve, callers outside the unit, or the author's intent (a deliberate threshold, a one-line style).
- **sanitized**: the check was made and passes because of a named construct in the code.

## The inlined views

Juliet's flow variants pass the value through a C++ reference, a `void*`, an array slot, a struct field,
a global, a virtual call, a constructor / destructor pair or a container. Each IR checker analyses the
normal view of the program and two inlined views of it ([`leesa_inline.cpp`](../leesa_inline.cpp)), and
joins the findings: a must claim about any view is a claim about the program.

Both inlined views are built as follows:

1. Calls that name a defined function only indirectly become direct calls. This covers C1/D1
   constructor and destructor aliases, and calls of an unprototyped C declaration `void f();` whose
   argument and result types match.
2. Every defined function is inlined, then SROA and mem2reg run.
3. A call through a vtable pointer that a constant store just set is devirtualised.
4. Jump threading removes the merge of a helper's status phi (`if (!create(&lock)) exit(1);`).
5. A load is replaced by the value stored just before it, on a chain of unique predecessors, in two cases:
   - **A private global**: it has internal linkage, its address is only loaded, stored or freed, and no
     address-taken code writes it. An external routine cannot write it, so the walk may pass over such
     calls.
   - **A field of an identified local object** (an alloca, or the result of malloc, calloc or operator
     new): no call is given a pointer into it, and it has not escaped on a path to the load.

The two views differ in two ways. The first is devirtualised calls. `inlined` inlines the target, which lets constant
arguments fold into the callee (`(size_t)(short)-1` becomes `-1` and loses its signed origin).
`inlined_calls` calls the target without inlining it.

The second difference: `inlined_calls` also keeps the C++ standard library's own functions (`std::`,
`__gnu_cxx::`) as calls and applies a **container model**. A read of an element of a `std::vector`,
`std::list` or `std::map` object (`operator[]`, `at`, `front`, `back`) loads a value that was put into it.
The model walks back from the read on a chain of unique predecessors to the container's default constructor,
following copy constructors (a container passed by value) to their source.

The elements put in are:

- the value last stored to the `const T&` cell of each `push_back` / `insert`, or, when that cell is written
  by a call such as `fscanf`, the cell itself, provided nothing writes it between the first insertion and the
  read;
- each value stored through a map's `operator[]` result, with its constant key.

When every element is the same value, the index is below the element count (or the key was assigned, or
the list is not empty), no non-const method other than these is called on the container, and its address
reaches only calls, the load is that value.

Inlined instructions keep their source lines. A claim about an instruction of a support routine is also
reported at each inlined call site of it within the function, such as the case's call of
`stdThreadLockRelease`.

Properties of these views that were found and handled:

- **Merged locals.** The legacy inliner merges same-typed local arrays of different inlined callees.
  The tool passes `-disable-inlined-alloca-merging`.
- **Folded flaws.** Inlining with constant arguments simplifies undefined behaviour such as `x / 0` to
  `undef`. nullinit ignores `undef`-based kinds in the inlined views; the normal view keeps the flaw.
- **A field read through another address computation.** In an inlined view, a guard and a use can read
  the same field through different GEP instructions. A test of another read of the same cell (same base
  object and offset) whose branch edge dominates the use now counts as a possible guard.

## Juliet: 64,123 manifest cases

| Outcome | Cases |
|---|---:|
| Scored by a typed checker | 63,806 |
| ... bad detected at a flaw line, good side silent | **54,863** |
| ... bad-only cases detected | 51 |
| ... good side warned (must tier) | **0** |
| ... analysed, no must alarm at a flaw line | 8,892 |
| Analysed, no typed checker for the CWE | 291 |
| Not scored (missing / ambiguous files, Windows build errors) | 26 |

Detected in total: **54,914 of 64,123 (85.6%)**, with no must-tier warning on any good side.

The report holds 101,220 alarms (89,074 must, 12,146 potential) and 71,848 sanitizer records; 24,419 good sides name at least one sanitizer.

| Sanitizer kind (good sides) | Records |
|---|---:|
| `release_matches_origin` | 32,291 |
| `guarded` | 11,666 |
| `resource_accounted` | 7,736 |
| `null_checked` | 6,327 |
| `tainted_format` | 3,000 |
| `return_value_checked` | 2,432 |
| `tainted_format_env` | 730 |
| `strong_algorithm` | 576 |
| `credential_protected` | 402 |
| `exclusive_temp_file` | 160 |
| `quoted_command_line` | 128 |
| `errno_checked` | 64 |
| `bounded_input_read` | 32 |
| `rsa_with_oaep` | 32 |
| `path_buffer_max_path` | 32 |

| Checker(s) | CWEs | Detected / cases | Good warned |
|---|---|---:|---:|
| buffer | 121 122 124 126 127 | 12,320 / 16,438 | 0 |
| injection | 15 23 36 78 90 114 134 426 427 | 12,654 / 14,256 | 0 |
| intover | 190 191 | 6,493 / 6,912 | 0 |
| release | 590 761 762 | 6,685 / 6,820 | 0 |
| intconv | 194 195 197 369 681 | 3,784 / 4,086 | 0 |
| lifetime | 401 404 415 416 675 773 775 | 3,292 / 3,943 | 0 |
| nullinit | 457 476 588 665 690 758 843 | 2,858 / 3,190 | 0 |
| bounds | 400 606 617 789 | 2,247 / 2,466 | 0 |
| syntax | 242 247 272 284 325 327 328 338 377 390 396 397 398 459 ... | 1,745 / 1,890 | 0 |
| retcheck | 252 253 273 391 | 1,224 / 1,404 | 0 |
| secrets | 226 244 256 259 319 321 534 535 591 | 738 / 792 | 0 |
| bounds, buffer | 680 | 0 / 576 | 0 |
| misc | 123 364 367 469 475 479 511 526 562 666 667 674 832 835 | 495 / 515 | 0 |
| unused | 563 | 348 / 512 | 0 |
| (none) | 176 188 196 222 223 366 440 464 500 561 615 672 | 0 / 291 | 0 |
| misc, syntax | 570 571 | 31 / 32 | 0 |

## Debian: 405 GT alarms (354 true, 51 false)

| Per alarm | GT true | GT false |
|---|---:|---:|
| Path search ran between the two endpoints | 320 | 42 |
| Flow evidence (exact flow / string payload, all labelled scopes) | 181 | 13 |
| Typed flow: an input routine of the sink unit reaches the wrapping size arithmetic | 7 | 1 |
| Condition evidence, must (a kind that matches the alarm) | 7 | 0 |
| Condition evidence, potential only | 168 | 15 |
| Neither flow nor condition evidence | 172 | 38 |

| LEESA verdict | GT true | GT false | Meaning |
|---|---:|---:|---|
| `confirmed` | 6 | 0 | flow evidence and a must condition of the alarm's kind |
| `condition_only` | 1 | 0 | a must condition, no flow evidence |
| `likely` | 107 | 3 | flow (path search or typed) and a potential condition |
| `size_arithmetic_cannot_wrap` | 8 | 12 | every operation feeding the sink is bounded (guard, type, compiler check): sanitizer named |
| `copy_length_cannot_exceed` | 3 | 0 | the copy's length operand is at most what the destination has left: the call itself, or its guards, named |
| `flow_only` | 62 | 8 | flow evidence, condition not established |
| `condition_potential_only` | 61 | 12 | potential condition, no flow evidence |
| `searched_no_evidence` | 73 | 9 | path search ran, no flow or condition found |
| `not_searched` | 33 | 7 | no path search between the endpoints (reason recorded) |

(rendered by `benchmarks/render_results.py build/final-report`; inputs in `build/final-report/juliet-inputs.txt`, `debian-inputs.txt`)

## Kinds added in this round

| Kind (checker) | CWE | Claim, briefly |
|---|---|---|
| `errno_unchecked` (retcheck) | 391 | a strto* / math / wcstombs result is used and errno is never read after the call; constant arguments that cannot fail are not judged; math routines with non-constant arguments are potential |
| `allocation_size_wraps` (bounds) | 680 | the allocation size `count * elemsize` wraps for an admitted count (reported at the allocation and at the product) |
| `handler_object_freed` (misc) | 364 | free(G) while a registered signal handler dereferences G, with no signal-family call in between |
| `unlock_of_unheld_lock` (misc) | 832 | pthread_mutex_unlock of a mutex initialised in the function and not locked since |
| `lock_not_released` (misc) | 667 | a mutex the function initialised and locked is still held at a return, and no other code can reach it |
| `realloc_failure_leak` (lifetime) | 401 | realloc(p, n) whose result is NULL-tested while no use of p is reachable from the call: a failure loses p |
| `released_on_some_paths_only` (lifetime) | 401, 772, 775 | a path to a return releases nothing; every branch on it is constant-decided or tests a different rand() call (each can go either way independently) |
| `double_release` / `use_after_release` on some path (lifetime) | 415, 416 | after a release, such a path reaches a release / dereference whose operand is the instance on that path (phis resolved by the path's predecessors) |
| `uninitialized_on_some_path` (nullinit) | 457 | in the IR before mem2reg, a local is read on such a path with no store to it (mem2reg folds phi(undef, x) to x) |
| `input_index_write_exceeds` / `_write_precedes` / `_read_exceeds` / `_read_precedes` (index) | 121, 122 / 124 / 126 / 127 | a load or store at base + offset + index * size into a stack array, defined global or constant-size heap block; an input value admitted by every guard puts the access past the end / before the start (the range engine of intconv, with certain reachability) |
| `constant_string_copy_exceeds` (index) | 121, 122 | strcpy / wcscpy of a constant string into an object of one known size that cannot hold it and its terminator (e.g. a wide literal measured by `strlen`) |
| `never_released`, role `path_end` (lifetime) | 401, 772, 775 | the same leak claim, also placed at the jump out of the last statement of a path into the return (a `break` out of a loop or arm) |

The index checker (typed_index.py, build/typed-index) is a clone of the intconv engine with one added section.
It scores CWE 121, 122, 124, 126 and 127 alongside the buffer checker: a case counts as detected when either
checker makes a must claim at its flaw line.

The buffer (extent) checker gained three stages this round, each checked by an independent verifier before
the next one started:

- string contents;
- values kept in memory cells;
- constant and input-derived indexes (`access_write_exceeds`, `access_read_exceeds`, ..., with an input-derived
  index in the potential tier).

Sanitizer records were added for `errno_checked` (errno is read after the call) and `copy_length_bounded`
(Debian sink: the length operand of the copy is at most what the destination has left).

## Soundness corrections made in this round

- **Range engine (intconv, bounds, index): certain reachability for must.** A must claim of this engine said "a
  value the input can produce, admitted by every guard that dominates the operation". Four shapes broke it, and
  each was a must claim on a correct program:
  - tests on every path, in separate blocks (neither dominates the use);
  - a test of a derived value (`if (d - 5 == -5) return;`);
  - a validating helper, or one that exits;
  - a flag correlated with where the value came from (`if (c) d = get(); ... if (!c) use(100 / d);`).

  Must now also needs certain reachability (typed_range_cr.inc). The witness is recomputed from the input
  routines alone, and every execution that runs them must reach the operation with their value. Two
  independent proofs are tried:
  - **Static.** Every branch on the way either leads to the operation on all outcomes, or is decided by the
    value's own guard, by constants, by a fresh rand() test, by an allocation's success or by the scanf
    routine's result. On the way there are no foreign merges, overwrites or calls that do not return.
  - **Witness-directed walk.** The routine's result is recovered from the witness, and the way is executed with
    it. Branches on known values follow their outcome. Any other branch forks, and every fork must reach the
    operation with the witness.

  Otherwise the record is tier potential, with `not_established` naming what was missing. Routines outside the
  module (and the C++ standard library kept as calls) are assumed to return, as in LEESA's other must claims.
  Defined callees are checked.
- **`strlen` of a constant counted elements.** `constant_of` measured `strlen((char *)L"AAA")` as 3. It now
  scans the bytes in the routine's own unit, which gives 1.
- **A test that cannot come before the use** (another read of the same cell, tested in an arm that cannot reach
  the use) no longer blocks the claim. Before, the good sink of flow 12 hid the bad one.

- **Injection: three classes of must claims on correct code removed.** An independent verifier found must
  claims on correct programs:
  - unsigned comparisons were missing from the contradiction rule;
  - a mode flag kept in memory (global, out-parameter, struct field) did not rule out the use;
  - loop-carried state separating input and use was ignored.

  The repairs:
  - each comparison is recorded in an unsigned domain too;
  - each input gets a label view of memory;
  - loop-carried uses are downgraded.

  Juliet injection must detections fell from 14,064 to 12,634; no good side is warned before or after.
- **`relative_command` (CWE 426).** Must only on a Windows target, where the current directory is searched
  first (as for `relative_library`), and only when the program never changes its own environment. On POSIX
  only the inherited PATH is searched, and whether its invoker controls it is not established: potential.

- **"Guarded" means decided.** intconv / bounds recorded a `guarded` sanitizer whenever no witness was
  found under a guard. It now records it only when the guarded range itself, taken as fully attainable,
  admits no failing value. Before, a wrapping product (CWE789 wchar_t: `data * 4`) was named "sanitized".
- **Null tests on another branch.** A comparison of the API result with null on a branch that can neither reach
  the dereference nor be reached from it was counted as a check, and named as the `null_checked` sanitizer of
  that dereference. It now guards nothing; a test that can reach the dereference without dominating it still
  blocks the claim.
- **Implicit declarations.** A null-returning routine called through C's implicit `int` declaration
  (`_wfopen` on Linux) is still identified: its 0 converted to a pointer is the null pointer.
- **glibc's C99 names.** `__isoc99_swscanf` / `__isoc99_fwscanf` / `__isoc99_wscanf` are the scanf family.
- **Scaled allocation sizes.** `x * c`, `x << k` and the compiler-checked `new T[x]` are judged on `x`. The
  witness is a non-wrapping product of at least 2^24.
- **Comparisons after the use.** A comparison with a non-constant guards a use only if one of its branch
  edges dominates the use. Before, a later loop over the allocated elements blocked every claim at the
  allocation.

- **A Debian unit is not a whole program.** "Defines `main`" no longer means that every writer of an
  external global is visible (`LEESA_OPEN_PROGRAM`).
- **Aggregates.** An instance stored into an aggregate (`insertvalue`, a struct returned by value) escapes.
  The lifetime checker had claimed leaks for libsvm's `decision_function.alpha`.
- **Folded constants.** Const-qualified locals and globals are not judged "unused": clang folds their reads.
- **Configured blocks and macro semicolons.** Empty blocks that hold a preprocessor directive are not
  "empty". The `;` after a macro call that already ends its statement is not an empty statement.
- **Crashes are errors.** A tool that produces no output is an analysis error, never "no findings". An
  AST tool had silently crashed on C++ operator names.
- **Merged locals and folded flaws** in the inlined view (above).

## Limits

- **Values in STL containers.** Flow variants 72-74 pass the value through `std::vector`, `std::list` or
  `std::map`. The container model covers the value forms above. It needs one value stored into the container's
  `const T&` cell. When that local holds different values on different paths (an input, or the initial -1 when
  `recv` fails), the element is not resolved. A value kept in the container for later (CWE 401 leaks, whose
  instance stays referenced by the container) is not followed further either.
- **CWE 680 on LP64.** The flaw line is the element write in the loop. On x86-64, `data * sizeof(int)`
  either does not wrap, or wraps to at least 2^64 - 2^33 bytes, so malloc fails and the case exits. The
  write therefore cannot pass the buffer on this target, and LEESA does not claim it.
  `allocation_size_wraps` is reported at the allocation as a must fact (430 bad sides), off the
  annotated line.
- **Injection must tier, open verification finding.** An independent verifier of the repaired injection checker
  found no must claim on a Juliet good side, and confirmed all 7 Debian must claims in the source. It still found
  must claims on adversarial correct programs, in shapes the repair did not cover:
  - a flag in memory taking several constant values;
  - a function's return value, or an out-parameter plus an error return, telling where the input came from;
  - a test across a by-value parameter or through a getter;
  - some loop shapes.

  These shapes were already present before the repair, and a further repair round is under way. Until it is
  verified, read the injection checker's must tier as sound for the shapes listed in its CLAIMS, not in general.
- **Buffer claims on statically dead code.** The index stage's verifier found must claims on code whose guard
  the constant folding cannot decide: a pointer difference or comparison, a loop-counted length, `strlen` of a
  local literal, a bound on `read()`'s result. Such a claim holds if the site executes. The verifier judged
  this a precision limit, not a blocking defect.
- **CWE 391 strtol on LP64.** `strtol("0xfffffffff")` fits in a 64-bit long, so the call cannot fail and
  is not judged.
- **CWE 665 location.** The flaw is annotated at the comment where the initialisation is missing. LEESA's
  must claim is at the `strcat` that reads the never-written buffer.
- **Wide-character cases built for Linux are not vulnerable as built.** The recorded build platform of these cases
  is native Linux, where `wchar_t` is 4 bytes and some Juliet wide-character variants do not do what their names
  say:
  - **Injection (1,240 bad sides).** CWE 78, 23 and 427 `wchar_t` variants pass a wide buffer to a narrow API
    (`system`, `ifstream::open`, `putenv`). The API reads up to the first zero byte, the first character of the
    constant prefix, so no input byte reaches it. LEESA reports `*_widthmismatch` as potential with that reason.
  - **Buffer (176 cases).** CWE 121/122 CWE805/806 `wchar_t` snprintf variants call `swprintf(dst, 100, L"%s",
    src)`. In glibc's wide printf, `%s` reads a narrow string, so one wide character is written.

  On Windows (`_wsystem`, `_snwprintf`) these would be real. The platform comes from the recorded build table,
  which LEESA does not change.
- **Constant unsigned wraps are potential by design.** CWE 190 `unsigned_int_max_*` (213 cases) wraps UINT_MAX + 1
  with constant operands. The wrap is a fact, but it is defined in C, and in the Debian control every such wrap
  was intended modular arithmetic. `unsigned_wrap_const` therefore never claims a defect.
- **Leaks the lifetime checker does not claim.**
  - CWE 401 flow 15: clang folds `switch(7)` even at -O0, so the arm annotated "no deallocation" has no
    instruction. The leak is claimed at the allocation and at the closing brace.
  - Flows 45 and 68: the pointer stays in a static global, which still references it at exit.
  - Flows 66, 67 and 72-74: the pointer is handed to a sink function in an array, a struct or an STL container,
    which the analysis does not follow into the callee.
- **Values on the heap.** The range engine follows cells on the stack and in globals, not on the heap. Index flows
  81-84 keep the index in a member of a `new`ed object, and are potential or not reached.

- **Tuned on the benchmarks.** Rules were refined after inspecting Juliet good sides and Debian findings.
  The results are development-set results, not held-out ones.
- **Facts, not intent.** Several kinds state facts whose security relevance depends on context (an
  unchecked `printf`, a `rand()` call, a fall-through). Debian alarms count only kinds that speak to the
  alarm's own qualifier.
- **Conditional sink checks.** The Debian sink-condition check is potential: values it cannot resolve are
  taken as arbitrary, and validation in other units is invisible.

## Reproduce

```sh
benchmarks/final_report.sh build/final-report      # directory choices at the top of the script
```
