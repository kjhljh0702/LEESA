# Typed checkers: every Juliet case, every Debian alarm

> The current results, the Infer-style alarm reports (with traces and sanitizer records) and the
> kinds added since this page was written are in [leesa_alarm_report.md](leesa_alarm_report.md).
> The numbers below are from an earlier round.

LEESA's generic engine searches for value flow. It does not say whether a flaw's
*condition* holds, for example whether a release is of a non-heap object or whether
a size can wrap. The typed checkers add that. Each checker owns a set of Juliet
CWEs. Each finding asserts one exactly worded claim (`CLAIMS` in the module) at
one source line, in one of two tiers:

- **must**: the claim holds on the analysed program, under the assumptions stated
  in the module's docstring.
- **potential**: the claim depends on something the analysis cannot see, such as
  callers outside the unit, values it cannot resolve, or the author's intent.

Scoring is the same for every checker (`typed_common.py`):

- **bad detected**: a must finding of a kind the checker assigns to the case's
  CWE, at a manifest flaw line. When the annotation sits on a comment, `;` or
  brace line, the next such lines count too (`FLAW_PROXY`, only for leaks and
  unused variables; reported separately as `via_proxy`).
- **good warned**: any must finding of such a kind anywhere in the case's files.

Findings of other kinds (incidental flaws Juliet ships inside a case) are kept
and counted apart. Nothing is keyed on a Juliet or Debian identifier.

## Juliet: 64,123 manifest cases

[`unified_ledger.py`](unified_ledger.py) gives one row per manifest case
([summary](../build/residual-work/ledger-final8/summary.json),
[rows](../build/residual-work/ledger-final8/cases.tsv)). An unanalysed case is
never counted as safe.

| Outcome | Cases |
|---|---:|
| Scored by a typed checker | 61,914 |
| ... bad detected, good silent | **43,829** |
| ... bad detected, good warned | **0** |
| ... good warned, bad missed | **0** |
| ... bad missed (analysed, no must finding at the flaw) | 18,085 |
| Analysed by the engine, no typed checker for the CWE | 2,183 |
| Not scored (24 missing/ambiguous files, 2 Windows build errors) | 26 |

The 2,183 cases without a checker are spread over about 45 small CWEs. 1,108 of
them are Windows families, mostly credential flows (CWE 319, 256/259/321, 591,
226/244, 534/535) and embedded-code patterns (506). 1,075 are native (e.g. CWE 123,
666, 510/511, 391, 681).

| Checker (tool) | CWEs | Detected / scored | Good warned |
|---|---|---:|---:|
| buffer extents (`call_extents_joins`, memory stage) | 121 122 124 126 127 680 | 5,378 / 16,990 | 0 |
| injection (`typed_injection`) | 15 23 36 78 90 114 134 426 427 | 14,064 / 14,256 | 0 |
| intover (`typed_intover`) | 190 191 | 6,493 / 6,912 | 0 |
| release (`typed_release`) | 590 761 762 | 5,491 / 6,820 | 0 |
| intconv (`typed_intconv`) | 194 195 197 369 | 3,063 / 4,032 | 0 |
| lifetime (`typed_lifetime`) | 401 404 415 416 675 773 775 | 2,613 / 3,943 | 0 |
| nullinit (`typed_nullinit`) | 457 476 588 665 690 758 843 | 2,400 / 3,188 | 0 |
| bounds (`typed_bounds`, intconv binary) | 400 606 617 789 | 1,368 / 2,466 | 0 |
| retcheck (`typed_retcheck`) | 252 253 273 | 1,188 / 1,350 | 0 |
| unused (`typed_unused`) | 563 | 348 / 512 | 0 |
| syntax (`typed_syntax`, clang AST) | 242 247 272 284 327 328 338 377 390 396 397 398 467 478 481–484 546 587 620 676 780 785 | 1,423 / 1,445 | 0 |

The buffer row is the independently verified memory stage of the buffer
integration. The injection and intover rows are pre-repair runs (see *Open items*).

### What each checker added in this round

- **intconv: input attainability.** A witness value must be producible by the
  input routine and admitted by every guard. Exactness now survives joins only
  when one side attains the whole union or the union has no gap. Bijections
  (`c - x`, `x ± c` on a full range) keep it. Independent xor/or/shift of inputs
  track free bits, so `(rand()<<30) ^ (rand()<<15) ^ rand()` is a full 32-bit
  input. C++ `std::fabs` is now a guard, and a varargs callee no longer crashes
  the tool. The earlier full run had 3,068 detected but 312 good warned; now
  3,063 detected and 0 good warned.
- **retcheck (new).** Uses documented failure/success sets per routine (C11,
  POSIX, Win32):
  - EOF for puts/fputc, a negative value for the printf family, NULL for fgets
    and CreateMutex, INVALID_HANDLE_VALUE for CreateNamedPipe, a short count for
    fread/fwrite.
  - For the scanf family, the failure set is derived from the literal format: a
    matching failure is possible only at a literal or a numeric/scanset
    conversion, so `%s` can only return EOF or n.

  `unchecked_return_value` means the result has no use, or is only passed to
  library routines that don't report its validity. For stdio it is suppressed
  when the function tests `ferror`/`feof`. `incorrect_return_check` means the
  only use is one comparison, and neither outcome of it isolates the failure
  values. A threshold inside the success counts (`sscanf(...) >= 2` on three
  conversions, `snprintf(...) >= size`) is a deliberate requirement and goes to
  potential. remove/rename and RpcImpersonateClient are not judged: failure and
  success are complementary single values, so which branch handles failure
  decides correctness.
- **nullinit + CWE 758 / 665.** `ALLOCA` storage is judged like heap (untyped
  bytes). A never-written object copied whole into a local and then read is
  reported at the copy: 758 is 570 / 579. String routines are accesses now:
  - strcat/strlen/strcmp/... and printf `%s` arguments read the first element;
  - strcat/strcpy/sprintf write an extent that depends on the string;
  - a routine's own append does not count as initialising the bytes it searched
    first.

  CWE 665 (`strcat` into a never-initialised buffer) gets its claim at the
  `strcat`. Juliet annotates the comment where initialisation is missing, so
  665 scores 0 / 193: a location mismatch.
  - `access_beyond_object` (588, 843): an access at exact constant offsets that
    reaches past a local or fresh object of known size (a `char` read as an
    `int`, an `int` read as a structure). Loop-widened ranges are not used.
  - A PHI that is the same object on every taken incoming edge (or an
    undefined pointer) is an alias. Edges are decided by a small constant
    folder, like the other tools'.
  - An access inside a callee is also reported there, with the call as
    context.
- **unused (new).** Runs on a separate `-O0 -g` build before mem2reg, so source
  variables are known from their debug records. Rules:
  - Liveness is computed per byte of each variable whose address stays local.
  - Unused parameters are not judged when the caller fixes the signature (`main`,
    address-taken functions, virtual methods). Pointer parameters are potential.
  - An unused value must be a *defined* value: copies of never-written storage,
    and parameters whose callers pass such copies, are not judged. Copies of a
    value the caller also reads are not judged either.
  - Const-qualified variables are skipped, because clang folds their reads.
- **syntax (new).** Clang AST facts:
  - a plain assignment as a condition;
  - a discarded comparison;
  - `if (c);` followed by a block;
  - an unbraced body followed by a statement with exactly the body's
    indentation (tabs compared as written; the one-line form is potential);
  - fall-through from a non-empty case;
  - an integer switch without default;
  - `p = malloc(sizeof(p))`.
  - CWE 398: no-effect expression statements, `x = x`, stand-alone `;` (not the
    one after a macro call that already ends the statement), empty blocks and
    bodies (not when the block holds a preprocessor directive), a switch whose
    every label only breaks, empty functions.
  - CWE 390: an empty branch of a failure test (of `errno`, or of a routine that
    reports failure through its result), and an empty catch.
  - CWE 546: suspicious words in comments the preprocessor keeps, inside a
    function body.
  - CWE 242/676: `gets`, or `istream >> char[]` with no `width()` set on that
    stream earlier in the function.
  - CWE 587: a non-zero integer constant cast to a pointer.
  - CWE 396/397: `catch (...)` or of `std::exception` itself; throwing
    `std::exception` itself, or a throw specification naming it.
  - CWE 377: a file opened by a generated temp name without exclusive creation
    (`O_EXCL`, fopen `x`, `CREATE_NEW`).
  - Win32 argument facts:
    - 284: a request for every access right (`GENERIC_ALL`, `*_ALL_ACCESS`), or
      a named pipe without `FILE_FLAG_FIRST_PIPE_INSTANCE`.
    - 272: machine-wide registry hives; an unquoted CreateProcess path with a
      space.
    - 327/328: DES/3DES/RC2/4/5 keys and their use; MD2/4/5 and SHA-1 hashes.
    - 780: RSA without `CRYPT_OAEP`.
    - 785: path routines given fewer than MAX_PATH elements.
    - 620: `NetUserSetInfo` level 1003.
    - 338: rand-family generators.
    - 247: string comparison of a reverse-lookup host name.

    retcheck adds RpcImpersonateClient's contract and maps an unchecked
    impersonation to CWE 273 as well.
  - A crash of the tool is an analysis error, never "no findings". An earlier
    `getName()` on operator names crashed on C++ input; this rule surfaced it.

### Juliet per CWE (must detections / scored pairs, good warned = 0 everywhere)

| Checker | Per CWE |
|---|---|
| release | 590: 2,211/2,680 · 761: 456/576 · 762: 2,824/3,564 |
| nullinit | 457: 755/948 · 476: 292/348 · 588: 46/80 · 665: 0/193 · 690: 689/960 · 758: 570/579 · 843: 48/80 |
| lifetime | 401: 1,062/1,658 · 404: 257/384 · 415: 660/962 · 416: 346/459 · 675: 132/192 · 773: 57/144 · 775: 99/144 |
| intconv | 194: 892/1,152 · 195: 892/1,152 · 197: 666/864 · 369: 613/864 |
| bounds | 400: 544/720 · 606: 150/480 · 617: 230/306 · 789: 444/960 |
| retcheck | 252: 558/630 · 253: 594/684 · 273: 36/36 |
| unused | 563: 348/512 (252 via a proxy line) |
| syntax | 242: 18/18 · 247: 18/18 · 272: 252/252 · 284: 216/216 · 327: 54/54 · 328: 54/54 · 338: 18/18 · 377: 144/144 · 390: 72/90 · 396: 54/54 · 397: 20/20 · 398: 178/181 · 467: 54/54 · 478: 18/18 · 481: 18/18 · 482: 18/18 · 483: 19/20 · 484: 18/18 · 546: 90/90 · 587: 18/18 · 620: 18/18 · 676: 18/18 · 780: 18/18 · 785: 18/18 |

Known misses, by cause:

- **remove/rename/Rpc (162 retcheck):** not judged, by design.
- **Location only:** the unused-variable `_15`/`_16` flows put the annotation on
  an empty statement before `break`, where there is no instruction.
- **Addresses passed away:** `printStructLine(&data)` makes the variable opaque
  to the unused checker.
- **Values the checker cannot attain or resolve** (most of the rest).

## Debian: 405 GT alarms, sink units of the reference run

The Debian units are a real-code false-positive control. Rules are never adjusted
to an alarm line, package or label. Two corrections came out of this round:

- **A unit is not a whole program.** Several tools treated "the module defines
  `main`" as "every writer and reader of an external global is visible". A
  Debian unit can define `main` and still be one file of a larger program, e.g.
  `super0` in mdadm is read in other files. The harness now declares Debian units
  open (`LEESA_OPEN_PROGRAM=1`) and every tool honours it. Juliet programs (case
  files plus the support file) remain closed.
- **Condition evidence must speak to the alarm.** An unchecked `printf` result
  at an IntOverflow sink is a true finding but no evidence for that alarm. The
  ledger now counts as condition evidence only kinds that match the qualifier:
  - IntOverflow/IntUnderflow: overflow/wrap kinds, plus truncation for overflow;
  - FormatString / CmdInjection: tainted format / command;
  - BufferOverflow: buffer extents;
  - Free: release/lifetime kinds.

  Every kind found at the sink is still listed per row.

**Sink-condition check (new, potential tier).** [`debian_sink_conditions.py`](debian_sink_conditions.py)
runs `typed-intconv --sink-condition FILE LINE` on the sink unit:

- It covers every add/sub/mul/shift feeding an integer argument of the sink
  call, in each calling context the unit contains.
- Values the analysis cannot resolve (parameters beyond the context, unknown
  results, memory) are free: any value of their type, still narrowed by every
  guard.
- `wrap_admitted` means some operation wraps at extremes that both operands
  attain independently.

The claim is conditional on the free values being arbitrary. The false alarms it
admits show why it stays potential: in `grass` the arithmetic does wrap for an
arbitrary `psSHP->nRecords`, but that field is validated when it is read in
another function.

| Per alarm | GT true (354) | GT false (51) |
|---|---:|---:|
| Path search between the two endpoints | 320 | 42 |
| Flow evidence | 181 | 13 |
| Condition evidence, must (matching kind at the sink) | 7 | **0** |
| Condition evidence, potential only | 117 | 9 |
| Flow **and** potential condition | **72** | **2** |
| Neither flow nor condition evidence | 172 | 38 |

Sink-condition status:

- **GT true:** wrap_admitted 118, unresolved 75, no_arithmetic 131, no call at
  the sink line 27, bounded 3.
- **GT false:** wrap_admitted 11, unresolved 16, no_arithmetic 16, no call 4,
  not compiled 3, bounded 1.

[Ledger summary](../build/residual-work/debian-ledger-final8/summary.json) |
[rows](../build/residual-work/debian-ledger-final7/rows.json) |
[sink conditions](../build/residual-work/sink-conditions-final/rows.json).

Must findings anywhere in the 157 sink units (any line), with manual checks.
Each finding is a statement of fact about real code, not a judgement that the
alarm is true:

| Checker | Must lines | Sample checked from source |
|---|---:|---|
| release | 5 | all 5 true (earlier round) |
| nullinit | 1,372 | 10 random `unchecked_api_result`: all true (an unchecked `malloc`/`calloc` result dereferenced) |
| lifetime | 86 | earlier round |
| intconv + bounds | 53 | earlier round |
| retcheck | 5,471 | all 25 `incorrect_return_check` read: all real incomplete checks (e.g. `while (fscanf(fp,"%s",w))` takes EOF as success); 12 random unchecked results true |
| unused | 1,485 | 28 random: two false, both a const local whose reads clang folds (`const float f = 255.f/65535.f`, libstdc++ `const size_type __isize`), fixed by skipping const-qualified variables and globals; 1 external global read in other files, fixed by the open-program rule |
| syntax | 558 | all 25 indentation findings read: a dense one-line style (PALP), now potential. Stand-alone `;` fell from 1,026 to 16 after excluding the `;` after a macro call (`DBG(x);`); the 16 left are `};` after a block. 14 `error_ignored` are `if (write(...) == -1) { /* ignore errors */ }` |

## Assumptions and limits

- **Partial initialisation.** mem2reg hides partial initialisation of scalars;
  nullinit judges only objects whose address stays visible.
- **Validation in other functions.** It is invisible to the sink-local checks.
  The sink-condition tier is potential for exactly this reason.
- **Whole-program assumption.** Juliet programs are taken as whole programs.
  Debian units are not.
- **Indirect calls.** They are resolved only where the callee is a direct
  constant. Otherwise the callee is assumed able to do anything to what it
  receives, so no must claim is made through it.
- **Tuning on the corpus.** The intconv attainability rules, the retcheck
  threshold rule, the unused definedness rules and the syntax indentation rule
  were refined after inspecting Juliet good-side and Debian findings. They are
  corpus-informed, not held-out.

## Open items

- **Buffer stages (agent workflow).** The memory stage (3,878 → 5,378 detected,
  0 good warned, 0 Debian flags) passed independent verification and is in the
  tables. The strings and index stages are still running.
- **intover and injection (agent workflow).** An independent verifier found 15 must
  findings on 58 adversarial correct programs for intover. Both checkers are in
  repair; their numbers above are pre-repair.

## Reproduce

From the LEESA directory, each command writing a fresh directory:

```sh
for k in release nullinit lifetime intconv bounds retcheck unused syntax; do
  env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/typed_run.py $k juliet build/typed-$k-runs/juliet-final6 --workers 8
  env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/typed_run.py $k debian build/typed-$k-runs/debian-final6 --workers 4
done
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/debian_sink_conditions.py build/residual-work/sink-conditions-final
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/unified_ledger.py juliet build/residual-work/ledger-final7 \
  --checker buffer=build/stage-memory-full --checker release=build/typed-release-runs/juliet-final6 ...   # one --checker per row above
env PYTHONPATH=.:benchmarks ../.venv/bin/python benchmarks/unified_ledger.py debian build/residual-work/debian-ledger-final7 \
  --realigned benchmarks/debian405_realigned --residual benchmarks/debian405_residual_paths \
  --lifetime build/residual-work/lifetime-realigned --extended benchmarks/debian405_extended_rules \
  --extents build/stage-memory-debian --sink-conditions build/residual-work/sink-conditions-final \
  --checker release=build/typed-release-runs/debian-final6 ...
```
