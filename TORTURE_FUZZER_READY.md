# clever-torture: receipts

Branch `feat/differential-fuzzer`, from `main` @ `7db9a290`. Nothing pushed. Tool:
`tools/torture/` (README there). Machine: an 18-core Apple Silicon Mac shared with other
heavy jobs (load average 30–340 for the whole session); every campaign ran with `--jobs 6`.

## Summary

* **5 compiler bugs found and fixed** (root cause in `Clever/...`, a permanent regression for
  each, all passing on every difftest target), plus **1 open translation-validator false
  rejection** (repro kept in `tools/torture/known/`; not a miscompile).
* **Blind rediscovery of yesterday's P0** (`7db9a290`): on the compiler built at its parent
  `fdbd0454`, 48 of 300 generated programs (16%) exposed it, and the shrinker reduced one to
  the exact `false && mkOpt(true, a2) == null` shape.
* **Campaigns (completed parts): 1,705 programs, 16,995 calls, 13,623 backend-program runs**
  on fixed compilers, with **0 divergences, 0 sanitizer reports, 0 leaks** on any target.
  The 2 `--tv=strict` rejections were bug 5 (fixed) and the open item. **This is short of
  the 2,000–5,000-seed goal**: the final 4,000-seed run was stopped by Claude Code's
  low-memory reaper (see Caveats). It needs a restart on a quieter machine.

## Commits

| commit | what |
|---|---|
| `d1021a67` | fix(elab): methods and `.len` on Map/Set temporaries (bug 1) |
| `3be6e586` | fix(lean-model): name Map/Set type arguments by their representation (bug 2) |
| `fd6001a5` | fix(c): print nothing for a `mov` of a local into itself (bug 3) |
| `246b02b7` | fix(elab): read through heap fields of temporary records (bug 4) |
| `c1396a17` | tools(torture): the fuzzer and shrinker |
| `51d82ae9` | fix(validate): fold `a + 0` to the constant a path pins (bug 5) |
| `92da58f3` | tests(torture): bug 5 value regression, open TV repro, runner tweaks |
| `fb531f9b` | tools(torture): generator v3 (a generator precedence bug) |
| this file | receipts |

## Bugs found and fixed

### Bug 1: internal error on `.len` / methods of a Map or Set temporary (front end)

```clever
fun mk(): Map<U64, U64> = Map<U64, U64>()
export fun f(k: U64): U64 = mk().len          // also id(m).len, mk().get(k), (if (c) a else b).len
```
Before: `internal error: Map<U64, U64> is not an enum` (`.len`), or `unknown method 'get'`.
After: `0`. Cause: `elabMapMethod?` handled only a named local receiver; anything else fell
through to the enum-field path. Fix: a non-place map/set receiver is bound to a
block-scoped temporary for the call; a write method on a temporary is a clear error.
Found in the first 40 generated programs (`id(x1).len` on a `Map` kind).
Regression: `tests/cases/torture_map_temp_method` (15 calls, including 2,000 temporaries
under a 64 KiB heap).

### Bug 2: ill-typed Lean model for a generic at a Map/Set type (Lean backend)

```clever
fun <T> id(x: T): T = x
export fun lenOfId(k: U64): U64 { val m = id(mkMap(k)); m.len }
```
Before: `clever lean` output failed `lake env lean` with `Function expected at «std$Map»`
(the instance's `.mono` theorem printed `«std$Map» UInt64 UInt64`). After: checks, prints
`1`. Fix: `LeanModel.tyStr` (and `tyDeps` / `tyValueDeps`) print a map or set by its
representation, `Array UInt8`, and a wide map by its record. Found while verifying bug 1's
regression on the `lean` target. Regression: `tests/cases/torture_generic_map_lean`
(plain, wide and set instances).

### Bug 3: `-Wself-assign` in optimized C (C backend)

```clever
export fun selfI8(a: I32, c: Bool): U64 { var v: I8 = if (c) 0i8 else a.truncI8(); v = v; v.toI64().truncU64() }
```
Before: `v4_v = v4_v;` in the optimized C, an error under the `-Wall -Werror` difftest
requires of optimized C. After: no statement. Fix: the C printer skips `mov d (local d)`.
Seeds 92 and 110; seed 92 shrank from 330 lines to 19 in 739 candidate runs.
Regression: `tests/cases/torture_self_assign`.

### Bug 4: heap fields of temporary records cannot be read through (front end)

```clever
export fun e0(a: U64): U64 = mkH(a).body.len      // also mkH(a).body[i], mkO(a).inner.name.len,
                                                  // mkH(a).body.share(), sumB(mkH(a).body)
```
Before: `cannot move field body out of its record; borrow it, share it, or read through it
(r.body.len)`, which is the form that was written. After: the value. Cause: Elab elaborated
the temporary's field as a value (a move) before reading through it. Fix: a field chain
whose root is a non-place record value binds the root to a block-scoped temporary for
`.len`, indexing and method calls (the root is evaluated first either way); a buffer or
string field lent to a `&` parameter is lent as a share made in argument position. Real
moves out of places are still rejected (`err_heap_record_field_move`,
`err_heap_record_nested_move`). Found by generator v2 (`Outer` records).
Regression: `tests/cases/torture_temp_record_field` (21 calls, including 3,000 temporaries
under a 64 KiB heap and an index evaluated after the record).

### Bug 5: `--tv=strict` rejects a correct optimization (translation validator)

```clever
fun g(n: U64): U64 = n *% 3u64
export fun pinned(a: U64): U64 { var h = 1u64; for (i in a until 1u64) { h = g(0u64 +% i) }; h }
```
Before: `translation validation: pinned: arguments of g differ`. After: accepted. Cause: the
loop test pins `i` to 0 and the optimizer passes `g(0)`; the validator's `binAdd` rewrote
`0 + i` to the symbol `i` (path interval `[0, 0]`) and compared it with the constant `0`.
Fix: `binAdd` takes the `x + 0` shortcut only when `x`'s interval is not a single value
(`addZeroKeeps`), otherwise the proven `binNode` folds it. `binAdd_spec` in
`ValidateSound.lean` was adjusted; the axiom audit passes. This was not a miscompile: the
`--tv=off` build agreed with the interpreter on 135 calls, and under the default `--tv=on`
the function fell back to its unoptimized form. Seed 285, shrunk from about 300 to 27 lines.
Regressions: the shape is validated strictly in `Clever/Tests/Validate.lean` (C and wasm
Flow; the pre-fix compiler rejects it) and `tests/cases/torture_tv_pinned_add_zero`.

## Open: a `--tv=strict` false rejection in the loop walker (seed 338)

`tools/torture/known/tv_loop_dead_arm_write.clvr`: `v3 = 0` sits in a dead arm
(`if (1 == 0)`) inside a `while`; the optimizer knows `v3` stays 1 and decides a later
condition, while the validator binds every syntactically written local to a loop-head
symbol, and the first walk fails before its "unchanged at every back edge" narrowing runs.
The fix (retry with the locals assumed invariant and check them at the back edges) is
in `loopRound`/`loopBoth`, which are inside the proven fragment (`loopRound_cfip`,
`loopBoth_cfip`). Changing them means reworking those proofs, so I left it open rather
than risk a proof regression before launch. Impact: compile error only under `--tv=strict`;
under the default `--tv=on` the function falls back to unoptimized code. The `--tv=off`
build agreed with the interpreter on 135 calls.

## Rediscovering yesterday's P0 (validation of the fuzzer)

Compiler built at `fdbd0454` (the parent of `7db9a290`), generator v2, seeds 2000–2299,
targets ref/csan/wasm/js: **48/300 programs exposed the P0**, all 48 through `--tv=strict`
("the input reads %N before writing it"), 24 of them also through the reference
interpreter ("read of uninitialized local slot"). Seed 2004 shrank to
`if (((false && mkOpt(true, a2) == null) || true)) {}`, the shape fixed in `7db9a290`.
The fixed compiler accepts the same seed. (132 of the 300 also hit bug 1.)

## Campaigns

Each program runs on 8 targets: `ref` (reference interpreter, `--interp=check`), `iopt`,
`iw32`, `csan` (`--tv=strict` C, clang -O0 ASan+UBSan, `clv_heap_used == 0` after every
call), `copt` (the same C, -O3 -Wall -Werror, leak-checked), `cnoopt`, `wasm`
(`--direct` + wasm-validate + Node), `js` (+ `noabort` builds). "Backend-program runs"
counts (program × target) executions; calls = 5 argument tuples × 1–3 entries.

| seeds | generator | compiler | programs | calls (ref traps) | backend-program runs | failures |
|---|---|---|---|---|---|---|
| 0–499 | v1 (pre-commit; see note) | `fd6001a5` | 500 | 5,085 (1,699) | 3,991 | 240 (generator: smart cast), 285 (bug 5), 338 (open TV) |
| 10000–10206 | v2 `c1396a17` | `246b02b7` | 207 | 2,035 (621) | 1,656 | none |
| 10000–10861 | v2 `c1396a17` | `92da58f3` (final) | 862 | 8,530 (2,710) | 6,888 | 10547 (generator: non-terminating loop bound, fixed in v3) |
| 10000–10135 | v3 `fb531f9b` | `92da58f3` (final) | 136 | 1,345 (441) | 1,088 | none |
| 2000–2299 (control) | v2 | `fdbd0454` (pre-P0) | 300 | — | — | 48 P0, 132 bug 1 |

On the fixed compilers, every non-generator-bug call agreed with `ref` on every target,
including the trap reason on `iopt`/`iw32`/`js`. There were 0 sanitizer reports, 0 nonzero
`clv_heap_used` after a returning call, 0 interpreter leak or double-free reports,
0 wasm-validate failures and 0 ICEs. The only rejection of a generated program was seed 240,
a generator bug (a `?:` on a value the `else` arm had smart-cast). About 32% of calls
trap on purpose (overflow, index, shift, unwrap, division), and all targets trapped on the
same calls. Note: generator v1 was the uncommitted first version (v2 = v1 + new forms); the
first, polluted run of 0–499 (a rebuild removed the binary mid-run) is in `out/torture/old/`
and is not counted.

Reproduce one seed: `python3 tools/torture/gen.py SEED -o p.clvr --calls c.txt && python3
tools/torture/run.py --file p.clvr --calls c.txt`; a campaign: `python3 tools/torture/run.py
--seeds 10000:14000 --jobs 6`.

## Verification of the fixes

* `lake build` (default targets, 449 jobs, incl. `ValidateSound`): passes at `51d82ae9` and
  later. No `sorry` and no `axiom` added by any commit. `proofs/validate_audit.lean`:
  468 theorems, standard axioms only. `test-validate`: 50 rewrite cases + 24 strictly
  validated functions OK; `test-optimize`: ALL OK.
* `tools/difftest.py` (all 940 programs; interp, interp-spec, c, wasm, js, lean), compiler
  `246b02b7`: 938/940 passed. The 2 failures were Lean-model checks of `heap_map_tree` and
  `heap_sort_memory` that hit the 600 s timeout at load ~190; rerun with the final compiler
  and a longer timeout, both passed. The 5 `torture_*` cases pass on interp, interp-spec,
  c, wasm, wasm-direct, js and lean with the final compiler. **Not done:** a full difftest
  with the final compiler (`92da58f3`, which adds bug 5's validator change). It was stopped
  by the low-memory reaper.
* `tests/contracts/run.sh`: CONTRACT TESTS PASSED.
* `tools/perf_expect.py --kinds static,count`: every pin ok (at `246b02b7`; bug 5 only
  changes the validator's verdicts).
* `tests/runtime/run.sh`: all sections pass with `detect_leaks=0`. As written it aborts at
  section 3 because LeakSanitizer is not supported on macOS arm64 (environment, not a
  regression; `runtime/` is untouched).

## Caveats

* **Scale.** The final 4,000-seed campaign (and the final-compiler difftest) were killed by
  Claude Code's background-job reaper when the shared machine ran critically low on memory,
  after 136 seeds on v3. To finish:
  `python3 tools/torture/run.py --seeds 10136:14000 --jobs 6`.
* **Generator coverage** (tools/torture/README.md, "Not covered"): no floats, `Vec`, slices
  and views, `lanes for`, capabilities and effects, `unsafe`, tasks/actors, GPU, traits
  beyond prelude generics, contracts and laws, `std.*` imports, closures. Entry points take
  and return scalars (so C/wasm/JS can call them); heap values live inside.
* **Leaks** are checked by the interpreter and the three C builds, not inside wasm/JS
  instances (they expose no heap counter). C and wasm report only that a trap happened;
  trap reasons are compared on `iopt`, `iw32` and `js`.
* **The shrinker** is line- and parenthesis-level. It leaves stale call files when it
  deletes an entry point, and it is slow on `--tv=strict` failures (1,600–2,100 candidate
  runs).
* The `ref` timeout is 360 s per program. A non-terminating generated program shows up as
  `ref-crash` (seed 10547, fixed in generator v3).
