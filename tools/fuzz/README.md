# tools/fuzz — differential fuzzer for Clever Zero

Generates random **well-typed** v0 programs, runs them on every target and reports any
disagreement. Python 3.9+, clang, Node 24 (and Lean for the optional `lean` target).

```
python3 tools/fuzz/fuzz.py --count 5000 [--start 0] [--jobs 16] [--targets interp,c0,c2,csan,wasm,wasm-direct]
python3 tools/fuzz/fuzz.py --count 5000 --targets opt --profile opt  # Flow.Optimize campaign
python3 tools/fuzz/reduce.py SEED KIND [--call I] [-o repro.clv]     # minimise a failure
python3 tools/fuzz/regress.py [NAME ...]                              # tests/fuzz/regressions
python3 tools/fuzz/gen.py SEED [PROFILE]                               # print one program
```

| file | what |
|---|---|
| `clvast.py` | typed AST, the printer (`emit_program`), Elab's literal-context rules (`LitFixer`), and `Model`, an independent evaluator of the AST |
| `gen.py` | the program generator (`generate(seed)` → source + calls + model outcomes) |
| `backends.py` | runs one `.clv` on interp / C / wasm (/ Lean) and compares outcomes |
| `fuzz.py` | parallel campaign driver; failing seeds go to `out/fuzz/fail/SEED/` |
| `reduce.py` | AST-level greedy reducer for a failing seed |
| `regress.py` | checks the minimised repros in `tests/fuzz/regressions/` |

## What is compared

Every call is run on

* `interp`: `clever run` (the reference semantics, `Clever/Flow/Interp.lean`);
* `c0`, `c2`: `clever c` + clang `-O0` / `-O2` + the `tools/c_harness.py` driver;
* `csan`: the same at `-O1 -fsanitize=address,undefined -fno-sanitize-recover=all`
  (undefined behaviour or a memory error in the emitted C is reported, not hidden);
* `wasm`: `clever wasm` (the default LLVM route) + Node (`tools/wasm_run.mjs`);
* `wasm-direct`: `clever wasm --direct` (the reference emitter) + the same Node harness;
* `lean` (opt-in, ~2 s per program): `clever lean --calls` + `lake env lean`.

`c0`, `c2`, `csan`, `wasm` and `wasm-direct` compile with `Flow.Optimize` on (the compiler's default).
`--targets opt` (`backends.OPT_TARGETS`) adds, to check the optimizer:

* `c0n`, `c2n`, `wasmn`, `wasm-directn`: the same builds with `--no-opt`;
* `iopt`: `clever run --target c`, the interpreter running the Flow module the C backend
  prints (small literal loops expanded, helpers inlined, folded, buffers promoted);
* `iwopt`: `clever run --target wasm`, the same for the direct emitter's wasm Flow (optimized, legalized to
  i32 / i64, folded again).

`iopt` and `iwopt` must print exactly the interpreter's text, trap reason included, so
a trap the optimizer removes, adds or moves past another one is reported by name, not
only as a value / `TRAP` difference.

and checked against

* the **model** (`clvast.Model`): written from BRIEF.md and the *Evaluation order* section
  of `Clever/Core/Core.lean`, sharing no code with the compiler. `interp-vs-model`
  compares the exact `clever run` text, trap reasons included, so it also checks the
  front end (parser, Elab, check elision, Lower) that every backend shares with the
  interpreter;
* the **interpreter**, for each backend: `R <value>` or `TRAP` must match
  (`<target>-vs-interp`); the Lean model must print exactly the interpreter's text.

A compile or tool failure is reported as `error:<stage>` (`check`, `clever c`,
`clang c2`, `clever wasm`, `node wasm`, `clever wasm --direct`, `node wasm-direct`, `lean`,
`sanitizer`, ...). Every generated program is well-typed and inside v0, so `error:check`
is either a generator bug or a front-end bug that rejects a valid program.

## The generator

Programs have 0–3 `data` records, 0–4 consts (folded scalar expressions and arrays),
0–4 helpers (by-value / `&` / `&mut` parameters of scalar, array or record type; scalar,
array, record or Unit results) and 1–3 exported entry points with scalar parameters
and results; each entry point gets 6 calls with arguments drawn from boundary values
(0, 1, max, 2^(w-1), 2^k ± 1, the 32/64-bit limb boundaries of U64 / U128).

Bodies use every v0 construct: all widths, checked `+ - *` and unary `-`, wrapping
`+% -% *%`, `/ %`, `& | ^ ~`, shifts and rotates with same-width and narrower amounts,
comparisons, `&& || !` and strict `& | ^` on Bool, `toUN` / `truncUN` / `Bool.toUN`,
`mulHi`, `mulWide`, `if` / `when` as expressions (blocks with statements, early
`return` from a branch) and statements, `for` loops over U32 / U64 with literal,
masked and `lo until lo + k` bounds, `val` / `var` with and without annotations (and
shadowing in inner blocks), every compound assignment, array literals and `[e; n]`
(lengths up to 1000, nested), element and whole-value assignment, records
(positional / named construction, field paths, `copy`), calls in expressions and as
statements, `&mut` sub-borrows of array elements, and every trap kind. Names are
sometimes C / wasm / Lean keywords or names the backends generate (`int`, `main`, `v1`,
`clv_t`, `while`, ...), which must be renamed by each backend; half of those are drawn
from every word of Lean's token table that Clever allows as a name
(`Clever/Backend/LeanKeywords.lean`, e.g. `using`, `elab_rules`), which the Lean model
must quote.

Check elision is targeted on purpose: indices and shift amounts are often `& m`, `% n`
or `>> k` expressions, sometimes bound to a `val` or a `for` variable, which Elab's
interval analysis uses to drop checks; out-of-range indices and amounts whose low bits
are in range (`(1 << 32) | i`, `(1 << 64) | k`) catch checks that only look at a limb.

Three profiles (by `seed % 3`): `mix`, `arith` (deep scalar expressions, mostly U64 /
U128, few aggregates) and `mem` (arrays, records, `&mut`). One seed in seven is printed
fully parenthesised; the rest with minimal parentheses following `BinOp.prec`.

Unsuffixed literals are printed only where Elab gives them a type from context
(`LitFixer` mirrors `needsContext`, `elabPair`, `elabBranches`, `elabAmount`, the
`toUN` receiver rule and the `U64` defaults for indices and `for` bounds); everywhere
else they get a suffix.

**ALL_DIVERGE**: an `if` / `when` expression whose branches all `return` is not
generated. Such an expression has no type of its own: Elab now types it from the other
operand or the operator (regression `elab_diverging_if_left_operand`, fixed;
`tests/cases/diverging.clv` covers every operator position), but where nothing gives it a
type (`val x = <it>`, an array made of it) it stays `Unit`, and `LitFixer` does not model
which positions are which.

`--profile opt` (`gen.OPT_PROFILE`, never picked by seed) aims at what `Flow.Optimize`
touches: `for` loops with literal bounds around the C expansion limit of 16 iterations,
`var` buffers of scalars written and read at constant, loop-variable and `i + k` /
`i - k` / `i * 2` indices (out of range or underflowing on the last iterations of an
expanded loop), shift amounts `i * s` that reach the width inside a loop, short loop-
and buffer-free helpers with `&mut` / `&` array parameters and early returns (the
shape the inliner takes), a buffer of the right type declared to lend to them, dead
bindings, and guarded accesses `if (x < n) { b[x] = .. }` with `x` immutable and `n` near
the buffer length (comparisons `== != < <= > >=`, sometimes `&&` / `||` of two), which
Optimize's branch refinement may use to drop the bounds check (often on `val x = i`, an
immutable copy of a loop variable, so every value up to the bound is tried), masked
values pushed exactly to an edge, `(e & m) op k` with `m + k` = 2^b - 1, 2^b or 2^b + 1,
also truncated from a wider type and compared with 0, 1 or the maximum (the limits of
the add / sub / trunc interval rules), and merges `var v = k; if (c) { v = e }
[else { .. }]; val y = v op ..` (facts known before a branch, read after it).

Mutation check (ten broken copies of `Optimize.lean`, 200 opt seeds each, `--timeout 10`):

| mutation | failing seeds |
|---|---|
| `ite` conditions not counted as reads by DCE (removes traps) | 153 |
| facts kept across a loop's back edge (loop exits fold away) | 69 |
| an inlined `return` falls through | 7 |
| facts from inside a block escape it | 3 |
| `lshr` interval bounds swapped | 1 |
| `add` keeps an interval whose bounds sum to 2^w | 2 |
| only the then-branch writes forgotten after an `if` | 4 |
| `trunc` keeps an interval up to 2^w | 4 |
| `<=` refinement one too narrow | 4 |
| no overlap test in buffer promotion | 0 |

The last five were first missed (0 seeds) and are found since the edge, merge and
`p % (n + 2)` guard shapes were added. The overlap test cannot be reached from source:
each buffer has one element type. One reduced seed per caught mutation is kept in
`tests/cases/opt_mutants.clv`, so `tests/run.sh` alone fails on each of them.

## Reducing

`reduce.py SEED KIND` loads `out/fuzz/fail/SEED/case.pkl` (the AST saved by the
campaign) and greedily drops functions, records, consts, unused entry parameters and
statements, inlines `if` / `when` bodies, drops `else` branches, and replaces
expressions by `0` / `1` / `false` / `true` or a same-typed child, keeping each step that
still shows KIND on the chosen call (for value mismatches the interpreter must keep
agreeing with the model, so the reduction does not drift into another bug). The result
is printed with every target's outcome; repros are then tidied by hand into
`tests/fuzz/regressions/`.
