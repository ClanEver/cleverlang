# notes/programs.md — programs component (examples, test cases, runner)

No shared-file change is required. Below: what the programs and the runner assume from the
other components, so mismatches found at integration time can be attributed quickly.

## Surface syntax the programs rely on (Parser / Elab)

All of it is in BRIEF.md or the AST/Core contracts; listed because each is easy to miss.

* Unsuffixed literals typed from context everywhere: binary operands (`x + 1`), `return 1`,
  `when` arm values (`x == 0 -> 100` in a `U32` function), array literal elements under a
  declared type (`val a: Array<U64, 4> = [10, 20, 30, 40]`), call arguments
  (`sub(0, canon(a))`), and **array indices** (`s[0]`, `a[4 - i]`). For an index literal
  with no other context Elab must pick some width (any is fine; `idx` "is any uint").
* `for (i in 0u32 until 12u32)` (both bounds suffixed) and the annotated form
  `for (i: U64 in 0 until n)` (tests/cases/loops.clv `pow2`).
* Expression bodies continuing on the next line after `=`, and expressions continued after
  a trailing binary operator (records.clv `mixedSum`, intrinsics.clv `recombine`).
* `when { c -> { r = 1 } ... }` with block arms, used as a statement (control.clv).
* `10 + (if (c) { x } else { x * 2 })`, `val y = if (x == 0) { return 7 } else { x + 1 }`.
* Postfix chains on calls / parenthesised expressions / index results:
  `mulHi(a, b).toU128()`, `(a & b).toU8()`, `iota()[i]`, `pts[i].x`, `m.arr[0].toU128()`,
  `b[i].toU32()`.
* Multi-line array literals (`[` ... `]` over several lines, poseidon2 constants).
* `law name(..): claim` followed by `  proof by <tactic>` on the next, indented line, and a
  multi-line indented proof block (laws.clv); laws without proofs (goldilocks.clv, u128.clv).
* Compound assignments including `+%= -%= *%= <<= >>= &= |= ^= %= /=` (bindings.clv).
* `-x` = checked `0 - x`; `~~x`, `!!b`.
* `mulHi` / `mulWide` at U8/U16/U32 as well as U64 (Core says Elab accepts 8..64).
* Shift / rotate amounts narrower than the value (`U64 << U8`, `U128 << U32`).
* Shadowing a `val` in an inner block (bindings.clv `shadow`).
* No recursion: v0 functions are total, so Elab rejects direct and mutual recursion
  (err_recursion.clv); calls.clv writes `gcd`, `fact` and `ackermann` with bounded loops.
  An expression-bodied function with an inferred result type used before its declaration
  (calls.clv `lowBit`).
* `extern fun` declared but not called on the tested paths (extern.clv).

Compile-error cases (`tests/cases/err_*.clv`) expect `clever check` to fail with exit 1 and
an error positioned on the line of the offending construct (`.err` = `NAME.clv:LINE:`).
`err_literal_context` assumes `x + 300` with `x: U8` is an error (literal out of range for
the type taken from context); `err_alias_mut_read` assumes reading `x[1]` by value in the
same call as `&mut x` is rejected (Ownership doc: "neither borrowed nor read by value").

## Interpreter

* `clever run` must exit 3 on a trap and print `trap: <reason>`; the runner checks both.
* Poseidon2 in the interpreter: tests/run.sh runs chained permutations only up to
  `--interp-max-perms` (default 2) in the interpreter. One permutation is roughly 50k Flow
  instructions (estimate), well inside the default fuel of 10^8.

## C backend

* Exported functions keep their source names as external symbols; the generated driver is a
  separate translation unit declaring `uint8_t f(uint64_t, ...)`-style prototypes (Bool =
  `uint8_t`, U128 = `unsigned __int128`, Unit = `void`), so a `_Bool` return type in the
  emitted C is also fine ABI-wise.
* The emitted file must compile alone with `clang -std=c11 -O2 -c` (the runner does this).
* `extern fun`s are defined by the driver (scalar ones), as stubs that abort the call.

## wasm backend

* Export names = source names. Params/results: Bool/U8/U16/U32 → i32, U64 → i64,
  U128 → (lo, hi) i64 pair (lo first) in params, and a two-value result `[lo, hi]`.
* A trap must be a wasm trap (`unreachable` → `WebAssembly.RuntimeError` in Node).
* Imports from `"env"` are satisfied with stubs that throw; an imported memory would also
  be provided, but the contract says memory is exported.

## Suggested update to tests/README.md (owned by the integrator)

The "planned" runner now exists: `tests/run.sh` (wrapper) → `tools/difftest.py`. It covers
steps 1–4 of the README (check, interp, C, wasm) plus the Poseidon2 vectors / Rust oracle;
step 5 (Lean model) is not implemented in the runner. Generated files go to
`out/difftest/` and `out/bench/`. `.expect` files are generated from Python models by
`tools/gen_case_expects.py` (and `tools/*_ref.py` for the examples); run.sh verifies they
are up to date.

## Cross-checks done without the compiler

* `tools/poseidon2_ref.py check`: the Python Poseidon2 equals `ref/poseidon2_perm_vectors.txt`
  (perm 1, 2, 10, 1000); the oracle agrees for other N.
* Hand-written C transliterations of `examples/poseidon2.clv` (both `permute` and
  `permuteFast`), and independent C implementations of the goldilocks and u128 exports, run
  through the real C driver: all expectations match (43/43, 131/131, poseidon2 vectors and
  oracle N = 1, 3, 100, 5000). The transliterated `permuteFast` C runs 100k permutations in
  ~89 ms vs the oracle's ~68 ms on this machine (the naive `permute` ~250 ms).
* `tools/wasm_run.mjs` tested against a hand-written `.wat` (i64, U128 pairs with
  multi-value results, i32 Bool / U8, Unit, traps, stubbed imports).
