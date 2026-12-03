# Lower and Legalize: conventions other parts of the compiler rely on

Exported functions keep their source names as symbols. In C, `Bool` is `uint8_t`, `U128` is
`unsigned __int128` and `Unit` is `void` (`clever header` writes the prototypes); the wasm and
JS argument conventions are rule 5 below.

## Conventions decided by Lower (Interp `runFunction`, C, wasm emitter need these)

1. **`Unit` parameters of any mode** (`own`, `&`, `&mut`) produce **no Flow parameter**, and
   `Unit` results produce no result. (`IR.lean` says "Unit → no value at all"; Lower applies it
   to borrowed `Unit` too.)
2. **sret for imports.** An `extern fun` with an aggregate result gets the same hidden first
   `ptr` parameter as `Func.sret`, but `Import` has no flag recording it.
   *Open (IR.lean):* add `sret : Bool := false` to `structure Import` so backends need not
   re-derive it from Core. Lower would set it. Diff:
   ```lean
   structure Import where
     name    : String
     module  : String := "env"
     params  : List VTy
     results : List VTy
   +  /-- The first parameter is a hidden destination pointer for an aggregate result. -/
   +  sret    : Bool := false
   ```
3. **Data segments** use `align := alignOf ty` (≥ 1), not the default 16.
4. Lower emits only **exact** typing forms. Every `alloca` / `dataAddr` is in the function
   prologue. `Addr.index` operands have the Core index type (any of `bv 8 … bv 128`) until
   wasm legalization (see 6).

## Legalized modules (Interp `runFunction`, wasm emitter, test harnesses)

5. **wasm**: `bv 1/8/16` params/results become `bv 32` (value zero-extended, booleans 0/1);
   `bv 128` params/results/call args are split into **two `bv 64`, lo first**. So
   `runFunction` on a module with `target = some .wasm` must flatten `U128` arguments into
   `(lo, hi)` and recombine results; `Bool`/`U8`/`U16` are passed as the same number.
   **w32** (the JS target, SPEC-v3 §11.1) splits `bv 64` into two `bv 32` and `bv 128`
   into four (lowest first); `bv 1/8/16` are widened to `bv 32` as for wasm.
6. **wasm `Addr.index` is always `bv 32`** after legalization (wider indices truncated —
   only bounds-checked / proved-in-range indices exist).
7. Legalize may **add helper functions**: `__clever_udivmod128` (wasm) / `__clever_udivmod64`
   (w32, which also splits the wasm helper), params `(alo, ahi, blo, bhi)`, **4 results** `(qlo, qhi, rlo, rhi)` (wasm
   multi-value). Not exported; `export_ = none`.
8. w32 is the wasm rewrite followed by a second limb split at 32 bits; `par` becomes a call
   of its body over the whole range, byte counts and `halloc` sizes are `bv 32`.
9. `Legalize.validate (t : Option Target) (m : Module)` is a public structural/type checker
   (exact forms for `none`/`c`, relaxed otherwise, plus wasm/w32 restrictions). Legalize
   runs it on its wasm/w32 output; backends/tests may use it on their inputs.

## Tests
`lake env lean Clever/Tests/Lower.lean` (a self-contained strict Flow interpreter; ~55k
differential/expected-value runs, ~11 s).
