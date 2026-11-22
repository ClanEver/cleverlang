# `clever wasm --direct`: the verified Wasm 2.0 emitter

`clever wasm F --direct -o out.wasm` compiles Clever to WebAssembly with no clang, no LLVM and
no wasm-opt. `clever wasm` without `--direct` is unchanged: the LLVM route (wasm32 C linked by
clang) stays the default and the consensus route of SPEC-v3 §0.4. The decision to bring a
direct emitter back is recorded in SPEC-v3 §0.4 (amendment of 2026-11-22) and §15.

## What it is

| Step | File | What it does | Proved |
|---|---|---|---|
| Flow | `Clever/Driver.lean` (`toFlowWasmDirect`) | small literal loops expanded at every depth (as on the LLVM route, so fixed arrays become scalars), the wasm-only optimizer steps of the `.wasm` pipeline (helper flattening, selects, if-conversion), hardware-intrinsic reference bodies inlined; legalized by `Legalize.legalizeWasmDirect`: `mulhiU 64` kept, 128-bit `Vec`s kept as `v128` when they all map to `simd128` and the module computes on whole vectors more than it moves lanes (`vecWorthIt`), else scalarized | tested |
| 1. selection | `Clever/Backend/WasmIsel.lean` | Flow → the Wasm syntax of `WasmSem.lean`: native `i64`, `mulhiU 64` as four 32×32→64 multiplies inline (never `__multi3`), `Addr` offsets folded into `memarg`s (`i64.load offset=N`), 128-bit vectors as `v128` ops, bulk memory for block copies and fills, sign extension | on the scalar fragment |
| 2. stackification | `Clever/Backend/WasmPasses/Stackify.lean` | `E; local.set t; Q; local.get t` → `Q; E; local.tee t` (expression trees on the operand stack), then dead tees removed, then `set x; get x` → `tee x` | for every function |
| 3. coalescing | `Clever/Backend/WasmPasses/Coalesce.lean` | locals live in one instruction list share typed slots (greedy interval colouring per nesting depth); a checker validates the renaming and falls back to none | for every function |
| 4. encoding | `Clever/Backend/WasmDirect.lean` | the binary format (Wasm 2.0: multi-value, bulk memory, sign extension, `simd128`) | `wasm-validate` + V8 on every test program |

The ABI is the LLVM route's (`tools/wasm_run.mjs` runs both): `U64` is `i64`, `U128` an
`(lo, hi)` pair with multi-value results, aggregates are pointers into the exported
`memory`, exports `__heap_base` and `__data_end`. The heap is the wasm32 allocator of
`runtime/clever_heap.h` (size-class free lists, the same `heapUsed` accounting and
`out of memory` trap), emitted as four helper functions.

Not supported (the compiler says "not supported by the direct wasm emitter", a skip in the
differential runs): the float primitives. A module with a vector shape or primitive that has
no `simd128` counterpart is scalarized first.

Switches, for measurements: `CLEVER_WASM_DIRECT_FLOW=c|wasm` (the LLVM route's Flow, or the
old `.wasm` pipeline that expands innermost loops only; default `hybrid`),
`CLEVER_WASM_DIRECT_SIMD=0` (always scalarize), `CLEVER_WASM_DIRECT_PASSES=0` (no
stackification or coalescing).

Known limitation: coalescing's checker is conservative at block exits (a local first written
inside a block that also exits by `br`, and read after it, counts as unwritten), so on a
function with such a block, typically one with inlined helpers, it falls back to no
coalescing (correct, just more locals). On SHA-2 this leaves the three largest functions
with 1,900-6,100 locals.

## What is proved

`Clever/Backend/WasmSound.lean`, `emitWasm_sound`: for every Flow function in the fragment
`inFragment` (no `alloca`; binary operations except signed division and `mulhiS`,
comparisons, `zext`, `mov`, `mulhiU 64`, address arithmetic, loads and stores of every
width, `block` / `loop` / `ite` / `br` / `brIf` / `ret` / `trap` / `assume`), when the emitter
compiles it, every return or trap of the function under `Clever/Backend/WasmProofs/Src.lean`
(Flow's semantics, a reading of `IR.lean` and the interpreter as `ValidateSem` is) is a return
or trap of the emitted function under `Clever/Backend/WasmSem.lean` (a total semantics of the
Wasm 2.0 subset), with the same values and the same memory, for every call oracle, every
argument list of the parameters' types and every memory of at most 4 GiB. It covers
instruction selection (including offset folding, `addrBase_run`, and the four multiplies,
`mulhi64_run`), stackification (`stackify_fref`) and coalescing (`coalesce_fref`); the last
two hold for every function, in the fragment or not (vectors, calls, bulk memory, frames,
the heap helpers). `Clever/Backend/WasmProofs/Base.lean` lifts per-function refinement to
whole modules (`modCall_ref`).

Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`,
and the emitter has no `partial def`. Check:

```sh
lake build clever Clever.Backend.WasmSound
lake env lean proofs/wasm_audit.lean        # every theorem of the six proof modules
```

Not proved: the encoder; selection outside the fragment; the Flow pipeline before the
emitter; that `Src` agrees with the interpreter (both read the same definitions, `binNat`,
`notNat`, `sextNat`, but no theorem links them).
`CLEVER_WASM_DIRECT_REPORT=1 clever wasm F --direct -o out.wasm` lists the functions of a
module that are in the fragment.
