# `clever wasm --direct`: the verified Wasm 2.0 emitter

`clever wasm F --direct -o out.wasm` compiles Clever to WebAssembly with no clang, no LLVM and
no wasm-opt. `clever wasm` without `--direct` is unchanged: the LLVM route (wasm32 C linked by
clang) stays the default and the consensus route of SPEC-v3 §0.4. The decision to bring a
direct emitter back is recorded in SPEC-v3 §0.4 (amendment of 2026-11-22) and §15.

## What it is

| Step | File | What it does | Proved |
|---|---|---|---|
| Flow | `Clever/Driver.lean` (`toFlowWasmDirect`) | small literal loops expanded at every depth (as on the LLVM route, so fixed arrays become scalars), the wasm-only optimizer steps of the `.wasm` pipeline (helper flattening, selects, if-conversion), hardware-intrinsic reference bodies inlined; legalized by `Legalize.legalizeWasmDirect`: `mulhiU 64` kept, 128-bit `Vec`s kept as `v128` when they all map to `simd128` and the module computes on whole vectors more than it moves lanes (`vecWorthIt`), else scalarized; last, self tail calls become loops (`Clever/Flow/TailRec.lean`, what LLVM's tail-recursion elimination does on the LLVM route, so a recursion as deep as the interpreter runs does not overflow V8's stack) | tested |
| 1. selection | `Clever/Backend/WasmIsel.lean` | Flow → the Wasm syntax of `WasmSem.lean`: native `i64`, `mulhiU 64` as four 32×32→64 multiplies inline (never `__multi3`), `Addr` offsets folded into `memarg`s (`i64.load offset=N`), 128-bit vectors as `v128` ops, bulk memory for block copies and fills, sign extension | on the scalar fragment |
| 2. stackification | `Clever/Backend/WasmPasses/Stackify.lean` | `E; local.set t; Q; local.get t` → `Q; E; local.tee t` (expression trees on the operand stack), then dead tees removed, then `set x; get x` → `tee x` | for every function |
| 3. coalescing | `Clever/Backend/WasmPasses/Coalesce.lean` | locals live in one instruction list share typed slots (greedy interval colouring per nesting depth); a checker validates the renaming (what a branch to a `block` must leave is the meet of what the branches to it leave, `blockTarget`) and falls back to none | for every function |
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

Coalescing is what keeps the large crypto functions within V8's limit of 50,000 locals per
function. A block that sets a result and exits by `br` (an inlined helper's `return`) is
checked against the meet of the ownerships at its branches (`blockTarget`), so the checker
accepts such functions; before, it took a block's entry ownership as the target and fell
back to no coalescing on them. Largest function, without passes
(`CLEVER_WASM_DIRECT_PASSES=0`) and with them: SHA-256 6,114 and 535 locals, SHA-512 8,715
and 770, Ed448 52,284 (`Ed448Fp.sqrt`, 53 with the passes) and 589. Without the passes four
Ed448 functions exceed 50,000 and V8 rejects the module. With them the largest function of
any `lib/crypto` module has 1,495 locals (`Bls12G2.mulGlv`).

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
emitter, including `Flow.TailRec` (`emitWasm_sound` is about the Flow after it); that `Src`
agrees with the interpreter (both read the same definitions, `binNat`,
`notNat`, `sextNat`, but no theorem links them).
`CLEVER_WASM_DIRECT_REPORT=1 clever wasm F --direct -o out.wasm` lists the functions of a
module that are in the fragment.

## Tests

`env CLEVER_TV=strict python3 tools/difftest.py --targets interp,wasm,wasm-direct --no-cache`
on 2026-11-22: wasm-direct has no mismatch and no timeout. Of the 258 programs with calls
on the compiled targets, 241 pass on wasm-direct (among them the 18 `lib/crypto` modules
that have such calls, the heap and `lib/std` cases, `poly_generic_rec` with its `k = 10000`
recursion), 15 are a skip there, every one for a float primitive (`f32.add`, `f64.fromu64`,
`f64.toBits`, ...), and the two below fail. The other 594 have no compiled
calls on either wasm route (584 `err_` cases, which only `clever check` runs, and ten with
interpreter-only expectations, among them `lib/crypto/bn254.clv`, whose code
`tests/cases/bn254_*` run on wasm-direct). Two
programs, `tests/cases/gpu_flt.clv` and `gpu_reduce.clv`, fail on wasm and wasm-direct alike
because strict translation validation rejects a GPU reduce kernel (`maxGpu1`, `minGpu1`:
"branch conditions differ"); `clever c` rejects them the same way, so it is the shared
optimizer and validator, not either wasm route. Without `CLEVER_TV=strict` both pass on
interp, C, wasm and wasm-direct.

## Measurements

`bench/wasm_direct/run.sh` (2026-11-22, Apple silicon, Node v24.14.1 / V8 13.6, one process,
the builds alternating, 15 rounds of about 150 ms, the median time per call; every build's
outputs compared after every round). Rust: the pinned crates of the native benchmarks
built for `wasm32-unknown-unknown` (release, fat LTO), with the crate's defaults and with
`-C target-feature=+simd128`: RustCrypto `sha2` 0.11.1 (its portable backend on wasm),
`blake2b_simd` 1.0.3, RustCrypto `sha3` 0.10.8, the dalek crates (x25519-dalek 3.0.0,
ed25519-dalek 3.0.0), libcrux-ml-kem 0.0.11 (its portable instantiation), Plonky3
p3-goldilocks 0.8.0. The `lib/std` rows (bench/hashmap, bench/vec, 10^5 elements) have no
wasm Rust build. A ratio below 1 means the direct emitter is faster.

| Workload | direct | LLVM route | Rust (default) | Rust (+simd128) | direct / LLVM (rounds direct won) | direct / best Rust |
|---|---:|---:|---:|---:|---:|---:|
| poseidon2 perm (lazy) | 1,441 ns/perm | 1,558 ns/perm | 1,281 ns/perm | 2,190 ns/perm | 0.924 (15/15) | 1.125 |
| sha256 1 MiB | 383 MiB/s | 538 MiB/s | 573 MiB/s | 566 MiB/s | 1.408 (0/15) | 1.498 |
| sha256 1 KiB | 355 MiB/s | 500 MiB/s | 531 MiB/s | 521 MiB/s | 1.408 (0/15) | 1.496 |
| sha256 64 B | 176 MiB/s | 249 MiB/s | 251 MiB/s | 247 MiB/s | 1.420 (0/15) | 1.427 |
| sha256_portable 1 MiB | 527 MiB/s | 485 MiB/s | – | – | 0.920 (15/15) | – |
| sha512 1 MiB | 746 MiB/s | 908 MiB/s | 904 MiB/s | 848 MiB/s | 1.216 (0/15) | 1.211 |
| sha512 1 KiB | 653 MiB/s | 786 MiB/s | 784 MiB/s | 735 MiB/s | 1.206 (0/15) | 1.201 |
| sha512 64 B | 296 MiB/s | 371 MiB/s | 346 MiB/s | 332 MiB/s | 1.255 (0/15) | 1.172 |
| sha512_portable 1 MiB | 813 MiB/s | 719 MiB/s | – | – | 0.884 (15/15) | – |
| blake2b-512 1 MiB | 1,281 MiB/s | 1,530 MiB/s | 1,558 MiB/s | 1,556 MiB/s | 1.195 (0/15) | 1.216 |
| blake2b-512 1 KiB | 1,211 MiB/s | 1,473 MiB/s | 1,514 MiB/s | 1,514 MiB/s | 1.216 (0/15) | 1.249 |
| sha3-256 1 KiB | 784 MiB/s | 796 MiB/s | 819 MiB/s | 817 MiB/s | 1.015 (0/15) | 1.044 |
| keccak-f[1600] | 164 ns | 158 ns | – | – | 1.036 (0/15) | – |
| x25519 scalar mult | 57.6 µs | 51.6 µs | 37.5 µs | 37.9 µs | 1.115 (0/15) | 1.538 |
| ed25519 verify (64 B) | 83.4 µs | 62.3 µs | 37.3 µs | 37.7 µs | 1.338 (0/15) | 2.230 |
| ml-kem-768 keygen | 18.9 µs | 17.3 µs | 16.9 µs | 12.3 µs | 1.090 (0/15) | 1.537 |
| ml-kem-768 encaps | 21.9 µs | 19.6 µs | 20.2 µs | 15.5 µs | 1.121 (0/15) | 1.415 |
| ml-kem-768 decaps | 28.0 µs | 24.4 µs | 25.5 µs | 18.3 µs | 1.152 (0/15) | 1.531 |
| HashMap insert 1e5 | 2.44 ms | 2.19 ms | – | – | 1.119 (0/15) | – |
| HashMap lookup 1e5 | 3.69 ms | 3.11 ms | – | – | 1.185 (0/15) | – |
| Map (B+tree) insert 1e5 | 6.93 ms | 10.82 ms | – | – | 0.638 (15/15) | – |
| Buf<Rec> sortBy 1e5 | 4.08 ms | 2.39 ms | – | – | 1.712 (0/15) | – |
| Buf<String> sort 1e5 | 22.05 ms | 13.45 ms | – | – | 1.639 (0/15) | – |
| Map<String,Buf> insert 1e5 | 11.55 ms | 9.89 ms | – | – | 1.170 (0/15) | – |

The direct emitter wins on Poseidon2, the portable SHA-2 code and the B+tree `Map`, and is
within 4% on SHA-3 and Keccak. Its largest gaps:
* `sha256` / `sha512` (the hardware-intrinsic exports): their reference bodies, inlined, are
  slower here than `sha256_portable` / `sha512_portable` (383 against 527 MiB/s); LLVM
  makes the intrinsic bodies the faster ones;
* the sorts of `lib/std` (1.6-1.7x; not analysed yet);
* Ed25519 verification (1.34x), X25519 and ML-KEM (1.09-1.15x).
Rust is ahead of both Clever routes on SHA-2, BLAKE2b, the curves and ML-KEM (libcrux is
fastest with `+simd128`); `+simd128` makes the Plonky3 Poseidon2 slower. Modules are
1.3-4.4x the LLVM route's size.

Compile time (`clever wasm` with and without `--direct`, the slowest `lib/crypto` modules,
seconds, one run each): ecdsa 37.1 / 32.9 (LLVM), bls12381 32.3 / 21.3, groth16 33.0 / 20.2,
bn254 30.3 / 11.3, montfield 11.1 / 16.4, vesta 6.0 / 12.4, ed448 3.6 / 4.7, x448 2.2 / 2.8.
On ecdsa the two passes take about 10 s of the 37 (28 s with `CLEVER_WASM_DIRECT_PASSES=0`).
