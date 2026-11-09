# Wasm backend comparison and bottlenecks

Sections up to "How to pursue a win over Rust" are the investigation recorded on the original
`perf/scalar-range` branch for the canonical `examples/poseidon2.clv`; its diagnostic builds
were made by hand and were not re-run. "Re-run on track/perf" at the end adds fresh numbers
from a committed script, including the noncanonical `examples/poseidon2_lazy.clv`, measured
before and after rebasing `track/perf` onto `main` `caef766`. "Closing the direct-backend gap" at the end
describes the `perf/direct-wasm` compiler changes that put the direct backend ahead of the
LLVM route; the conclusions about LLVM above predate them.

before and after rebasing `track/perf` onto `main` `caef766`. The last section, "The LLVM
route as a backend", covers `clever wasm --via-c`, which replaces the hand-built LLVM builds
used here and is faster than Rust on both sources (0.81x-0.86x in the quietest runs).

Measured locally on Apple M5 Max, Node v24.14.1, Rust 1.98.1, Clang -O3. All builds
compute the same 100,000 chained Poseidon2 permutations from [0..11]. Seven warmed Wasm
samples alternate build order within one Node process; module instantiation is outside
measurement. Native values are medians of seven samples after warmup. No per-permutation
JavaScript calls, serialization, network or host imports occur inside the timed loop.

| Build | Median per permutation |
|---|---:|
| Rust native, qp-poseidon-core 3.1.0, release + LTO | 664.8 ns |
| Clever native, C + Clang -O3 | 734.1 ns |
| Rust Wasm, same crate, release + LTO | 1,871.8 ns |
| Clever direct Wasm | 5,355.8 ns |
| Clever generated C -> Clang/LLVM -> Wasm | 2,078.0 ns |

The native gap to Rust is about 10%; the LLVM-Wasm gap is about 11%. Direct emission
adds about a 2.58x penalty compared with compiling the same generated C through LLVM.
This comparison supports LLVM as the near-term performance path, while direct emission
remains an experimental backend. This investigation does not change the compiler default.

## What consumes time

Node CPU sampling of direct Clever Wasm attributes 42.85% of samples to `mul`, 30.43% to
`intLinearFast`, 5.98% to `extLinearFast`, 5.49% to `reduce128`, 5.37% to `permuteFast`,
5.35% to `add` and 3.96% to `canon`. Inlined operations can be attributed to their caller;
these are function-level samples, not an instruction-level breakdown.

A permutation has 118 S-boxes, four field multiplications per S-box, and 22*12 diagonal
products: 736 wide products. Native output uses `mul` and `umulh` for the low and high
halves of a 64x64 product. The direct Wasm backend emits one low multiply plus four
32-bit-half multiplies, masks, shifts and carry additions. Its `mul` body has five i64.mul,
four i64.and, six i64.shr_u and five i64.add instructions, before reduction. Its local.get/set
instructions are Wasm local accesses, not evidence of hardware stack spills.

Instrumented execution over 1,000 permutations counts, per permutation: 472 `mul` calls,
866 `reduce128`, 394 `reduceW`, 118 `exp7`, about 924 `canon`, 22 `intLinearFast` and
9 `extLinearFast`. V8 inlines some of these semantic helper calls. LLVM can optimize and
schedule across larger arithmetic regions before Wasm emission; the direct pipeline currently
retains more fragmented arithmetic and control flow. The LLVM route's measured improvement
establishes the backend cost, but does not assign a precise fraction to each missing pass.

## Diagnostic counterfactuals

These modified Wasm artifacts were used only to isolate costs; they are not compiler changes
or recommendations to disable safety checks. All 12 output lanes were checked against Rust
at 0,1,3,10,100,1000 permutations; every timed 100,000 chain XOR also matched.

| Diagnostic build | Median |
|---|---:|
| Direct, unchanged | 5,355.8 ns |
| Remove allocation zeroing | 5,323.2 ns |
| Remove trap-only guards | 5,321.0 ns |
| Binaryen optimization with aggressive helper inlining | 4,636.6 ns |

Zeroing writes about 1,728 bytes per permutation in nine buffer initializations, but removing
it saves less than 1% in the controlled run. Removing 49 static trap-only guards also saves
less than 1%. Aggressive helper inlining helps about 13%, but is insufficient to reach the
LLVM route. Generic check deletion or memset optimization is therefore not the leading fix
for this particular workload. There is no U128 division helper in this generated module;
the compiler's generic 128-iteration divider is not involved in this benchmark.

## Verification and reproducibility

Raw samples are in `wasm-comparison.json`. The minimal Rust native/Wasm wrapper is in
`tests/perf/poseidon-rust`; its only dependency is pinned qp-poseidon-core = 3.1.0.
Build it offline with Cargo --release for native and wasm32-unknown-unknown. The exports
are `perm_chain_xor_fast(n)` and `perm_chain_out_fast(n,i)`, matching Clever's signatures.
The native wrapper takes N and an optional repeat count (1 for each external sample).

The diagnostic LLVM-Wasm build compiles Clever's generated C using:

    clang --target=wasm32 -O3 -ffreestanding -nostdlib -Wl,--no-entry \
      -Wl,--export=perm_chain_xor_fast -Wl,--export=perm_chain_out_fast \
      program.c "$(rustc --print target-libdir --target wasm32-unknown-unknown)"/libcompiler_builtins-*.rlib \
      -o program.wasm

It links the installed Rust toolchain's compiler-builtins archive for __multi3; no JavaScript
implementation or timed host crossing is used. The same high-level Clever source and emitted
C are used for native and LLVM-Wasm. All five primary/optimized diagnostic Wasm variants
matched every checked output lane. These are local workload-specific measurements.

## How to pursue a win over Rust

First use comparable LLVM-backed pipelines. Reproduce Rust's noncanonical Goldilocks
representation with proved arithmetic contracts: Clever currently normalizes more often,
while the Rust crate deliberately permits raw u64 representatives and normalizes at output.
That primarily closes the remaining gap; Rust already uses this technique.

Then target arithmetic transformations beyond that baseline: fuse modular operations with
proved accumulation bounds, keep small linear-layer accumulators at their actual needed
width, and specialize reductions and carry sequences per target. Whole-kernel scheduling
can overlap independent lane products. Each candidate needs equivalence checking and separate
native/Wasm measurements: a native win based on umulh need not survive Wasm legalization.
Batch SIMD/GPU throughput is a separate benchmark from this dependent permutation chain and
must be compared with equally batched Rust. Rust can express the same transformations;
Clever's potential advantage is automating them with proofs, not an inherent Lean speed bonus.

## Re-run on track/perf

`python3 tools/bench_wasm_backends.py` (Node v24.14.1, Homebrew clang 23.1.4 for wasm32,
Rust 1.98.1; 100,000 chained permutations, nine samples alternating in one Node process;
medians; all 12 lanes of every module checked against Rust first). Raw data:
[rerun/wasm-backends.json](rerun/wasm-backends.json). Sizes are unstripped module bytes and
are identical in all three runs. Post-rebase #1 ran at load average about 8, #2 at about 3.

| Build | Pre-rebase | vs Rust | Post-rebase #1 | vs Rust | Post-rebase #2 | vs Rust | Bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Rust Wasm, default fixture build | 1,927.6 ns | 1.000x | 2,006.5 ns | 1.000x | 1,926.5 ns | 1.000x | 27,615 |
| poseidon2, direct, `--no-opt` | 5,699.4 ns | 2.957x | 5,879.4 ns | 2.930x | 5,789.1 ns | 3.005x | 8,765 |
| poseidon2, direct, optimized | 5,522.8 ns | 2.865x | 5,743.6 ns | 2.862x | 5,656.4 ns | 2.936x | 10,570 |
| poseidon2, C -> LLVM -O3 | 2,151.0 ns | 1.116x | 2,203.8 ns | 1.098x | 2,199.4 ns | 1.142x | 15,530 |
| poseidon2, C -> LLVM -O3, inline-threshold=100 | 2,150.2 ns | 1.115x | 2,200.8 ns | 1.097x | 2,200.2 ns | 1.142x | 15,530 |
| poseidon2_lazy, direct, `--no-opt` | 2,799.1 ns | 1.452x | 2,985.5 ns | 1.488x | 2,849.6 ns | 1.479x | 6,315 |
| poseidon2_lazy, direct, optimized | 2,604.3 ns | 1.351x | 2,693.3 ns | 1.342x | 2,661.1 ns | 1.381x | 7,803 |
| poseidon2_lazy, C -> LLVM -O3 | 1,992.9 ns | 1.034x | 2,046.4 ns | 1.020x | 2,026.7 ns | 1.052x | 44,951 |
| poseidon2_lazy, C -> LLVM -O3, inline-threshold=100 | 1,865.0 ns | 0.968x | 1,906.6 ns | 0.950x | 1,899.7 ns | 0.986x | 12,967 |

The recorded ratios for the canonical source reproduce: direct wasm 2.86x-2.94x Rust
(recorded 5,355.8 / 1,871.8 = 2.86x), LLVM wasm 1.10x-1.14x (recorded 2,078.0 / 1,871.8 =
1.11x). Absolute times are 3-7% higher on a shared machine. The ordering is the same in all
three runs; the only Clever module ahead of Rust is the lazy source through LLVM with the
inlining threshold (0.950x-0.986x).

New finding: the field formulation matters much more for the direct backend than for LLVM.
Switching to the noncanonical source makes direct wasm **2.1x faster** (5,522.8 -> 2,604.3 ns
pre-rebase, 5,656.4 -> 2,661.1 ns post-rebase #2), versus 1.08x-1.16x through LLVM. A likely
cause, not yet profiled: the canonical field code is branchy (`if` on carries and borrows,
`canon` after every operation), which LLVM can if-convert, whereas the direct backend emits
Flow branches as wasm `if`s; the noncanonical code computes carries arithmetically. The direct
backend stays 1.34x-1.38x behind Rust on the lazy source; the remaining gap is the 64x64
multiply legalization and helper-call overhead described above, which the Flow optimizer does
not address (7-10% less time here).

## Closing the direct-backend gap (perf/direct-wasm)

Five compiler changes, all in Lean and all wasm-only (the C output is byte-identical, and
`--no-opt` output, C and wasm, is byte-identical to `track/perf`'s compiler for all 37
non-error programs). No check is disabled and no generated code is patched; the only checks
that disappear are those the existing interval folder decides once constant indices are
visible.

1. **Scalar helper flattening** (`Optimize.inlineScalars`). V8 inlines wasm calls only
   within a budget of about twice the caller's size, so most `mulRaw`/`reduceRaw` calls stayed
   calls (`node --trace-wasm-inlining` shows "not enough inlining budget"). Helpers without
   pointer parameters, stack memory or loops whose single `ret` ends the body are now
   inlined callee first as straight-line code, up to 48 Flow instructions after their own
   flattening (so `exp7Raw` stays one call per S-box and the module stays small).
2. **Innermost loop expansion for wasm** (`Lower`, `unrollInnermost`). Literal loops of at
   most 16 iterations are expanded, as on C, but only innermost ones. This exposes the
   linear layers' 12-lane `U128` buffer to scalar replacement and makes lane indices
   constant. Expanding the nested round loops too (C's policy) gave a 144 KB module.
3. **Shorter 64x64 high product** (`Legalize.mulhiLimb`). The middle column is accumulated
   in two non-overflowing steps (`t = ah*bl + (ll >> 32)`, `u = al*bh + (t & M)`,
   `hi = ah*bh + (t >> 32) + (u >> 32)`): 4 mul, 3 and, 5 shr, 4 add instead of 4/4/6/5,
   and three multiplies for a square. `--no-opt` keeps the old expansion.
4. **Selects for boolean products** (`foldBody`). `zext(c) * y` becomes `select c y 0`,
   which removes a multiply from every carry fixup of the noncanonical field
   (`(s < a).toU64() *% EPSILON`).
5. **If-conversion** (`Optimize.ifConvert`). An `ite` whose arms are at most 12 pure,
   non-trapping instructions plus trap guards runs both arms and ends in one `select` per
   written slot; each guard is re-guarded by its arm's condition, so it traps exactly when it
   did before. Arms with `udiv`/`urem`, variable shifts, memory or calls keep their branch.

`tests/cases/wasm_speculation.clv` (with a Python model) and `Clever/Tests/Optimize.lean`
cover these shapes, including arms that must not be speculated.

### Result

`python3 tools/bench_wasm_backends.py` at the final commit, run twice back to back (load
average 31-51 from other jobs, so absolute times are 1.7-2x the quiet-machine numbers above;
ratios are from the same alternating run). Raw data:
[rerun/direct-wasm-backends-1.json](rerun/direct-wasm-backends-1.json),
[rerun/direct-wasm-backends-2.json](rerun/direct-wasm-backends-2.json).

| Build | Run 1 | vs Rust | Run 2 | vs Rust | Bytes |
|---|---:|---:|---:|---:|---:|
| Rust Wasm, default fixture build | 3,175.8 ns | 1.000x | 3,971.8 ns | 1.000x | 27,615 |
| poseidon2, direct, `--no-opt` | 7,694.5 ns | 2.423x | 9,884.1 ns | 2.489x | 8,765 |
| poseidon2, direct, optimized | 3,225.3 ns | **1.016x** | 3,949.6 ns | **0.994x** | 46,719 |
| poseidon2, C -> LLVM -O3 | 3,441.2 ns | 1.084x | 4,477.8 ns | 1.127x | 15,530 |
| poseidon2, C -> LLVM -O3, inline-threshold=100 | 3,440.9 ns | 1.083x | 4,272.0 ns | 1.076x | 15,530 |
| poseidon2_lazy, direct, `--no-opt` | 4,605.8 ns | 1.450x | 5,313.1 ns | 1.338x | 6,315 |
| poseidon2_lazy, direct, optimized | 2,585.6 ns | **0.814x** | 3,060.3 ns | **0.770x** | 19,466 |
| poseidon2_lazy, C -> LLVM -O3 | 3,418.2 ns | 1.076x | 4,333.3 ns | 1.091x | 44,951 |
| poseidon2_lazy, C -> LLVM -O3, inline-threshold=100 | 3,253.8 ns | 1.025x | 3,884.7 ns | 0.978x | 12,967 |

Before these changes the optimized direct builds were 1.34x-1.38x (lazy) and 2.86x-2.94x
(canonical) Rust. Now the direct backend is the fastest Clever wasm route for both sources:

- **Noncanonical source: 0.77x-0.81x Rust**, ahead of Rust and of the LLVM route in every run
  (four more runs before the last commit, which changed only `--no-opt`, gave
  0.772x-0.862x).
- **Canonical source: a tie with Rust**, 1.016x and 0.994x here; 0.949x-1.009x in four
  earlier runs of the same optimized module. It is 5-10% ahead of the canonical LLVM route.
- `tools/rust-baseline/bench.sh` (canonical, fresh process per sample, load average 49)
  agrees: `perm_chain_xor_fast` 3,517.2 ns vs Rust 3,990.7 ns (0.88x).

The modules are larger: the canonical one is 46.7 KB (Rust 27.6 KB) because helpers with
if-converted arms are flattened into callers; the noncanonical one is 19.5 KB.

Caveats: one kernel (Poseidon2, dependent chain), one engine (V8 in Node 24), one machine
(Apple M5 Max), measured on a loaded machine. The LLVM route does not get changes 1-5
(they are wasm-only; LLVM has its own equivalents) and is unchanged from `track/perf`.

### Effect of each change

`k*` are direct-wasm modules built at each commit in order; `lo-*` is the final compiler with
one change reverted. Same alternating Node run per source and run (9 samples, 100,000
permutations; load average 17-26). Raw medians:
[rerun/direct-wasm-ablation.json](rerun/direct-wasm-ablation.json).

| Build | lazy run 3 | lazy run 4 | canonical run 3 | canonical run 4 |
|---|---:|---:|---:|---:|
| Rust Wasm | 1.000x | 1.000x | 1.000x | 1.000x |
| LLVM, inline-threshold=100 | 0.990x | 0.942x | 1.086x | 1.026x |
| k0: `track/perf` | 1.384x | 1.291x | 2.395x | 2.193x |
| k1: + scalar flattening | 1.257x | 1.269x | 2.082x | 1.890x |
| k2: + innermost expansion | 1.148x | 1.125x | 1.857x | 1.741x |
| k3: + shorter mulhi | 1.131x | 1.045x | 1.812x | 1.735x |
| k4: + boolean selects | 0.824x | 0.769x | 1.833x | 1.723x |
| k5: + if-conversion (final) | 0.862x | 0.774x | 1.009x | 0.989x |
| final without scalar flattening | 1.232x | 1.107x | 1.529x | 1.413x |
| final without innermost expansion | 0.999x | 0.926x | 1.204x | 1.167x |
| final without shorter mulhi | 0.866x | 0.755x | 1.008x | 0.989x |
| final without boolean selects | 1.188x | 0.962x | 1.020x | 1.074x |
| final without if-conversion | 0.843x | 0.752x | 1.823x | 1.744x |

- Scalar flattening is worth 25-45% when removed from the final build; added first it gave
  only 2-13%, because V8 had already inlined part of it.
- Innermost expansion is worth 15-20% on both sources. Expanding loops *without* flattening
  first was a loss (1.37x -> 1.43x Rust in an earlier run): the bigger callers exhausted
  V8's inlining budget.
- Boolean selects are the largest single gain on the noncanonical source (k3 -> k4: 27%,
  26%) and do nothing for the canonical one, which has no such products.
- If-conversion is the largest gain on the canonical source (k4 -> k5: 45%, 43%). On the
  noncanonical source it is neutral to slightly negative (k4 -> k5 and the leave-one-out row
  are within 0.5-4% in its disfavour), within this machine's noise but consistently so.
- The shorter mulhi expansion helped by 1-7% when added (k2 -> k3) but removing it from the
  final build makes no measurable difference (-2% to +0.5%). V8 apparently schedules the two
  expansions equally well once everything else is in place; it is kept because it is fewer
  instructions and smaller code, not because of a measured speedup.

## The LLVM route as a backend: `clever wasm --via-c`

The LLVM numbers above came from compiling `clever c` output (which uses `unsigned __int128`)
with clang for wasm32 and linking Rust's compiler-builtins archive for `__multi3`.
`clever wasm --via-c` is the same idea as a real backend, with no outside runtime:

1. Flow is lowered as for C (small literal loops expanded), optimized, and legalized for
   wasm by `Legalize.legalizeWasmC`. That is the direct backend's legalization, except that it
   keeps `mulhiU 64` as one instruction. U128 still becomes `(lo, hi)` pairs, and 128-bit
   division still uses the Flow helper.
2. The C backend's `wasm32` dialect prints this as freestanding C. It has no `__int128`.
   Exports and imports are attributes, so the wasm names need not be C identifiers. It also
   defines its own `memcpy`/`memmove`/`memset`, because wasm MVP has no bulk memory.
3. clang links it with `-mcpu=mvp -mmultivalue` and the experimental-mv ABI, so the module
   has the direct backend's ABI and feature set. A U128 result is two `i64` results. The
   exports are the functions plus `memory`, `__heap_base` and `__data_end`.

The default optimization flags are plain `-O3`. `CLEVER_WASM_CFLAGS` replaces them.

### Why it is faster than the `__int128` route

The old route pays for one `__multi3` call per 64x64->128 multiply, and so does Rust: its
fixture module calls `__multi3` from 9 sites. LLVM has no wasm32 instruction for the high half
of a multiply. Worse, it recognizes the textbook expansion of the high half (four 32x32
multiplies) and folds it back into an `i128` multiply, which becomes a `__multi3` call again.

The `wasm32` dialect prints `mulhiU 64` as `clv_mulhi64`, the same four multiplies with an
empty `asm` on one input half. LLVM cannot see through the `asm`, so the multiplies stay
inline, straight-line `i64` code. The new modules contain no `__multi3` call. The old route's
modules have 16 call sites, which run on every field multiplication.

A `__multi3` defined over 64-bit halves in the prelude still covers the `i128` multiplies
LLVM introduces on its own. The case seen is the closed form of a summation loop in
`tests/cases/loops.clv`. The linker removes it when it is unused.

### Pitfalls found on the way

* `wasm-opt`: when Binaryen is on `PATH`, clang runs `wasm-opt -O3` after linking. That made
  the output depend on the machine. It also marked the module as using sign-ext and
  mutable-globals, and the earlier `__int128` numbers in this file were built with it.
  It did not help this route (lazy it100: 2,229.8 ns without it vs 2,236.0 ns with it, same
  run), so the route passes `--no-wasm-opt`.
* Loop expansion: lowering with C's small-loop expansion instead of keeping loops rolled, as
  the direct backend does, made `-O3` 7-11% faster on canonical and 8-20% faster on
  noncanonical Poseidon2 in two exploratory runs (load average about 18). It also makes the
  module 1.7x-1.9x larger. With the inlining threshold the canonical result was mixed
  (+1% and -4%).
* Inlining threshold: `-O3 -mllvm -inline-threshold=100` was the best setting for the
  `__int128` route. It is not the best here. In the three 100k runs below it is 9-13% slower
  on canonical Poseidon2 and ties on the noncanonical one (-1.2% to +0.4%), at the same size.
  So the default is plain `-O3`.

### Measurements

`python3 tools/bench_wasm_backends.py`: Node v24.14.1, Homebrew clang 23.1.4, rustc 1.98.1.
Every module is timed in one Node process with alternating order, after all 12 lanes of every
module are checked against Rust at chain lengths 0-1000. The values are medians.

The machine was shared: the 1-minute load average was 63, 38 and 24 at the start of the
three 100k runs, and 14 and 35 for the 1M runs. Rust's own median moved from 1,938 to
3,469 ns between runs. Only ratios within one run are meaningful. 100k #2 and #3 are the
quietest runs. Raw data: [rerun/wasm-llvm-backend.json](rerun/wasm-llvm-backend.json).

| Build | Bytes | 100k #1 | 100k #2 | 100k #3 | 1M #1 | 1M #2 |
|---|---:|---:|---:|---:|---:|---:|
| Rust wasm, default fixture build (ns) | 27,615 | 2,999.5 | 1,937.6 | 1,945.7 | 3,276.5 | 3,469.0 |
| poseidon2, direct `--no-opt` | 8,765 | 2.508x | 3.012x | 2.999x | 2.273x | 2.347x |
| poseidon2, direct | 10,570 | 2.401x | 2.939x | 2.931x | 2.197x | 2.375x |
| poseidon2, old `__int128` C route, it100 | 16,405 | 1.115x | 1.192x | 1.172x | 1.079x | 1.172x |
| poseidon2, `--via-c` -O3 it100 | 24,329 | 0.909x | 0.941x | 0.940x | 0.869x | 0.910x |
| **poseidon2, `--via-c` (-O3)** | 24,203 | **0.832x** | **0.855x** | **0.835x** | **0.776x** | **0.882x** |
| poseidon2_lazy, direct `--no-opt` | 6,315 | 1.386x | 1.469x | 1.463x | 1.263x | 1.409x |
| poseidon2_lazy, direct | 7,803 | 1.318x | 1.374x | 1.368x | 1.162x | 1.326x |
| poseidon2_lazy, old `__int128` C route, it100 | 13,811 | 0.987x | 1.040x | 1.040x | 0.980x | 1.096x |
| poseidon2_lazy, `--via-c` -O3 it100 | 10,846 | 0.802x | 0.814x | 0.817x | 0.738x | 0.830x |
| **poseidon2_lazy, `--via-c` (-O3)** | 10,840 | **0.812x** | **0.814x** | **0.814x** | **0.722x** | **0.865x** |

In the quiet runs, `--via-c` on the noncanonical source is 1,577.9 / 1,583.2 ns against Rust's
1,937.6 / 1,945.7 ns (0.814x). On the canonical source it is 1,655.8 / 1,625.0 ns
(0.855x / 0.835x). Unlike every earlier Clever build, the canonical source is now faster than
Rust. The two noisier 1M runs agree in direction: 0.72x-0.88x, with Clever ahead in all ten
`--via-c` cells.

The old `__int128` route without `wasm-opt` is 1.04x Rust on the lazy source in the quiet
runs. The 0.98x reported in LAZY-FIELD-EXPERIMENT.md was measured with clang's implicit
`wasm-opt`.

Caveats:
* One kernel, a dependent chain of scalar permutations.
* One engine (V8 in Node) and one machine.
* Rust is its default `wasm32-unknown-unknown` release build. A Rust build that avoids
  `__multi3` (for example by hand-writing the same split multiply) was not tried, and would
  likely close much of the gap: the win comes from the multiply lowering, not from anything
  Rust could not express.
* The `--via-c` module of the canonical source is 2.3x the size of the direct backend's
  output, though smaller than Rust's.
* The direct backend is still 2.9x (canonical) and 1.37x (lazy) behind Rust. Its own
  `mulhiU` expansion is the same four multiplies, so the remaining gap there is in code
  generation, not in the multiply algorithm.

Correctness:
* `tests/run.sh`, with and without `--no-opt`: 63/63 programs pass on interp, C, wasm,
  wasm-llvm and the Lean model. Every wasm-llvm module also passes `wasm-validate` with
  everything but multi-value disabled.
* `tools/difftest.py poseidon2 --targets wasm-llvm --oracle-perms 1,3,100,5000,100000,1000000`
  passes in both modes, against the Rust oracle up to 1,000,000 permutations for both sources.
* The fuzzer (`tools/fuzz/fuzz.py --count 2000 --jobs 8`, with wasm-llvm in the default
  targets next to interp, C -O0/-O2, C with ASan+UBSan and direct wasm) ran 2,000 programs
  and 24,282 calls, 11,461 of them trapping, with 0 failures.
