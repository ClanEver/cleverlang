# Wasm backend comparison and bottlenecks

Sections up to "How to pursue a win over Rust" are the investigation recorded on the original
`perf/scalar-range` branch for the canonical `examples/poseidon2.clv`; its diagnostic builds
were made by hand and were not re-run. "Re-run on track/perf" at the end adds fresh numbers
from a committed script, including the noncanonical `examples/poseidon2_lazy.clv`, measured
before and after rebasing `track/perf` onto `main` `caef766`.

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
