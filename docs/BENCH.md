# Poseidon2 benchmark: Clever vs Rust (wasm and native)

Workload: Poseidon2, width 12 over Goldilocks, bit-exact with
`qp-poseidon-core 3.1.0`. `f(N)` starts from the state `[0, 1, ..., 11]`,
applies N chained permutations, and returns the xor of the 12 canonical
output elements. N = 100000.

| Side | Function | Source |
|---|---|---|
| Clever | `perm_chain_xor_fast` (uses `permuteFast`, unrolled linear layers) | `examples/poseidon2.clv` |
| Clever | `perm_chain_xor` (uses `permute`, the reference-shaped loops) | `examples/poseidon2.clv` |
| Rust | `perm_chain_xor` (`Poseidon2::permute_mut`) | `tools/rust-baseline/src/lib.rs` |
| Rust | `quantus-oracle perm N` (the same crate, its own timer) | `quantus/oracle` |

## Machine and toolchains

- Apple M5 Max, macOS 27.3 (26C5035r)
- Clever at `main` e12f5bb (Lean 4.34.0); `clever wasm` and `clever c`
- Apple clang 21.0.0 (clang-2100.3.34.2): Clever C built with `-std=c11 -O3`
- Node v24.14.1 runs both wasm modules
- rustc / cargo 1.98.1 (pinned in `tools/rust-baseline/rust-toolchain.toml`;
  the oracle binary was built with the same rustc), `opt-level = 3`, fat LTO,
  `codegen-units = 1`, `panic = "abort"`, default target CPU. Targets:
  `wasm32-unknown-unknown` (cdylib) and `aarch64-apple-darwin` (staticlib).

## Method

```
tools/rust-baseline/bench.sh          # N = 100000, REPS = 5
tools/rust-baseline/bench.sh 1000000  # other N
```

The script builds `clever`, emits `clever wasm` and `clever c` from
`examples/poseidon2.clv`, builds the Rust crate for both targets with
`--locked`, and links Clever's object and the Rust staticlib into the same
C driver (`driver.c`, `clang -O2`, `CLOCK_MONOTONIC`). Wasm runs under Node
through `bench.mjs` (`process.hrtime.bigint()`, no imports).

Every run is a fresh process: one untimed warm-up call of `f(N)` (so V8 has
tiered up to TurboFan), then one timed call. Five rounds run every target in
turn, so a slow stretch on the machine hits all targets rather than all runs
of one. The table shows the median of the five timed calls. The oracle row
uses the oracle's own timer around the same loop. The script exits 1 unless
every xor agrees with the oracle's (or with Rust native's when there is no
oracle).

## Results

Measured 2026-11-09. The ratio column compares each row with Rust on the
same target.

```
Poseidon2 width 12, N = 100000 chained permutations from [0..11], median of 5
target                                   median ms   ns/perm  vs rust  xor
wasm   clever perm_chain_xor_fast           605.61    6056.1    2.65x  4139566418512165789 ok
wasm   clever perm_chain_xor                834.30    8343.0    3.65x  4139566418512165789 ok
wasm   rust   perm_chain_xor                228.53    2285.3    1.00x  4139566418512165789 ok
native clever perm_chain_xor_fast            89.21     892.1    1.31x  4139566418512165789 ok
native clever perm_chain_xor                256.77    2567.8    3.76x  4139566418512165789 ok
native rust   perm_chain_xor                 68.21     682.1    1.00x  4139566418512165789 ok
native rust   oracle perm N                  69.03     690.3    1.01x  4139566418512165789 ok
```

| Target | Clever fast | Clever ref | Rust | Clever fast / Rust |
|---|---:|---:|---:|---:|
| wasm (Node 24) | 6056 ns/perm | 8343 ns/perm | 2285 ns/perm | 2.65x |
| native (clang -O3 / rustc) | 892 ns/perm | 2568 ns/perm | 682 ns/perm | 1.31x |

All seven xors are bit-identical, and they equal the oracle's.
`perm_chain_xor(1000)` also equals the xor of the `perm 1000` line in
`ref/poseidon2_perm_vectors.txt` (7053248924285007583). The crate's
`cargo test` checks all four lines of that file.

### Noise

Other jobs were running on the machine (load average 4 to 6). Over the
six invocations of the script at N = 100000, the medians moved by:

- Clever wasm fast: 5650 to 6200 ns/perm
- Clever wasm ref: 7790 to 8720 ns/perm
- Clever C fast: 849 to 892 ns/perm
- Rust native: 680 to 693 ns/perm
- Rust wasm: 2245 to 2290 ns/perm

Two invocations ran slow on one target each. The first gave 1091 for Clever
C fast and 1254 for Rust native, and a later one gave 4695 for Rust wasm.
Both came from early versions of the script, which ran all five calls of a
target in one process. The script now runs fresh, interleaved processes.
Those two outliers are left out of the ranges above.

The ratios held to about ±10%. In this run the Rust staticlib and the oracle
binary agree to within 1.2%. That suggests the shared C driver adds no
measurable overhead.

## Observations

- On native, `permuteFast` comes within 1.31x of Rust. The C still has 41
  runtime check sites.
- The gap on wasm is wider: 2.65x, against 1.31x on native. A static count of
  instructions (from `wasm-objdump -d`) in the two modules:

  | Instruction | Clever | Rust |
  |---|---:|---:|
  | `call` | 84 | 20 |
  | `unreachable` (traps) | 61 | 0 |
  | `local.get` | 1175 | 615 |
  | `local.set` | 653 | 19 |
  | `local.tee` | 18 | 301 |
  | `i64.load` | 79 | 64 |
  | `i64.store` | 100 | 41 |
  | `i32.shl` (index scaling) | 102 | 1 |
  | `i64.mul` | 15 | 20 |

  The Clever module calls small functions instead of inlining them, keeps
  bounds and overflow checks, and computes array addresses explicitly. The
  `mulHi` legalization (no i128 on wasm) is common to both: Rust's u128
  multiply also lowers to 64-bit pieces. Inlining, check elimination and
  address folding in the wasm path look like the levers. The C path gets
  these from clang.
- `perm_chain_xor` (the reference-shaped `permute`) is 2.9x slower than
  `permuteFast` natively and 1.4x slower on wasm.

## With the Flow optimizer

`clever c` and `clever wasm` now run `Flow.Optimize` by default (see
[OPTIMIZER.md](OPTIMIZER.md)). The same script on `track/perf`, rebased onto
`main` `caef766`, `SKIP_BUILD=1 tools/rust-baseline/bench.sh`, measured
2026-11-09 at load average about 2.5:

```
Poseidon2 width 12, N = 100000 chained permutations from [0..11], median of 5
target                                   median ms   ns/perm  vs rust  xor
wasm   clever perm_chain_xor_fast           556.05    5560.5    2.52x  4139566418512165789 ok
wasm   clever perm_chain_xor                820.33    8203.3    3.72x  4139566418512165789 ok
wasm   rust   perm_chain_xor                220.38    2203.8    1.00x  4139566418512165789 ok
native clever perm_chain_xor_fast            74.00     740.0    1.11x  4139566418512165789 ok
native clever perm_chain_xor                221.26    2212.6    3.32x  4139566418512165789 ok
native rust   perm_chain_xor                 66.56     665.6    1.00x  4139566418512165789 ok
native rust   oracle perm N                  67.04     670.4    1.01x  4139566418512165789 ok
```

These ratios come from a different run than the table above, so the change
(native 1.31x -> 1.11x, wasm 2.65x -> 2.52x) is indicative only. The
same-run optimizer effect, `--no-opt` against optimized, is in
OPTIMIZER.md: about 0.86x-0.89x of the baseline time natively and
0.96x-0.98x on wasm. The direct wasm backend remains the main gap; the
noncanonical-field experiment in
[LAZY-FIELD-EXPERIMENT.md](LAZY-FIELD-EXPERIMENT.md) and the backend
comparison in [WASM-PERFORMANCE.md](WASM-PERFORMANCE.md) cover it.
