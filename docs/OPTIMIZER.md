# Flow optimizer (`Clever/Flow/Optimize.lean`)

First Lean optimizer for Clever Zero. It was developed on the old `integ-trial` tree
(`ffcdb90`, branch `perf/scalar-range`) and replayed onto `main` as `track/perf`; the passes
are unchanged by the replay. All transformations live in the Lean compiler. Python is used only
for benchmark orchestration. Native C is still compiled by Clang.

## What it does

Pipeline: `Lower ─▶ Optimize ─▶ Legalize(t) ─▶ [wasm: cleanup] ─▶ backend`, for `clever c`,
`clever wasm`, `clever wgsl` and `clever flow`. `clever run` (the reference interpreter) and
`clever lean` (built from Core) are never optimized, so the differential suite always
compares optimized code against an unoptimized oracle.

- **Loop expansion** (Lower, C only): literal loops of at most 16 iterations are expanded,
  within a budget of 128 expanded iterations per function. Bounds keep left-to-right,
  once-only evaluation; each iteration gets fresh temporaries.
- **Helper inlining**: direct calls to small helpers that take a pointer and have no stack
  allocation or loop. Local ids, labels and early returns are remapped. Depth 2, callee cost
  180 and a per-function budget of 4000 bound the growth.
- **Interval / constant propagation**: forward unsigned intervals and known values simplify
  arithmetic, guard branches and fixed array offsets. Mutable locals are invalidated at loop
  heads; facts from inside a block or branch do not escape it; branch facts are recorded only
  for immutable scalar operands. Facts never come from memory or from source laws.
- **Scalar replacement of buffers**: a prologue stack buffer of at most 256 bytes becomes
  scalar locals only if every access has a known, aligned, in-range offset and the pointer
  does not escape. Dynamic indices, memcpy/memset, escaping aliases and differently sized or
  overlapping accesses keep the memory form. Zero initialization is preserved.
- **Dead scalar definitions** are removed (pure definitions only; loads, stores, calls and
  control flow are kept).
- **Wasm post-legalization folding** (`Optimize.cleanup`): constant limbs and the generated
  128-bit shift cases are folded again after splitting.

Wasm keeps loops rolled: on the original branch, aggressive expansion grew the Poseidon2
module from 8,765 to 27,231 bytes for little speed (not re-measured). The selected profile is
10,570 bytes.

`--no-opt` restores the original compilation path. On the replayed tree the C text and wasm
bytes of `--no-opt` were compared with `main`'s compiler (`e12f5bb`) for every program in
`tests/cases/` and `examples/`: all are byte-identical.

A check is removed only where the analysis decides its guard: e.g. in
`tests/cases/optimizer.clv`, `guarded` (`if (i < 4) a[i]`) loses its bounds check, while
`guardedOffByOne` (`if (i <= 4) a[i]`) keeps it. No trap is disabled by a flag.

## Measurements

Apple M5 Max, Clang -O3, Node v24.14.1 wasm, 100,000 chained permutations of
`examples/poseidon2.clv` per sample, seven samples in alternating order with a warmup per
process; medians. Every timed run reproduces the Rust oracle's lane XOR. The machine was
shared with other benchmark jobs in both runs, so differences of a few percent are noise.

| Target | Baseline (`--no-opt`) | Optimized | Reduction | Run |
|---|---:|---:|---:|---|
| Native C | 804.1 ns | 704.6 ns | 12.4% | recorded (`perf/scalar-range`) |
| Native C | 856.4 ns | 741.0 ns | 13.5% | re-run on `track/perf` |
| Wasm / Node (direct backend) | 5,534.3 ns | 5,359.9 ns | 3.2% | recorded |
| Wasm / Node (direct backend) | 5,809.3 ns | 5,649.4 ns | 2.8% | re-run |
| Rust oracle, native | 642.3 ns | — | — | recorded |
| Rust oracle, native | 677.3 ns | — | — | re-run |

The re-run is 5-7% slower in absolute terms on every row, Rust included (shared machine),
but the ratios reproduce: optimized C takes 0.865x of baseline (recorded 0.876x) and
1.094x Rust's time (recorded 1.097x); optimized direct wasm takes 0.972x (recorded 0.968x).
Raw samples: [optimizer-benchmark.json](optimizer-benchmark.json) (recorded) and
[rerun/optimizer-benchmark.json](rerun/optimizer-benchmark.json) (re-run; the re-run tool
also alternates the Rust oracle with the other builds).

Code size: the generated C grows from 41,321 to 117,255 bytes and wasm from 8,765 to 10,570
bytes (20.6%), identical in both runs. Native object `__text` grows from 7,480 to 17,436 bytes
(2.3x) with the re-run's Apple clang 21.0.0; the branch recorded 9,144 to 19,084 bytes.
Further optimization should weigh code size, instruction-cache pressure and more workloads.

## Correctness and proof status

- `lake build` passes at every commit.
- The full differential suite passes **57/57 rows on interp, C, wasm and the Lean model**, both
  with the optimizer (`tests/run.sh`) and without it (`tests/run.sh --no-opt`). The Ackermann
  rejection that the original branch reported as its single pre-existing failure is gone:
  `main` rewrote `tests/cases/calls.clv` without recursion and moved recursion to
  `err_recursion` / `err_mutual_recursion`, which are expected rejections.
- `tests/cases/optimizer.clv` has 43 calls (19 from the branch plus 24 for early returns in
  expanded loops, escaping buffers, the inlining depth limit, branch-refined bounds checks,
  constant U128 shifts and narrowing). Its `.expect` comes from a Python model in
  `tools/gen_case_expects.py`, not from the interpreter.
- Poseidon2 (`examples/poseidon2.clv`, `examples/poseidon2_lazy.clv`) is checked against
  `ref/poseidon2_perm_vectors.txt` and the Rust oracle; an extra run with
  `--oracle-perms 1,3,100,5000,100000,1000000` also passed on C and wasm in both modes.
- `Clever/Tests/Optimize.lean` passes: 32,135 interval samples, buffer-promotion safety cases
  and raw-versus-optimized Flow interpretation at ordinary and overflow inputs.
- `Clever/Tests/OptimizeProofs.lean` kernel-checks six interval transfer rules: `add`, `mul`
  (from the branch) and `sub`, `and`, `urem`, `ult` (added in the replay). Standard axioms only,
  no `sorry`.

The optimizer is **not formally verified**. The lemmas cover individual arithmetic transfer
rules, not control-flow analysis, inlining, loop expansion, scalar replacement or backend
correctness; those are trusted and checked by differential testing.

## Reproduce

```sh
export PATH=$HOME/.elan/bin:$PATH
lake build
lake env lean --run Clever/Tests/Optimize.lean
lake build Clever.Tests.OptimizeProofs
tests/run.sh                 # optimized C / wasm
SKIP_BUILD=1 tests/run.sh --no-opt
python3 tools/bench_optimizer.py
```

Benchmark artifacts go to `out/optimizer-bench/`.
