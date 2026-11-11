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

- **Loop expansion** (Lower): literal loops of at most 16 iterations are expanded,
  within a budget of 128 expanded iterations per function. Bounds keep left-to-right,
  once-only evaluation; each iteration gets fresh temporaries. Wasm expands only innermost
  loops.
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
- **Self operations**: `x != x`, `x < x`, `x - x`, `x ^ x` (and their duals) fold to
  constants whatever `x` holds, so no self-comparison guard reaches the C (clang's
  `-Wtautological-compare`; the differential run compiles the optimized C with `-Wall
  -Werror`).
- **Redundant zero fills** (`dropZeroFills`, with the `fold` phase): `[c; N]` with a
  constant whose bytes are all equal lowers to one `memset` (Lower); a whole-buffer
  `memset 0` of a stack buffer that is still all zero (just allocated, or zeroed before
  and not written since) is dropped. Only buffers whose pointer never leaves the address
  operands of memory instructions (and of `x := &buf[…]` sub-views) qualify; loops and
  branches are conservative.
- **Always-failing checks** are reported, not removed: a guard the folder reduces to
  "traps" outside an undecided branch is a `clever c` warning with its position (SPEC-v1
  §12.1).
- **Dead scalar definitions** are removed (pure definitions only; loads, stores, calls and
  control flow are kept).
- **Wasm post-legalization folding** (`Optimize.cleanup`): constant limbs and the generated
  128-bit shift cases are folded again after splitting.
- **Wasm only** (`optimize m (wasm := true)`; LLVM does its own equivalents for C): small
  scalar helpers are flattened callee first (`inlineScalars`, at most 48 Flow instructions),
  `zext(c) * y` becomes `select c y 0`, and small speculatable `ite`s are if-converted with
  their trap guards re-guarded (`ifConvert`). See
  [PERF.md](PERF.md#the-two-wasm-routes). These steps serve the direct emitter
  (`clever wasm --direct`), the reference path; the default `clever wasm` goes through LLVM.
- **C only: scheduling** (`Flow/Sched.lean`, SPEC-v2 §6, after `Optimize` and before
  `Legalize`): list scheduling of each straight-line region by latency height, interleaving
  independent chains; inlined calls move whole. Every reordered function is checked by an
  independent translation validator (`Flow/SchedCheck.lean`) before the C is printed.
  `--opt-off sched` turns it off; `tests/sched/bench.py` measures it on X25519.

Wasm originally kept every loop rolled: on the original branch, aggressive expansion grew
the Poseidon2 module from 8,765 to 27,231 bytes for little speed. On `perf/direct-wasm`,
with helper flattening in place, expanding only innermost loops is worth 15-20% and gives
19.5 KB (noncanonical) and 46.7 KB (canonical) modules; the numbers below predate it.

`--no-opt` restores the original compilation path. The C text and wasm bytes of `--no-opt`
were compared with `main`'s compiler for every non-error program in `tests/cases/`,
`examples/` and `tests/fuzz/regressions/`: all are byte-identical, both when the replay sat on
`e12f5bb` and after rebasing onto `caef766` (36 programs, 72 outputs).

A check is removed only where the analysis decides its guard: e.g. in
`tests/cases/optimizer.clv`, `guarded` (`if (i < 4) a[i]`) loses its bounds check, while
`guardedOffByOne` (`if (i <= 4) a[i]`) keeps it. No trap is disabled by a flag.

## Measurements

These are the optimizer's own before/after runs on the canonical source and the direct wasm
emitter, taken before the wasm-only steps and the LLVM wasm route. Current numbers against
Rust are in [PERF.md](PERF.md).

Apple M5 Max, Clang -O3, Node v24.14.1 wasm, 100,000 chained permutations of
`examples/poseidon2.clv` per sample, seven samples in alternating order with a warmup per
process; medians. Every timed run reproduces the Rust oracle's lane XOR. The machine was
shared with other benchmark jobs in every run, so differences of a few percent are noise.
"Pre-rebase" ran on `track/perf` based on `e12f5bb`; "post-rebase" after rebasing onto `main`
`caef766`, twice (#1 at load average about 9, #2 at about 3).

| Target | Baseline (`--no-opt`) | Optimized | Reduction | Run |
|---|---:|---:|---:|---|
| Native C | 804.1 ns | 704.6 ns | 12.4% | recorded (`perf/scalar-range`) |
| Native C | 856.4 ns | 741.0 ns | 13.5% | pre-rebase |
| Native C | 855.7 ns | 763.1 ns | 10.8% | post-rebase #1 |
| Native C | 887.0 ns | 762.5 ns | 14.0% | post-rebase #2 |
| Wasm / Node (direct backend) | 5,534.3 ns | 5,359.9 ns | 3.2% | recorded |
| Wasm / Node (direct backend) | 5,809.3 ns | 5,649.4 ns | 2.8% | pre-rebase |
| Wasm / Node (direct backend) | 5,855.2 ns | 5,613.8 ns | 4.1% | post-rebase #1 |
| Wasm / Node (direct backend) | 5,894.7 ns | 5,765.0 ns | 2.2% | post-rebase #2 |
| Rust oracle, native | 642.3 ns | — | — | recorded |
| Rust oracle, native | 677.3 ns | — | — | pre-rebase |
| Rust oracle, native | 677.0 ns | — | — | post-rebase #1 |
| Rust oracle, native | 688.5 ns | — | — | post-rebase #2 |

The later runs are 5-10% slower in absolute terms, Rust included (shared machine), but the
ratios reproduce: optimized C takes 0.86x-0.89x of baseline (recorded 0.876x) and 1.09x-1.13x
Rust's time (recorded 1.097x); optimized direct wasm takes 0.96x-0.98x (recorded 0.968x). The
optimizer closes about half to two thirds of the native gap to Rust and little of the wasm gap.
Raw samples: [perf/history/optimizer-benchmark-recorded.json](perf/history/optimizer-benchmark-recorded.json) (recorded) and
[perf/history/optimizer-benchmark.json](perf/history/optimizer-benchmark.json) (pre- and post-rebase; these
runs also alternate the Rust oracle with the other builds).

Code size: the generated C grows from 41,321 to 117,255 bytes and wasm from 8,765 to 10,570
bytes (20.6%), identical in every run. Native object `__text` grows from 7,480 to 17,436 bytes
(2.3x) with Apple clang 21.0.0 in all later runs; the branch recorded 9,144 to 19,084 bytes.
Further optimization should weigh code size, instruction-cache pressure and more workloads.

## Correctness and proof status

- `lake build` passes at every commit.
- The full differential suite passes **63/63 programs on interp, C, wasm and the Lean model**
  after the rebase onto `caef766` (57/57 before it; `main` added fuzz regressions), both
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
  `--oracle-perms 1,3,100,5000,100000,1000000` also passed on C and wasm in both modes,
  before and after the rebase.
- `main`'s differential fuzzer (`tools/fuzz/fuzz.py`, which now compiles with the optimizer on)
  ran 2,000 programs (seeds 900000-901999, 23,910 calls, 10,929 trapping) on interp, C at -O0,
  -O2 and with ASan/UBSan, and wasm: 0 disagreements.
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
