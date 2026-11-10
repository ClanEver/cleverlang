# tools/

Test and benchmark tooling for Clever Zero. Python 3.9+, Node 24, clang.

| file | what |
|---|---|
| `difftest.py` | differential runner behind `tests/run.sh`: `clever check` / `run` / `c` / `wasm` / `wasm --direct` / `lean --calls` for every `tests/cases/*.clv` and `examples/*.clv`, compared with `.expect` / `.err`, the Poseidon2 vectors and the Rust oracle; prints a table, exit 1 on any mismatch |
| `bench.py` | Poseidon2 benchmark behind `tests/bench.sh` (C -O3, wasm/Node, Rust oracle) |
| `c_harness.py` | generates the C driver that calls scalar exports of a `clever c` output (fork per call; trap = fatal signal) |
| `wasm_run.mjs` | Node driver for `clever wasm` output, either route (fresh instance per call; trap = `WebAssembly.RuntimeError`) |
| `bench_perf.py` | the benchmark behind `docs/PERF.md`: both Poseidon2 sources as native C, `clever wasm` and `clever wasm --direct` vs the Rust fixture, one alternating run |
| `bench_wasm_backends.py` | both Poseidon2 sources on every wasm route (`--direct`, the LLVM route, the old `__int128` C route) vs the Rust fixture, one alternating Node run |
| `clvsig.py` | reads `export fun` / `extern fun` signatures from a `.clv` file (decides which calls are scalar-only and can go through C / wasm) |
| `gen_case_expects.py` | Python models of every function in `tests/cases/*.clv`; writes the `.expect` files (`--check` verifies them) |
| `goldilocks_ref.py` | line-by-line model of `examples/goldilocks.clv` (`selftest`: model == modular arithmetic on ~90k inputs; `expect`: prints `examples/goldilocks.expect`) |
| `u128_ref.py` | model of `examples/u128.clv`; prints `examples/u128.expect` |
| `poseidon2_ref.py` | Poseidon2 reference (`check` against `ref/poseidon2_perm_vectors.txt`, `perm N`, `expect` prints `examples/poseidon2.expect`) |
| `check_poseidon2_consts.py` | the Poseidon2 round constants that `examples/poseidon2_rc.clv` computes at compile time (SPEC-v3 §7.3), the Lean constant table and the copied FIELD section agree with `ref/poseidon2_constants.json` and `examples/goldilocks.clv` (replaces the deleted generator `gen_poseidon2_consts.py`) |
| `measure.py` | behind `clever profile` (build with a driver and `runtime/clever_prof.c`, N fresh runs: wall / CPU / max RSS from the parent, hardware counters or why not, SIGPROF samples by Clever function, the machine label) and `clever asm` (instruction-class histogram and size of one function, optionally side by side with a symbol of an object or `.a`); SPEC-v2 §7.1, §7.4 |
| `perf_expect.py` | evaluates the pins in `tests/perf/expect/*.toml` (kinds `static`, `count`, `instructions`, `time-ratio`); run by hand (`--kinds static,count` for the deterministic ones); `--timed` adds the time ratios; SPEC-v2 §7.5 |
| `ablate.py` | builds a program with each named optimizer phase off (`clever c --opt-off P`), runs the builds alternating and prints each phase's paired median time ratio and static trap sites; SPEC-v2 §7.2 |

## Test file formats

* `NAME.expect`: `>>> fn arg1 arg2` header lines (arguments in `clever run` syntax, one
  whitespace-free word each, e.g. `[1,2,3]`, `Point(1,2)`), each followed by the exact
  stdout of `clever run NAME.clv fn args` (`Interp.RunResult.render`). The Lean model must
  print the same blocks (`clever lean --calls`).
* `NAME.err`: the program must fail `clever check` with exit 1 and stderr containing the
  file's text. The texts are `NAME.clv:LINE:` (the line of the offending construct), so they
  do not depend on the exact wording of messages.

Only calls of `export fun`s whose parameters are all by-value scalars (Bool, U8..U128) and
whose result is scalar or Unit run on C and wasm (both routes); every call runs in the
interpreter. On C and wasm an expected `trap: <reason>` only has to trap.

## Native ABI assumed by the drivers

* C (`Clever/Backend/C.lean`): exported symbol = source name; Bool = `uint8_t` 0/1,
  `U8..U64` = `uintN_t`, `U128` = `unsigned __int128`, Unit result = `void`. The driver is a
  separate translation unit with its own prototypes; `extern fun`s are stubbed (scalar ones).
* direct wasm (`clever wasm --direct`: `Clever/Flow/Legalize.lean`, `Clever/Backend/Wasm.lean`): export name = source name;
  Bool/U8/U16/U32 = `i32`, U64 = `i64`, U128 = `(lo, hi)` `i64` pair in parameters and a
  two-value result `[lo, hi]` (multi-value); imports from `"env"` are stubbed.
* wasm through LLVM (`clever wasm`, the default: `Legalize.legalizeWasmC`, the `wasm32` dialect of
  `Clever/Backend/C.lean`, clang): the same exports, imports and ABI as the direct backend
  (the experimental-mv ABI makes a U128 result two `i64` results), plus `memory`,
  `__heap_base` and `__data_end`; the memory layout differs (stack first).
