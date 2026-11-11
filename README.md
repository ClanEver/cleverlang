# Clever Zero

Clever is a verified systems language. It reads like Kotlin, uses Rust's
ownership model without lifetimes (borrows are second class: passed down,
never stored or returned), and keeps machine-checked laws next to the code
they describe. The compiler is written in Lean 4. Overflow, bounds and
shift checks are on by default and are meant to be removed only where a
proof shows they cannot fire, so the safe build is also the fast build. One
source compiles to several targets. The goal is for AI to rewrite critical
software quickly so that it behaves exactly like the original, is proven
where it matters, and runs faster.

- [docs/THESIS.md](docs/THESIS.md): why Clever exists, its north-star metric, what it refuses
- [docs/SPEC-v1.md](docs/SPEC-v1.md): the v1 contract (slices, tuples, carries, contracts, vectors,
  hardware intrinsics, secret data, parallelism, tooling); not implemented yet
- [docs/SPEC-v2.md](docs/SPEC-v2.md): the v2 contract (proof-based check elimination, signed
  integers, constant-parameter modules, range-aware aliasing and record views, `while`/`break`,
  scheduling and lanes, measurement tools); not implemented yet
- [docs/SPEC-v3.md](docs/SPEC-v3.md): the v3 contract for everything DESIGN.md promises that is
  not built yet (sum types, heap and collections, polymorphism, effects and capabilities,
  Metal, trust, script mode, packages, Gate 1 kernel, concurrency, JS), split into streams;
  not implemented yet
- [docs/DESIGN.md](docs/DESIGN.md): the target language
- [docs/PITCH.md](docs/PITCH.md): the claim, the evidence for it, and where Rust stays better
- [docs/ROADMAP.md](docs/ROADMAP.md): staged plan, gates and kill criteria
- [docs/GATE0.md](docs/GATE0.md): Gate 0, the metatheory of the fragments and of acceleration,
  checked against `bendtt.lean` and in Lean (`proofs/gate0/`); the Gate 1 kernel design
- [BRIEF.md](BRIEF.md): the v0 language and the compiler's module contract

This repository is **Clever Zero**, the first working slice: a small v0
language (scalars `Bool`, `U8` to `U128`, fixed-size arrays, records,
total functions, `&` / `&mut` borrows, laws) taken end to end through a
real compiler.

## Status

ROADMAP week 1 is done. Week 2 has not started.

What works end to end today:

- **Front end**: lexer, parser, elaborator to a typed Core, and an ownership
  checker. It rejects aliasing `&mut`, assignment to `val`, escaping
  borrows, recursion (v0 functions are total), and ambiguous literals.
- **Flow IR**: lowering from Core, per-target legalization (wasm has no
  i128, so U128 is split into i64 pairs), and a reference interpreter
  (`Clever/Flow/Interp.lean`). The interpreter is the semantics every
  backend must match bit for bit.
- **Backends**:
  - C, compiled with clang. Traps become `__builtin_trap()`.
  - wasm through LLVM, the default of `clever wasm` and the fast path: the
    wasm-legalized Flow is printed as freestanding C (no `__int128`, no
    runtime library) and linked by clang for wasm32 (MVP plus multi-value).
  - A direct wasm binary emitter (`clever wasm --direct`, no clang or LLVM).
    It is the reference path: same exports, imports, ABI and feature set,
    tested on every program, and not where tuning effort goes.
  - A Lean 4 model. Every function becomes a `def`, every law becomes a
    `theorem`, and checked operations become `Except` with trap reasons.
- **Bit-exact programs**: Goldilocks field arithmetic, U128 arithmetic, and
  Poseidon2 (width 12 over Goldilocks). Poseidon2 matches
  `qp-poseidon-core 3.1.0` on every backend.
- **Proofs**: ten laws about the Goldilocks field code
  (`canon`, `add`, `sub`, `mulHi`, `reduce128`, `mul`) are proven in the
  generated Lean model. None uses `sorry`, and the only axioms are `propext`,
  `Classical.choice` and `Quot.sound`. See [PROOF_STATUS.md](PROOF_STATUS.md).
- **Testing**: a differential runner (interpreter = C = wasm via LLVM =
  direct wasm = Lean model),
  backend unit tests, and a differential fuzzer that checks every backend
  against an independent Python model of the semantics.

What is not done, and what comes next (per [docs/ROADMAP.md](docs/ROADMAP.md)):

- **Proofs do not remove checks yet.** Today a check is dropped only when the
  elaborator's interval analysis proves it unnecessary (constant ranges,
  masks, loop bounds). The emitted C for Poseidon2 still has 41 trap sites,
  and the wasm has 61 `unreachable`s.
- **The optimizer is tested, not proved.** `clever c` and `clever wasm` run a
  Flow optimizer (bounded helper inlining, interval and constant propagation,
  scalar replacement of fixed stack buffers, dead code removal; for wasm also
  scalar helper flattening, innermost loop expansion, boolean selects and
  if-conversion; `--no-opt` turns it off, see [docs/OPTIMIZER.md](docs/OPTIMIZER.md)).
  Natively it takes 0.86x-0.89x of the unoptimized time.
- **Performance is a wasm win and a native tie, on one kernel.** On Poseidon2,
  `clever wasm` on the noncanonical source takes about 0.81x-0.84x of the time
  of Rust's default wasm build (0.92x by median, faster in 20 of 25 rounds);
  the canonical source is inconclusive (faster in only 14 of 25 rounds on a
  busy machine). Most of the gain comes from keeping the 64x64 high multiply
  inline, where Rust calls `__multi3`. Native C ties Rust on the noncanonical source and is
  about 10% slower on the canonical one. No proven law removes a check yet.
  [docs/PERF.md](docs/PERF.md) is the single source for these numbers.
- **WGSL** is not built in v3 (`clever wgsl` says so, SPEC-v3 §5.8). **JS**: `clever js`
  prints an ES module from the 32-bit-limb legalization (SPEC-v3 §11), run by every
  differential test; `node f.mjs FN ARGS` runs it like `clever run`. Its speed against
  wasm and @noble is in [docs/perf/JS.md](docs/perf/JS.md).
- **Week 2**: add `Bytes`, enums, `Option` / `Result` and a `Storage`
  interface. Then port the quantus transfer core and reach parity on the
  existing quantus harnesses.
- **Week 3**: prove conservation, fee split, overflow freedom and bounds on
  the transfer path, and remove the checks those proofs cover. The target
  is a 50-transfer wasm block faster than Rust's 27.0 ms.
- **Week 4**: Poseidon2 on WebGPU through WGSL, and a public scorecard.
- **Not yet trusted**: the backends and passes are not proven. Their agreement
  with the interpreter is tested, not proven, and so is the agreement of the
  Lean model with the interpreter.

## Build

Requirements:

- Lean 4.34.0 through elan (`lean-toolchain` pins it). The build uses core
  Lean only, with no Mathlib.
- clang (Apple clang or Homebrew LLVM). `clever wasm` and the `wasm` test
  target need a clang with the wasm32 target and `wasm-ld` (Homebrew `llvm`
  and `lld`; tested with clang 23.1.4), found automatically or given by
  `CLEVER_CC`. `clever wasm --direct` needs no clang.
- Node 24, to run wasm.
- Python 3.9+, for the test tools.
- Optional: wabt (`wasm-validate`, `wasm-objdump`) for the wasm unit tests,
  and Rust 1.98.1 (pinned in `tools/rust-baseline/rust-toolchain.toml`,
  with the `wasm32-unknown-unknown` target) for the Rust baseline.

```
export PATH=$HOME/.elan/bin:$PATH
lake build                     # library + .lake/build/bin/clever
```

## Use

```
clever check F.clv                         # parse, elaborate, ownership check
clever run F.clv fn args...                # run in the reference interpreter
clever c F.clv -o out.c                    # C (build with clang -std=c11 -O3)
clever wasm F.clv -o out.wasm              # wasm through wasm32 C + clang (CLEVER_CC)
clever wasm F.clv -o out.wasm --direct     # wasm by the reference emitter, no clang
clever wasm-c F.clv -o out.c               # the wasm32 C that `clever wasm` links
clever js F.clv -o out.mjs                  # an ES module (32-bit limbs; SPEC-v3 §11.2)
clever lean F.clv -o Model.lean [--calls CALLS]   # Lean model with laws as theorems
clever ast F.clv | clever core F.clv | clever flow F.clv [--target c|wasm|w32|interp]
```

`clever` is `.lake/build/bin/clever`. Arguments to `run` are decimal or hex
integers, `true` / `false`, `[..]` for arrays and `R(..)` for records, with
each argument as one shell word. A trap prints `trap: <reason>` and exits
with code 3.

```
$ clever run examples/goldilocks.clv gl_mul 18446744069414584320 2
18446744069414584319
$ clever run examples/goldilocks.clv gl_add_raw 18446744073709551615 18446744073709551615
trap: overflow
```

## Example

From `examples/goldilocks_laws.clv` (p = 2^64 - 2^32 + 1):

```kotlin
const P: U64 = 0xFFFF_FFFF_0000_0001
const EPSILON: U64 = 0xFFFF_FFFF            // 2^64 mod p

fun canon(x: U64): U64 = if (x >= P) { x - P } else { x }

// a + b mod p for canonical a, b.
fun add(a: U64, b: U64): U64 {
  val s = a +% b                            // +% wraps; plain + is checked
  if (s < a) { s + EPSILON } else { canon(s) }
}

law canon_lt(x: U64): canon(x) < P
  proof by bv                               // the Clever kernel: bit-blasting, a checked certificate

// For canonical inputs, add is (a + b) mod p over Nat and never traps.
law add_spec(a: U64, b: U64): a >= P || b >= P || add(a, b).toU128() == (a.toU128() + b.toU128()) % P.toU128()
  proof by bv

// reduce128_spec and mul_spec (128-bit reduction mod p) are out of reach of bit-blasting:
law reduce128_spec(lo: U64, hi: U64): ...
  proof by lean:
    intro lo hi
    ...                                     // Lean tactics, checked against the model
```

`proof by bv` is checked by the Clever kernel (SPEC-v3 §9); `proof by lean:` is Lean
tactic text: `clever lean` turns each `law` into a Lean `theorem` about the generated
model, and that text becomes the proof (`clever prove`). A law without `proof by` is tested
by `clever test` only. `proofs/check.sh` checks
the theorems, audits their axioms, and confirms that planted one-token bugs
in the field code break them.

## Test

```
tests/run.sh                  # differential: interp, C, wasm, wasm via LLVM, Lean model (~35 s)
tests/c/run.sh                # C backend unit tests (-O0, -O2, ASan+UBSan, -Werror)
lake env lean Clever/Tests/Wasm.lean     # wasm emitter unit tests (wasm-validate + node)
lake env lean Clever/Tests/WasmC.lean    # wasm32 C dialect / LLVM wasm route checks
tests/leanmodel/check.sh      # Lean-model backend unit tests
lake env lean Clever/Tests/{Parser,Checker,Interp,Lower}.lean
proofs/check.sh               # laws: model check, axiom audit, mutants (~20 s)
python3 tools/fuzz/fuzz.py --count 5000 --jobs 16    # differential fuzzer
python3 tools/fuzz/regress.py                        # minimised fuzzer finds
```

`tests/run.sh` covers every `tests/cases/*.clv`, `examples/*.clv` and
`tests/fuzz/regressions/*.clv`, plus the Poseidon2 reference vectors in
`ref/` and the Rust oracle when it is present. See
[tests/README.md](tests/README.md) and [tools/fuzz/README.md](tools/fuzz/README.md).

## Benchmark

```
python3 tools/bench_perf.py --samples 25   # Clever C / wasm / wasm --direct vs Rust
```

The script builds both Poseidon2 sources and the Rust fixture
(`tests/perf/poseidon-rust`), times them in one alternating run after a
warmup, and fails unless every result is bit-identical.
[docs/PERF.md](docs/PERF.md) has the method, the raw data and the verdicts.

## Results (measured)

Measured on 2026-11-10 on an Apple M5 Max shared with other jobs (load
average 15 to 40), so the run is noisy. Toolchains: Lean 4.34.0, Apple clang
21.0.0, Homebrew clang 23.1.4 (wasm32), Node v24.14.1, rustc 1.98.1.

**Workload.** Poseidon2, width 12 over Goldilocks, 100000 chained
permutations from the state `[0..11]`, 25 samples per build. Rust is
`qp-poseidon-core 3.1.0`, default release build. All results are
bit-identical (xor 4139566418512165789).

| Target | Clever | Rust | Median ratio | Fastest-sample ratio | Rounds faster | Verdict |
|---|---:|---:|---:|---:|---:|---|
| wasm, `clever wasm`, noncanonical source | 2142 ns/perm | 2323 ns/perm | 0.92x | 0.81x | 20/25 | win |
| wasm, `clever wasm`, canonical source | 2133 ns/perm | 2323 ns/perm | 0.92x | 0.83x | 14/25 | inconclusive (tie by rounds) |
| wasm, `clever wasm --direct`, noncanonical | 2332 ns/perm | 2323 ns/perm | 1.00x | 0.82x | 20/25 | win to tie |
| wasm, `clever wasm --direct`, canonical | 2575 ns/perm | 2323 ns/perm | 1.11x | 1.01x | 11/25 | tie to loss |
| native, clang -O3, noncanonical source | 707 ns/perm | 713 ns/perm | 0.99x | 1.01x | 12/25 | tie |
| native, clang -O3, canonical source | 786 ns/perm | 713 ns/perm | 1.10x | 1.08x | 7/25 | loss |

The wasm win comes from one lowering (the 64x64 high multiply stays inline
where Rust calls `__multi3`), native code does not beat Rust, and this is one
kernel on one machine. See [docs/PERF.md](docs/PERF.md) before quoting any of
it.

| Check | Result |
|---|---|
| `tests/run.sh` and `tests/run.sh --no-opt` | 65 / 65 programs pass on all targets (interp, C, wasm, wasm-direct, Lean model), including the Poseidon2 reference vectors and the Rust oracle for both sources |
| Backend unit tests | `Clever/Tests/*.lean`, `tests/c/run.sh`, `tests/leanmodel/check.sh`: all pass |
| Fuzz regressions (`tools/fuzz/regress.py`) | 4 / 4 pass on interp, C -O0 / -O2 / sanitizers, both wasm routes with and without the optimizer, and Lean; 0 open |
| Proofs (`proofs/check.sh`) | Goldilocks and noncanonical-field laws proven, 0 `sorry`. Axiom audit clean. 5 / 5 planted mutants caught |

## Layout

```
Clever/Syntax/   lexer, parser, AST
Clever/Core/     typed Core, elaborator, ownership checker
Clever/Flow/     Flow IR, Lower, Optimize, Legalize, reference interpreter
Clever/Backend/  C, Wasm, LeanModel (WGSL stub)
Clever/Tests/    unit tests (lake env lean ...)
Main.lean        clever CLI
examples/        goldilocks, goldilocks_laws, poseidon2, poseidon2_lazy, u128 (+ .expect)
tests/           differential runner, cases, fuzz regressions, backend tests
proofs/          proof check workflow; status in PROOF_STATUS.md
tools/           test drivers, Python reference models, fuzzer, Rust baseline
ref/             Poseidon2 reference vectors
docs/            design, pitch, roadmap, benchmark notes
```
