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

- [docs/DESIGN.md](docs/DESIGN.md): the target language
- [docs/PITCH.md](docs/PITCH.md): the claim, the evidence for it, and where Rust stays better
- [docs/ROADMAP.md](docs/ROADMAP.md): staged plan, gates and kill criteria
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
  - A direct wasm binary emitter (MVP plus multi-value, no clang or LLVM).
    Node runs its output.
  - The LLVM wasm route (`clever wasm --via-c`): the wasm-legalized Flow is
    printed as freestanding C (no `__int128`, no runtime library) and linked by
    clang for wasm32. It has the same exports, imports, ABI and feature set as
    the direct emitter, and is 1.7x-3.5x faster than it on Poseidon2.
  - A Lean 4 model. Every function becomes a `def`, every law becomes a
    `theorem`, and checked operations become `Except` with trap reasons.
- **Bit-exact programs**: Goldilocks field arithmetic, U128 arithmetic, and
  Poseidon2 (width 12 over Goldilocks). Poseidon2 matches
  `qp-poseidon-core 3.1.0` on every backend.
- **Proofs**: ten laws about the Goldilocks field code
  (`canon`, `add`, `sub`, `mulHi`, `reduce128`, `mul`) are proven in the
  generated Lean model. None uses `sorry`, and the only axioms are `propext`,
  `Classical.choice` and `Quot.sound`. See [PROOF_STATUS.md](PROOF_STATUS.md).
- **Testing**: a differential runner (interpreter = C = wasm = wasm via LLVM =
  Lean model),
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
  Natively it takes 0.86x-0.89x of the unoptimized time. Clever's own wasm
  emitter, with no LLVM, now runs the noncanonical Poseidon2 at 0.77x-0.86x
  of Rust's wasm time and ties it on the canonical source (0.95x-1.02x), on
  one machine under load
  ([docs/WASM-PERFORMANCE.md](docs/WASM-PERFORMANCE.md#closing-the-direct-backend-gap-perfdirect-wasm)).
  The LLVM route `clever wasm --via-c` takes 0.81x of Rust's wasm time on the
  noncanonical Poseidon2 and 0.84x-0.86x on the canonical one, in the quietest
  runs on a shared machine; most of that comes from keeping the 64x64 high
  multiply inline, where Rust calls `__multi3`. Native C still ties or trails Rust
  ([docs/LAZY-FIELD-EXPERIMENT.md](docs/LAZY-FIELD-EXPERIMENT.md)).
- **WGSL** is wired into the CLI (`clever wgsl`) but not implemented.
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
- clang (Apple clang or Homebrew LLVM). `clever wasm --via-c` and the
  `wasm-llvm` test target need a clang with the wasm32 target and `wasm-ld`
  (Homebrew `llvm` and `lld`; tested with clang 23.1.4), found automatically or
  given by `CLEVER_CC`.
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
clever wasm F.clv -o out.wasm              # wasm binary (direct emitter)
clever wasm F.clv -o out.wasm --via-c      # wasm through wasm32 C + clang (CLEVER_CC)
clever wasm-c F.clv -o out.c               # the wasm32 C of --via-c
clever lean F.clv -o Model.lean [--calls CALLS]   # Lean model with laws as theorems
clever ast F.clv | clever core F.clv | clever flow F.clv [--target c|wasm|wgsl|interp]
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
  proof by
    intro x
    ...                                     // Lean tactics, checked against the model

// For canonical inputs, add is (a + b) mod p over Nat and never traps.
law add_spec(a: U64, b: U64): a >= P || b >= P || add(a, b).toU128() == (a.toU128() + b.toU128()) % P.toU128()
  proof by
    ...
```

`clever lean` turns each `law` into a Lean `theorem` about the generated
model, and its `proof by` text becomes the proof. `proofs/check.sh` checks
the theorems, audits their axioms, and confirms that planted one-token bugs
in the field code break them.

## Test

```
tests/run.sh                  # differential: interp, C, wasm, wasm via LLVM, Lean model (~35 s)
tests/c/run.sh                # C backend unit tests (-O0, -O2, ASan+UBSan, -Werror)
lake env lean Clever/Tests/Wasm.lean     # wasm emitter unit tests (wasm-validate + node)
lake env lean Clever/Tests/WasmC.lean    # wasm32 C dialect / --via-c checks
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
tools/rust-baseline/bench.sh          # Clever C/wasm vs Rust native/wasm, N = 100000
tests/bench.sh                        # Clever C/wasm vs the Rust oracle only
```

Every run is a fresh process with one untimed warm-up call. The script
interleaves rounds across targets, reports the median, and fails unless
every result is bit-identical. [docs/BENCH.md](docs/BENCH.md) has the
method and an instruction-count comparison of the two wasm modules.

## Results (measured)

These numbers were measured on 2026-11-09 at `main` caef766, before the Flow
optimizer; [docs/BENCH.md](docs/BENCH.md) has a run with it.

- **Machine**: Apple M5 Max (18 cores), macOS 27.3 (26C5035r).
- **Toolchains**: Lean 4.34.0, Apple clang 21.0.0 (Clever C at `-O3`),
  Node v24.14.1 (runs both wasm modules), and rustc 1.98.1 (`opt-level = 3`,
  fat LTO, `codegen-units = 1`).
- **Load**: other jobs were running during the runs (load average 8 to 11).
  [docs/BENCH.md](docs/BENCH.md) puts run-to-run noise at about ±10%.

**Workload.** Poseidon2, width 12 over Goldilocks. Each run applies N = 100000
chained permutations from the state `[0..11]` and takes the median of 5
fresh processes. All 7 results are bit-identical
(xor 4139566418512165789), and they equal the Rust oracle's.

| Target | Clever | Rust | Clever / Rust |
|---|---:|---:|---:|
| native: Clever C (clang -O3) vs Rust | 851 ns/perm | 678 ns/perm | 1.25x |
| wasm (Node 24): `clever wasm` vs Rust `wasm32-unknown-unknown` | 5822 ns/perm | 2247 ns/perm | 2.59x |
| native, reference-shaped `permute` (loops, not unrolled) | 2488 ns/perm | 678 ns/perm | 3.67x |
| wasm, reference-shaped `permute` | 8088 ns/perm | 2247 ns/perm | 3.60x |

The Clever rows use `permuteFast` from `examples/poseidon2.clv`, which
unrolls the linear layers. The Rust side is `qp-poseidon-core 3.1.0`
`permute_mut` (`tools/rust-baseline`). The standalone Rust oracle binary
measured 680 ns/perm.

| Check | Result |
|---|---|
| `tests/run.sh` | 59 / 59 programs pass on all targets: 36 run programs, 23 compile-error cases. 3762 call comparisons: 911 interp, 970 C, 970 wasm, 911 Lean model. Includes 48 + 14 Poseidon2 rows against `ref/` vectors and the Rust oracle |
| Backend unit tests | C: 11952 op checks over 423 functions plus 45519 program checks, at -O0, -O2, ASan+UBSan and -Werror, 0 failures. Wasm: 5 modules, 8191 calls. Lean model, parser, checker, interp, lower: all pass |
| Fuzzer (`tools/fuzz/fuzz.py --count 3000 --jobs 8`) | 3000 random well-typed programs (165092 lines) and 36144 calls, 16789 of them trapping. Targets: interp, C -O0, C -O2, C with ASan+UBSan, wasm, all against an independent model. 0 failures. 4 / 4 earlier finds fixed, 0 open |
| Proofs (`proofs/check.sh`) | 10 / 10 Goldilocks laws proven, 0 `sorry`. Axiom audit clean. 4 / 4 planted mutants caught |
| Runtime checks left | Poseidon2: 41 trap sites in the emitted C, 61 `unreachable` in the wasm |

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
