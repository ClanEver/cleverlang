# Clever

Clever is a verified systems language. It reads like Kotlin, uses Rust's
ownership model without lifetimes (borrows are second class: passed down,
never stored or returned), and keeps machine-checked laws next to the code
they describe. The compiler is written in Lean 4. Overflow, bounds and
shift checks are on by default and are meant to be removed only where a
proof shows they cannot fire, so the safe build is also the fast build. One
source compiles to several targets. The goal is for AI to rewrite critical
software quickly so that it behaves exactly like the original, is proven
where it matters, and runs faster.

## Status

Clever compiles one source to C, wasm (through LLVM, or a reference emitter), JS, a Lean 4
model and Metal. The language has records, enums with `when`, `Option` and `Result`, heap
values (`Bytes`, `Buf`, `Map`, `String`) with ownership and copy-on-write, generics and
traits, effects and capabilities, structured concurrency, portable SIMD, and packages; the
tools are a formatter, an LSP server, script mode and law-quality checks.

Laws are proven three ways: by Clever's own kernel (`proof by bv`, bit-blasting with a
checked certificate; laws over enums and recursive functions by structural induction), or
as Lean tactic text against the generated model (`proof by lean:`); a law without a proof
is tested by `clever test`. Loops, `&mut` and heap values are not yet in reach of the
kernel.

What is built, what is not and why is recorded section by section in the specifications
(`docs/spec/`, each section's *Status*). Measurements against Rust, C and other libraries
are in [docs/perf/SCOREBOARD.md](docs/perf/SCOREBOARD.md).

## Build

Requirements:

- Lean 4.34.0 through elan (`lean-toolchain` pins it). The build uses core
  Lean only, with no Mathlib.
- clang (Apple clang or Homebrew LLVM). `clever wasm` and the `wasm` test
  target need a clang with the wasm32 target and `wasm-ld` (Homebrew `llvm`
  and `lld`; tested with clang 23.1.4), found automatically or given by
  `CLEVER_CC`.
- Node 24, to run wasm.
- Python 3.9+, for the test tools.
- Optional: wabt (`wasm-validate`, `wasm-objdump`) for the wasm unit tests,
  and Rust 1.98.1 (pinned in `bench/poseidon2/rust/rust-toolchain.toml`,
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
tests/run.sh                  # quick tier, during work: every program on interp and C
tests/run.sh --tier land      # per change, before merging: interp + C, other targets where reached
tests/run.sh --tier full      # per batch, after merges: everything; decides "green" (~15 min)
python3 tools/difftest.py NAME...                     # some programs, every target
python3 tools/fuzz/fuzz.py --count 300 --jobs 8       # differential fuzzer
proofs/check.sh               # laws: model check, axiom audit, planted mutants
```

A program's expected output comes from an independent Python model (`tests/models/`), never
from the compiler, and recorded vectors live in `tests/vectors/`. Each branch gets one review
pass before it merges. See [tests/README.md](tests/README.md) for the tiers and file formats.

## Benchmark

Every benchmark and every competitor implementation is under `bench/`; see
[bench/README.md](bench/README.md). Results are in [docs/perf/](docs/perf/). Benchmarks run
once per batch of merges, not per change (SPEC-v3 §0.3 rule 8); only summary tables are
committed.

## Layout

```
Clever/      the compiler (Lean 4): Syntax, Core, Flow, Backend, Kernel, Proof, Cli, ...
runtime/     C, JS and Metal runtime linked into compiled programs
lib/         Clever libraries: std/, crypto/
examples/    small programs to read first
apps/        complete programs (kv, a Redis-compatible server)
docs/        vision/, spec/, guides/, internals/, perf/ (index: docs/README.md)
proofs/      axiom audits, the Gate 0 metatheory model, check.sh
tests/       run.sh; cases/ and the feature suites; models/ (Python references);
             vectors/ (recorded test vectors)
tools/       the test harness and developer tools
bench/       benchmarks and the competitor implementations they compare against
editors/     the VS Code extension
```
