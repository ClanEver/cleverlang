# Changelog

All notable changes to Clever are documented here.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and Clever uses
[Semantic Versioning](https://semver.org/spec/v2.0.0.html) (`0.x.y` prior to `1.0.0`).

---

## [0.1.0] — Initial Public Release

First public release of **Clever**, a verified systems language implemented in Lean 4 (`v4.34.0`, core Lean only, no Mathlib).

### Language & Type System
- **Surface syntax:** Kotlin-inspired ergonomics with `val`/`var`, `fun`, `data` records with `copy`, algebraic `enum`s with exhaustive `when`, nullable `Option` (`T?`, `?.`, `?:`, `!!`, smart casts), `Result<T, E>` with `?`, tuples, string templates (`"$x"`), byte/hex literals (`b"..."`, `x"..."`), and extension methods.
- **Safe arithmetic by default:** Checked `+`, `-`, `*`, `/`, `%`, shifts, and bounds checks on `U8`..`U128` and `I8`..`I128`, with explicit wrapping operators (`+%`, `-%`, `*%`), carry/borrow ops (`addCarry`, `subBorrow`), and widening ops (`mulHi`, `mulWide`).
- **Second-class borrows & ownership without lifetimes:** Affine values with `&T` and `&mut T` parameters passed down (never stored or returned), explicit `.share()` for copy-on-write heap values (`rc == 1` in-place mutation), and state-passing elaboration for verification.
- **Generics, traits & derives:** Parametric functions/types (`fun <T: Ord>`), coherent non-searching traits (`Eq`, `Ord`, `Show`, `Hash`, `Codec`, `Monoid`), `@derive(...)` including automatic law generation (`Eq.lawful` proven in Lean for plain records/enums), and parametric modules (`module MontField(N: U32, M: Array<U64, N>)`) with zero-capability `const fun` compile-time evaluation.
- **Heap collections:** Built-in copy-on-write `Buf<T>`, `Bytes` (`Buf<U8>`), UTF-8 validated `String`, deterministic ordered B+tree `Map<K, V>` and `Set<K>`, plus `lib/std` `HashMap`, `Deque`, `MinHeap`, sorting, JSON, Base64, formatting, parsing, path, time, buffered I/O, and crash-safe logging.
- **Constant-time cryptography (`Secret<T>`):** Static information-flow checking rejecting secret-dependent branches, memory indices, divisions, and traps; branchless `select` with opaque barriers; explicit `declassify` auditing via `clever secrets`.
- **Portable SIMD & hardware intrinsics:** `Vec<T, N>` vectors with lane operations, lookups, and scalarization fallback on scalar targets; prelude `@hw` intrinsics (AES and carry-less multiplication on Arm and x86; Arm SHA-256, SHA-512, Keccak, CRC-32, dot product) with pure, constant-time reference bodies and `@native` fast paths for `std`.
- **Capabilities & deterministic simulation:** Zero ambient authority (`main(io: Io)` with `Out`, `In`, `Fs`, `Clock`, `Rng`, `Net`, `Args`); replayable runs via `--seed`, `--clock`, `--root`, `--net`, `--env`, and `clever sim`.
- **Structured concurrency & GPU:** Data-parallel `par for`, cooperative `suspend fun` with `scope`/`spawn`/`await`, `Channel<T>`, `actor class`, `locked class` (`Locked<A>`), `Atomic<T>`, and Metal GPU kernels (`par(gpu) for`) with bit-exact `F32` (soft-float on GPU) and opt-in `FastF32`.

### Verification, Trust & Supply Chain
- **Laws next to code:** `law`, `requires`, `ensures`, loop `invariant`, `decreases`, and `@noabort`.
- **Two proof engines:**
  - **Clever kernel** (`proof by bv` bit-blasting with verified LRAT certificate checking; data kernel scripts with `simp`, `decide`, `cases`, `induction`, `rewrite` over enums, `&mut`, loops, arrays, and `Bytes`).
  - **Lean 4 escape hatch** (`proof by lean:`) checked against the generated Lean model with strict axiom auditing (`propext`, `Classical.choice`, `Quot.sound` only).
- **Proof-guided optimization (`--use-proofs`):** Proven `ensures` clauses and loop invariants feed into the optimizer to eliminate runtime checks, guarded by source content hashes.
- **Translation validation (`--tv=on` / `--tv=strict`):** Per-function refinement validation of Flow optimizations and certificate-checked linear check elimination.
- **Per-build trust reports (`clever trust`, `--trust-report`):** Deterministic text and JSON breakdown of `proven`, `checked`, `tested`, `assumed`, and `trusted` items.
- **Law quality & testing tools:** `clever test`, `clever laws --explain|--vacuity|--cex`, `clever spec-mutate`, and `clever equiv`.
- **Packages & semantic lockfile:** `clever.toml` manifests, content-addressed `clever fetch`, hermetic `clever build`, and trust-surface-pinning `clever.lock` (`clever lock`, `clever update --review`).

### Compilation Targets & Tooling
- **Five backends from one source:** Native C (`clever c`, `--exe`, `--caps=host`, `--trap=return`), WebAssembly (`clever wasm` via freestanding wasm32 C + clang/LLVM), ES-module JavaScript (`clever js` with 32-bit limb legalization), Apple Metal (`clever metal` AOT `.metallib` or `--msl-source`), and Lean 4 (`clever lean`).
- **FFI & developer tooling:** `clever header` (C headers with `_Static_assert` layout checks), `clever rust` (`#[repr(C)]` Rust bindings), `clever fmt`, `clever lsp`, `clever script` / `clever promote` (`.clvs`), `clever checks`, `clever profile`, `clever asm`, and VS Code extension (`editors/`).

### Libraries & Applications
- **`lib/std`:** Strings, Schubfach/fast `F64` & `U64` formatting/parsing, SIMD UTF-8 validation & Base64, `HashMap`, `collections` (sorting, binary search, `Deque`, `MinHeap`), `json` (arena `JsonValue` + typed `Codec<Json>`), `hash` (FoldHasher, SipHash), `math`, `path`, `time`, `io`, `log`, `bignum`.
- **`lib/crypto`:** Constant-time and high-speed implementations of SHA-256, SHA-512, BLAKE2b, BLAKE2s, Keccak/SHA3, ChaCha20-Poly1305, X25519, Ed25519, X448, Ed448, ML-KEM-768, Goldilocks / Poseidon2, secp256k1, P-256, Pasta / Vesta MSM, BN254, BLS12-381, Groth16, and SafeGCD.
- **`apps/kv`:** Full Redis-compatible RESP2 key-value server written in Clever with `@noabort`-verified incremental parser, single-loop, locked-stripe (`--threads`), share-nothing sharded (`--shards`), and AOF persistence modes.

### Known Limitations in v0.1
- GPU target is macOS Metal only (`clever wgsl` and CUDA are planned post-v0.1).
- `Lower` loop expansion and target printers are differentially tested rather than formally verified.
- `Map<String, Buf<U64>>` (byte-string keys) currently trails Rust `BTreeMap` + mimalloc; tracked in [docs/perf/MAP.md](docs/perf/MAP.md).
- Some standard library and crypto laws remain property-tested (`clever test`) rather than kernel/Lean-proven; full itemized status is maintained in [docs/guides/PROOF_STATUS.md](docs/guides/PROOF_STATUS.md).
