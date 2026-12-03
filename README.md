# Clever

**Verified systems speed without Rust's lifetimes.**
Clever pairs Kotlin ergonomics with second-class borrows (passed down, never stored or returned) and keeps machine-checked laws right beside the code they specify.
Checked arithmetic and bounds are on by default and removed only where proven unnecessary — compiled from one source to **C, WebAssembly, JavaScript, Metal GPU, and Lean 4**.

[Read the v0.1 Book](docs/book/README.md) · [5-Minute Quickstart](#5-minute-quickstart) · [Headline Performance](#headline-performance) · [Security & TCB](SECURITY.md) · [Changelog](CHANGELOG.md)

**Beta.** CleverLang 0.1 is beta software. The language, standard library and tools are tested and
used to build real programs, but names and interfaces may still change before 1.0.

---

## Clever in 15 Lines

Goldilocks field addition (`p = 2^64 - 2^32 + 1`): wrapping `+%` where modular wrap is intended, checked `+` where overflow must never happen, and machine-checked laws verified directly by Clever's kernel (`proof by bv`):

```clever prove
const P: U64 = 0xFFFF_FFFF_0000_0001
const EPSILON: U64 = 0xFFFF_FFFF      // 2^64 mod p

fun canon(x: U64): U64 = if (x >= P) { x - P } else { x }

export fun add(a: U64, b: U64): U64 {
  val s = a +% b                      // +% wraps; plain + traps on overflow
  if (s < a) { s + EPSILON } else { canon(s) }
}

law canon_lt(x: U64): canon(x) < P
  proof by bv                         // bit-blasted + LRAT certificate checked by Clever's kernel

law add_spec(a: U64, b: U64):
  a >= P || b >= P || add(a, b).toU128() == (a.toU128() + b.toU128()) % P.toU128()
  proof by bv
```

Every build can emit an itemized **trust report** (`clever trust --use-proofs ...`) separating what was proven, what remains runtime-checked, what was only tested, what is assumed, and what is in the trusted computing base:

```text
build      program                  sha256:9f3a... (Core hash of the program)
target     route                    c (native; C printed for the host's C compiler)
proven     laws                     2 (2 by the Clever kernel)
           kernel translation       2 of 2: fromCore preserves CoreSem (Lean: FromCoreSound)
           removed checks           1 (overflow 1)
checked    trap sites               1 (overflow 1)
           optimizer                2 of 2 functions: output refines input (translation-validated)
tested     passes                   Parser, Elab, Ownership, Moves, Lower, Legalize, C printer
trusted    C compiler               clang ...
           CPU                      executes the instructions as documented
```

---

## Why Clever?

Clever is designed for **value-oriented systems software** — cryptography, codecs, parsers, consensus state-transition functions, storage engines, and data-parallel kernels — where correctness and native speed both matter.

| | Clever v0.1 | Rust | Zig | Lean 4 | Dafny / Verus |
|---|---|---|---|---|---|
| **Memory model** | Affine ownership + second-class borrows (no lifetimes); CoW `rc == 1` | Ownership + lifetime annotations; full pointer control | Manual + allocators | Functional + Perceus RC | GC (Dafny) / Rust lifetimes (Verus) |
| **Default arithmetic** | Checked (`+`), explicit wrap (`+%`); proofs remove checks | Traps in debug, wraps in release | Traps in debug/ReleaseSafe, UB in ReleaseFast | Arbitrary-precision `Nat`/`Int` or wrapping `UInt64` | Checked / proof obligations |
| **Proofs next to code** | Built-in `law` + `requires`/`ensures` (kernel `bv`/scripts + Lean 4) | External tools (Kani, Verus, Prusti) | Comptime assertions only | Full dependent type theory (prover first) | Built-in SMT (Z3) |
| **Constant-time crypto** | Built-in `Secret<T>` + `declassify` + `clever secrets` | Library convention (`subtle`) | Manual | N/A | Manual / external |
| **Capabilities / Supply chain** | No ambient authority (`main(io: Io)`); `clever.lock` pins trust surface | Ambient std I/O; build scripts (`build.rs`) | Allocator/IO params; build.zig | Ambient `IO` | Host language |
| **Targets from one source** | C, Wasm (LLVM), JS, Metal GPU, Lean 4 | LLVM targets | LLVM / self-hosted | C (runtime) | C# / Go / JS / Rust (Verus) |
| **Best fit** | Verified crypto, parsers, STFs, servers, GPU kernels | OS kernels, drivers, allocators, mature ecosystem | Low-level C interop, manual control | Formal mathematics & theorem proving | Deep functional verification (SMT) |

Where Rust remains the better choice: raw-memory systems code (OS kernels, device drivers, intrusive linked lists, custom allocators), reference-graph designs that store long-lived borrows, and ecosystem maturity.

---

## Headline Performance

Measured on **Apple M5 Max** (18 cores: 6 P + 12 E), macOS, `clever c` with `clang -O3 -mcpu=native` against each competitor's fastest configuration (Rust `--release` with fat LTO and `-C target-cpu=native`, single-threaded unless noted). Ratio = `Clever / competitor` (**< 1.00× means Clever is faster**; within 5% is a tie). Full protocols, load averages, and raw methodology live in [docs/perf/SCOREBOARD.md](docs/perf/SCOREBOARD.md), [docs/perf/TEXT.md](docs/perf/TEXT.md), [docs/perf/MAP.md](docs/perf/MAP.md), and [apps/kv/README.md](apps/kv/README.md).

| Domain | Workload | Clever | Competitor | Ratio | Verdict |
|---|---|---:|---|---:|---|
| **Crypto** | SHA-256 (1 MiB) | 334.8 us | Rust `sha2` hw / OpenSSL EVP (330.9 / 337.3 us) | 1.00× | Tie |
| **Crypto** | SHA3-256 (64 B / 1 MiB) | 123.9 ns / 974 us | Rust `sha3` asm (136.9 ns / 989 us) | 0.91× / 0.98× | **Win** / Tie |
| **Crypto** | X25519 | 12.56 us | `curve25519-dalek` / AWS-LC asm (18.88 / 11.75 us) | 0.67× / 1.07× | **Win** / Loss |
| **Crypto** | Ed25519 verify | 19.00 us | `ed25519-dalek` / AWS-LC asm (21.58 / 19.49 us) | 0.87× / 0.98× | **Win** / Tie |
| **Crypto** | ML-KEM-768 keygen / encaps / decaps | 6.59 / 7.51 / 8.32 us | `libcrux-ml-kem` NEON (10.07 / 8.42 / 8.98 us) | 0.66× / 0.89× / 0.93× | **Win** |
| **Crypto** | Poseidon2 (lazy / canonical) | 590 ns / 2,334 ns | Plonky3 `p3-goldilocks` 0.8.0 (694–706 ns) | 0.85× / 3.31× | **Win** / Loss |
| **Crypto** | Vesta MSM 16,384 (1 thread) | 24.3 ms | Zakura generic (28.0 ms) | 0.87× | **Win** |
| **Crypto** | secp256k1 ECDH | 23.12 us | RustCrypto `k256` / AWS-LC (19.38 / 74.89 us) | 1.20× / 0.31× | Loss / **Win** |
| **Crypto** | P-256 ECDH | 22.53 us | RustCrypto `p256` / AWS-LC asm (64.68 / 19.67 us) | 0.35× / 1.15× | **Win** / Loss |
| **Crypto** | BLS12-381 pairing | 262.4 us | `blst` 0.3.16 asm (290.8 us) | 0.90× | **Win** |
| **Text** | `F64` format (10^5 random) | 1,233 us | `ryu` / `zmij` (2,359 / 1,863 us) | 0.52× / 0.68× | **Win** |
| **Text** | `U64` format (10^5 mixed) | 308 us | `itoa` (1,052 us) | 0.29× | **Win** |
| **Text** | `U64` parse (10^5 uniform) | 981 us | `atoi_simd` / Rust `std` (1,155 / 1,675 us) | 0.86× / 0.59× | **Win** |
| **Text** | UTF-8 validate (1 MiB Latin/CJK/emoji) | 67–72 us | Rust `std` / `simdutf8` NEON (584–816 / 66–70 us) | 0.09–0.13× / 1.02× | **Win** / Tie |
| **Text** | Base64 encode / decode (1 MiB) | 61.4 / 81.2 us | `base64-simd` NEON (82–89 / 117 us) | 0.72× / 0.69× | **Win** |
| **JSON** | `JsonValue` parse (twitter/canada/citm) | 0.43 / 1.69 / 0.93 ms | `serde_json` / `sonic-rs` | 0.43–0.52× / 1.11–1.57× | **Win** / Loss |
| **Map** | `Map<U64, U64>` (10^4–10^6 keys) | B+tree | Rust `BTreeMap` (faster of sys / mimalloc) | 0.59–0.82× | **Win** *(10^3 iter: 1.14×)* |
| **Map** | `Map<String, Buf<U64>>` (10^3–10^6) | B+tree | Rust `BTreeMap`, system allocator (aarch64 Linux host, 2026-11-21) | 0.38–0.65× | **Win** against the system allocator *(the 1.39–1.88× loss against mimalloc on the M5 Max predates this change and has not been re-measured)* |
| **Parallel** | Fork-join (`par for`, 18 threads) | tree / queens / sort | Rust `rayon` (same algorithm) | 0.57–0.95× | **Win** *(fib cut 22: 1.16×)* |
| **Async** | `suspend` tasks (18 threads) | pipeline / fanout / crawl | Rust `tokio` | 0.48–1.00× | **Win** / Tie *(tiny crawl: 1.17×)* |
| **GPU** | Metal n-body (16,384 bodies) | 10.5 ms (`F32`) / 2.3 ms (`FastF32`) | CPU single-core `clever c` (202 ms) | 19× / 88× faster | Exact `F32` bit-identical to CPU |
| **Server** | `apps/kv` RESP2 P16 (SET / GET / MGET) | 2.35M / 2.35M / 1.74M ops/s | Valkey 9.1.3 (1.60M / 1.82M / 0.71M ops/s) | 1.29–2.45× higher | **Win** *(RSS: 117 vs 85 B/key)* |

---

## 5-Minute Quickstart

### 1. Build the compiler

Requirements: Lean `4.34.0` via [elan](https://github.com/leanprover/elan) (pinned by [`lean-toolchain`](lean-toolchain); no Mathlib), `clang`, Node 24+ (for Wasm/JS), Python 3.9+ (for test tools).

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build                                        # builds .lake/build/bin/clever
alias clever="$PWD/.lake/build/bin/clever"
```

### 2. Check, run, prove, inspect trust, and compile

```sh
# Parse, type-check, ownership-check, and secrecy-check
clever check examples/goldilocks_laws.clvr

# Run a function in the interpreter (traps exit with code 3)
clever run examples/goldilocks.clvr gl_mul 18446744069414584320 2
clever run examples/goldilocks.clvr gl_add_raw 18446744073709551615 18446744073709551615
# -> trap: overflow

# Prove all laws (Clever kernel + Lean model) and write a proof manifest
clever prove examples/goldilocks_laws.clvr -o goldilocks.proofs.json

# Print the itemized trust report for the native C build
clever trust examples/goldilocks_laws.clvr --use-proofs goldilocks.proofs.json

# Every check at once, with a JSON receipt; and which changes the laws would not notice
clever gate examples/goldilocks_laws.clvr -o receipt.json
clever mutate examples/goldilocks_laws.clvr --fn canon

# Compile to C, WebAssembly, JavaScript, or a standalone native executable
clever c examples/goldilocks.clvr -o goldilocks.c
clever wasm examples/goldilocks.clvr -o goldilocks.wasm
clever js examples/goldilocks.clvr -o goldilocks.mjs
clever c apps/kv/main.clvr --exe -o kv
```

---

## v0.1 Support Matrix

| Area | Status | Notes |
|---|---|---|
| **C backend (`clever c`)** | Supported | Linux & macOS (`clang` / `gcc`, C11); `--exe`, `--caps=host`, `--trap=return`, `-g`. |
| **WebAssembly (`clever wasm`)** | Supported | Freestanding wasm32 C linked by `clang` + `wasm-ld`; `--heap=host`, `--trap=return`. |
| **WebAssembly, direct (`clever wasm --direct`)** | Supported (opt-in) | Clever's own Wasm 2.0 emitter, no clang/LLVM/wasm-opt; proved (`emitWasm_sound`, [docs/perf/WASM-DIRECT.md](docs/perf/WASM-DIRECT.md)); no float primitives yet. |
| **JavaScript (`clever js`)** | Supported | Standalone ES modules; 64/128-bit arithmetic legalized to 32-bit limbs (`w32`); `-g` source maps. |
| **Lean 4 model (`clever lean`)** | Supported | Core Lean 4.34 model with `#eval` differential testing and `proof by lean:` theorem checking. |
| **Metal GPU (`clever metal`)** | macOS only | `par(gpu) for` AOT `.metallib` (via `xcrun metal`) or `--msl-source`; exact soft-float `F32` & opt-in `FastF32`. |
| **CUDA GPU (`clever cuda`)** | Supported (NVIDIA host) | `par(gpu) for` and `kernel fun` as CUDA C++: device buffers, queued launches, launch graphs, warp reductions; tested on a CUDA GPU by `tests/cuda/run.sh` (skipped without one, so not part of CI). |
| **WGSL (`clever wgsl`)** | Shader output only | WebGPU WGSL compute shaders, checked structurally (and by `naga`/`tint` when installed); no host runtime, not run on a device in the suite. |
| **Freestanding C (`clever c --freestanding`)** | Supported | C11 without libc, heap or runtime; the build fails if a heap operation or a trap remains. `Mmio` capability (register bounds and alignment proven), `std::dma`, and three drivers: PL011 UART, VirtIO ring, NVMe queues ([guide](docs/guides/freestanding-drivers.md)). |
| **Async runtime (`suspend`)** | Linux & macOS | Work-stealing tasks (Chase–Lev deques) over a kqueue / epoll reactor: non-blocking `Net`, `Clock` timers, channels ([`lib/std/async.clvr`](lib/std/async.clvr)); `-DCLEVER_SIM` and `clever sim` run the same program deterministically. The suite runs it on macOS, with ASan, UBSan and TSan. |
| **Clever kernel (`proof by bv` / scripts)** | Supported | Word kernel (`FromCoreSound` proven against `CoreSem`) & data kernel (enums, `&mut`, loops, `Bytes`, arrays; tested via `rec-diff`). |
| **Translation validation (`--tv`)** | On by default | Per-function refinement check on `Optimize` + certificate-checked linear check elimination (`--tv=strict` in CI). |
| **IDE & Developer Tools** | Supported | `clever fmt`, `clever lsp`, VS Code extension ([`editors/`](editors/)), `clever script` (`.clvs`), `clever header` / `clever rust`. |

---

## Documentation Book (`docs/book/`)

New to Clever? Read the unified v0.1 book in order — every code snippet is automatically checked by [`tools/check_docs.py`](tools/check_docs.py):

1. [Quickstart](docs/book/01-quickstart.md) — Install, first verified program, and compiling to C / Wasm / JS
2. [Language Tour](docs/book/02-language-tour.md) — `val`/`var`, checked arithmetic, `data`, `enum`, `when`, `Option`/`Result`, generics, traits, `@derive`, collections
3. [Second-Class Borrows](docs/book/03-second-class-borrows.md) — Ownership without lifetimes, `&T`/`&mut T`, CoW `rc == 1`, state-passing equivalence
4. [Proving & Trust Reports](docs/book/04-proving-and-trust.md) — `law`, contracts, `invariant`, `@noabort`, `bv`/scripts/Lean, `clever laws`, `clever trust`, `clever.lock`
5. [Capabilities, Concurrency & GPU](docs/book/05-capabilities-concurrency-gpu.md) — `Io`/`Fs`/`Net`/`Clock`/`Rng`, deterministic simulation, `par for`, `suspend`/`Actor`/`Locked`/`Atomic`, Metal GPU
6. [Constant-Time Cryptography](docs/book/06-constant-time-crypto.md) — `Secret<T>`, `declassify`, `clever secrets`, parametric modules, `const fun`, `@hw` & `@native`
7. [Coming from Rust, Kotlin, or Lean](docs/book/07-coming-from-rust-kotlin-lean.md) — Mental-model Rosetta Stone
8. [v0.1 Single-Page Reference](docs/book/08-v01-reference.md) — Concise syntax, operators, types, attributes, and CLI cheatsheet

---

## Testing & Verification

```sh
tests/run.sh                    # Fast tier (< 5 min): interp, C, Wasm, JS, std laws, feature suites
tests/run.sh --tier full        # Full tier: adds reference interp check, Lean model, ASan/TSan, kv, kernel sweeps
proofs/check.sh                 # Law model checks, axiom audits, planted mutants
python3 tools/check_docs.py     # Doc-tests every Clever snippet & link in README.md and docs/book/
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for the full architecture map and contributor workflow, [SECURITY.md](SECURITY.md) for the explicit TCB and threat model, and [docs/README.md](docs/README.md) for specifications (`docs/spec/`) and internals.

## License

CleverLang is licensed under the [Apache License 2.0 with LLVM Exceptions](LICENSE) (`Apache-2.0 WITH LLVM-exception`), the license LLVM uses. It covers every version of this repository, including commits made before the license file was added. Programs you compile with CleverLang carry no obligations from the parts of the standard library and runtime the compiler embeds in them. Third-party material and its licenses are listed in [NOTICE](NOTICE).
