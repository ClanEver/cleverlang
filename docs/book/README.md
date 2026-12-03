# The Clever v0.1 Book

Welcome to **Clever** — a verified systems language with Kotlin ergonomics, second-class
borrows (ownership without lifetimes), and machine-checked laws next to the code they specify.

Every Clever code snippet in this book is automatically compiled and checked (and law blocks
proved) by [`tools/check_docs.py`](../../tools/check_docs.py) against `.lake/build/bin/clever`.

Clever 0.1 is beta software: names and interfaces may still change before 1.0.

---

## Chapters

1. **[Quickstart](01-quickstart.md)**
   Install Lean 4.34 via `elan`, build `clever`, write and prove your first verified program, inspect its trust report, and compile one source to C, WebAssembly, and JavaScript.
2. **[Language Tour](02-language-tour.md)**
   `val`/`var`, checked vs. wrapping arithmetic, `data` records, `enum`s and exhaustive `when`, `Option` (`T?`, `?.`, `?:`), `Result` (`?`), generics, coherent traits, `@derive`, and built-in collections (`Buf`, `Bytes`, `String`, `Map`, `Set`).
3. **[Second-Class Borrows](03-second-class-borrows.md)**
   Ownership without lifetimes: passing `&T` and `&mut T` down the stack, why borrows can never be stored or returned, copy-on-write (`rc == 1`) via `.share()`, state-passing equivalence for proofs, and idiomatic patterns.
4. **[Proving & Trust Reports](04-proving-and-trust.md)**
   Writing `law`s, `requires`/`ensures` contracts, loop `invariant`s, and `@noabort`; discharging proofs with `proof by bv`, Clever proof scripts, and `proof by lean:`; checking law quality (`clever laws`, `clever spec-mutate`); reading `clever trust` and pinning dependency surfaces in `clever.lock`.
5. **[Capabilities, Concurrency & GPU](05-capabilities-concurrency-gpu.md)**
   Zero ambient authority (`Io`, `Fs`, `Net`, `Clock`, `Rng`), deterministic replay and simulation (`--seed`, `--clock`, `--root`, `--net`, `clever sim`), data-parallel `par for`, structured concurrency (`suspend`, `scope`, `spawn`, `Channel`, `actor class`, `locked class`, `Atomic`), and Metal GPU kernels (`par(gpu) for`, exact `F32` vs `FastF32`).
6. **[Constant-Time Cryptography](06-constant-time-crypto.md)**
   Enforcing branchless, address-independent execution with `Secret<T>`, auditing `declassify` via `clever secrets`, parametric modules (`module Foo(...)`) with zero-capability `const fun`, and `@hw` / `@native` fast paths.
7. **[Coming from Rust, Kotlin, or Lean](07-coming-from-rust-kotlin-lean.md)**
   A practical mental-model Rosetta Stone mapping familiar concepts and pitfalls into idiomatic Clever.
8. **[v0.1 Single-Page Reference](08-v01-reference.md)**
   Concise lookup tables for types, literals, operators, declarations, attributes, proof tactics, and CLI commands.

---

## Going Deeper

- [Security Policy & Explicit TCB](../../SECURITY.md)
- [What Is Verified](../verification.md) and the [proof status of every law](../guides/PROOF_STATUS.md)
- [Optimizer & `clever checks` Guide](../guides/OPTIMIZER.md)
- [Debugging with `-g` and Source Maps](../guides/DEBUGGING.md)
- [Benchmarks](../../BENCHMARKS.md)
- [Vision](../VISION.md)
- [Implementer specifications](../spec/README.md)
