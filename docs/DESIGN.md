# Clever — Language Design

Status: design agreed, implementation starting (Clever Zero, see `ROADMAP.md`). This document
describes the **target** language. Where Clever Zero (v0, specified in `../BRIEF.md`) implements
only a subset, that is called out. Numbers marked *measured* come from the zebend and quantus
projects; numbers marked *estimate* are guesses to be replaced by measurements.

---

## 0. One-paragraph summary

Clever is a verified systems language. Its surface reads like Kotlin, its memory model is Rust's
ownership without lifetimes, and its soul is Bend's: laws sit next to code, and a tiny kernel
checks them. The compiler is written in Lean 4. Programs are split into a **logic fragment**
(total, visible to proofs) and a **program fragment** (partial, effectful, opaque to proofs except
through contracts). Machine integers and byte strings are *defined in the logic* and
*accelerated* in the implementation, so the kernel's consistency proof does not change. One
source compiles to C/LLVM, wasm (through LLVM), Metal and JS, with CUDA and WGSL as later
targets, through a stack of IRs whose rewrites are individually proven, and every build ships a trust report that says exactly what was proven,
what was assumed, and what was trusted.

---

## 1. Where this comes from

Clever is the result of two large ports into Bend 2 and a list of walls they hit.

| Project | What | Result (*measured*) |
|---|---|---|
| **zebend** | Zcash node in Bend | ~710k lines of `.bend`; 343 laws rechecked in Lean; 392,806 / 392,806 Halo 2 bundles agree with `halo2_proofs`; ~3 weeks, one person + Claude |
| **quantus** | Quantus Substrate L1 runtime in Bend | ~2 days of agent sessions; identical to the real runtime on 9 harnesses (598 / 543 / 355 / 755 checks, 240 wormhole steps, 320/320 runtime APIs, 20-block chain) |

### 1.1 What Bend 2 got right (kept)

- **BendTT kernel**: dependent, affine, `Type : Type` guarded by a live/dead wall; consistency
  proven in Lean (`bendtt.lean`, Apache-2.0).
- **Fast checker**: 12,800 definitions in 0.3 s, versus 36 s for Lean on the same material (*measured*).
- **LAWS / PROOF convention**: claims live beside the code they describe.
- **Primitives specified, then lowered**: a primitive has a logical meaning before it has a fast one.
- **Flat affine arrays**, **parallel `let`**, **one source → C / CUDA / Metal / JS**.

### 1.2 What broke (fixed by design)

| Wall (*measured* in zebend / quantus) | Clever's answer (section) |
|---|---|
| No `u64`/`u128`; 128-bit work emulated | Defined-in-logic machine ints, accelerated (§3) |
| Bytes as cons lists: quantus spends 12,626 heap cells and 16,270 frees per transfer; 35% of cells are byte-list arithmetic; `term_drop` + `span_fade` are 35% of native time | `Bytes` defined as `List<U8>`, represented as copy-on-write buffers (§3, §6) |
| Unary `Nat` in checker/kernel: `2^16` overflows; curve moduli unprovable | Binary `Nat` acceleration in the kernel evaluator (§3) |
| `let`-DAG checker blowup: 22 lets = 27 s, doubling per let; > 12 GB | Sharing-aware elaboration; feature budget forbids non-local work (§9) |
| ~20 C/asm primitives trusted by name swap | Primitives refined against models; asm translation-validated (§7) |
| Proofs about *copies* of code, not the code | Laws are checked against the elaborated Core of the code that ships (§4) |
| Giant segment switch: 6,189 segments, > 2 h at `-O2`, > 50k wasm locals | Structured Flow IR, per-function codegen, separate compilation (§5) |
| GPU silently falls back to CPU; Metal miscompiles (zebend) | `kernel fun` profile checked at compile time; no fallback (§8) |
| 247-word arity cap; no `if`, no mutual recursion, def ordering, no quantity annotations (worked around by `order.py`, `fixplus.py`) | Ordinary surface language; generators replaced by comptime (§10, §11) |

---

## 2. Implementation strategy

### 2.1 Compiler written in Lean 4

- Compiled Lean 4 with reference counting and in-place updates is fast enough for a compiler.
- `@[csimp]` lets a proven-equal fast implementation replace a clear specification.
- `bv_decide`, `omega`, `grind` discharge most machine-arithmetic obligations automatically.
- Clever Zero uses Lean directly as its proof engine (laws are emitted as Lean theorems; no
  Mathlib).

### 2.2 Two checkers: fast and small

- A **fast checker** (target: within ~3x of Bend's checker, *goal*, Gate 1) handles day-to-day work.
- A **small verified kernel** rechecks the result. The kernel's metatheory (consistency,
  soundness of the extensions in §3) **stays in Lean permanently**: a system cannot prove its own
  consistency (Gödel), so the trust root lives outside Clever.
- Compiler passes may later be self-hosted in Clever, CakeML-style, with proofs. The standard
  library and runtime are written in Clever early (dogfooding).

### 2.3 Trusted computing base, stated plainly

- Lean's kernel (for metatheory and, in v0, for laws).
- `bv_decide` relies on `Lean.ofReduceBool`, which puts the **Lean compiler** in the TCB.
  Clever wants a kernel-evaluated certificate checker where feasible to remove this.
- Target printers (C/LLVM, MSL, JS; later PTX, WGSL) and the downstream toolchains they feed,
  including clang/LLVM for consensus wasm builds (§5).
- Declared contracts of foreign code.

All of these appear in the per-build trust report (§12).

---

## 3. Data in the logic: define, accelerate, represent

**Rule: do not add kernel types.** Every new kernel type changes the consistency proof. Instead,
each efficient type goes through three steps:

1. **Define** it in the logic. `U64` is a 64-bit bitvector (ultimately a bounded `Nat`); `Bytes`
   is `List<U8>`; `Nat` is the inductive natural numbers.
2. **Accelerate** it in the kernel evaluator: the evaluator may compute `U64.add` with a machine
   add, `Nat` in binary, `Bytes` as a buffer — *with a proof that the accelerated evaluator agrees
   with the definition*. The consistency proof is unchanged because the logic is unchanged.
3. **Represent** it efficiently in the compiler: `U64` is a machine word, `U128` is a native
   128-bit or a legalized pair, `Bytes` is a copy-on-write buffer.

Consequences:
- Proofs talk about simple definitions (lists, bitvectors). Generated code uses fast layouts.
- Binary `Nat` acceleration fixes the `2^16` overflow and makes curve-modulus facts checkable.
- Gate 0 (see `ROADMAP.md`, `GATE0.md`) checked this approach against `bendtt.lean` and in a
  Lean model: the consistency proof is reused unchanged; each accelerated operation needs a
  reduction-agreement lemma, and binary literals over a unary `Nat` need a `Lit` term former
  with an erasure lemma (as Lean 4's `Nat.lit`).

---

## 4. Two fragments

| | **Logic fragment** | **Program fragment** |
|---|---|---|
| Totality | Total (structural recursion or measures) | `partial fun` allowed |
| Effects | None | `partial`, `suspend`, `abort` in types; everything else via capabilities |
| Closures | Affine closures / templates | Shared closures |
| Proofs see it? | Yes, fully | Only through contracts (`requires` / `ensures`) |
| Constructs | `fun`, `law`, `data`, `enum` | `partial fun`, `suspend fun`, actors, scripts |

- **Program may call logic; logic never calls program.** This keeps the logic consistent.
- **Effects in types are limited to three**: `partial` (may diverge), `suspend` (may yield),
  `abort` (may trap). I/O, storage, time, randomness, network are **capability values** passed
  as arguments.
- `&mut Storage` (and similar capabilities) **elaborates to state passing**, so code that looks
  effectful is an ordinary function `State → (Result, State)` in the logic and can be proven
  about. This is how a blockchain state-transition function stays provable.
- Laws are checked against the elaborated Core of the code that ships, not against a copy.

v0: only total `fun`, `law`, `data`, `const`, `extern`. No program fragment yet.

---

## 5. IR stack

```
Surface ──elab──▶ Core ──erase/mono──▶ Mono ──lower──▶ Flow ──legalize(target)──▶ Flow_target ──▶ printers / emitters
          (kernel-checked)   (erasure proven)    (structured SSA)   (each rewrite a lemma)
```

| Layer | What it is | Guarantee |
|---|---|---|
| **Surface** | What users write | Elaborates locally, near-linear, no search (§9) |
| **Core** | Dependent, affine, kernel-checked | Kernel recheck |
| **Mono** | Types/proofs erased, monomorphised, ownership explicit | Erasure proven correct |
| **Flow** | Structured SSA over SMT-LIB bitvector ops; explicit memory spaces (heap, arena, stack, device, threadgroup); RC ops only for shared values; `par` / `launch` / `copy` / `sync` | Reference semantics (`Flow/Interp.lean` in v0) |
| **Legalize** | Per-target rewrites to what the target has | Each rewrite is a `bv_decide` lemma |
| **Printers** | C/LLVM, MSL, JS (later PTX, WGSL) | Small and **trusted** |
| **Direct wasm emitter** | Binary wasm without clang | **Frozen** reference and differential oracle (SPEC-v2 §0.3 rule 7); not the consensus route |

**Consensus builds** (decided in `SPEC-v3.md` §0.4) go through the wasm-c route: the
wasm-legalized Flow printed as freestanding C and compiled by clang/LLVM. clang, LLVM and
wasm-ld are in the trusted base of such a build and the trust report says so; the path to
remove them is translation validation of the linked wasm against the legalized Flow, per
function, behind a feasibility gate. Proving the direct emitter is withdrawn from the plan;
reopening it is a user decision.

Legalization example — `mul.hi u64` (high 64 bits of a 64×64 product):

| Target | Lowering |
|---|---|
| C | `unsigned __int128` multiply, shift |
| Metal | `mulhi` |
| CUDA | `__umul64hi` |
| wasm32 | four `i64.mul` on 32-bit halves, recombined |

Each row is a lemma: the target sequence equals `mul.hi` on bitvectors.

v0 implements Core, Flow, Legalize, the C printer, the wasm binary emitter, the Lean model
emitter and the Flow interpreter. Mono is folded into lowering because v0 has no polymorphism.

---

## 6. Memory model

- **Ownership / affine values.** Every value has one owner unless explicitly shared.
- **Second-class borrows, no lifetimes.** `&T` and `&mut T` exist only as parameters: they
  cannot be stored in data or returned. Lending out of a structure uses **projections** and
  **yield accessors** (the callee yields a borrow to a continuation), not lifetime-annotated returns.
- **Borrows elaborate to move-in / move-out.** `f(&mut x)` becomes `x = f'(x)` in Core. The
  kernel's affine check is therefore the real safety check, not a separate borrow checker that
  must be trusted.
- **Perceus-style reference counting only for shared values.** Unshared values have no RC ops.
- **Copy-on-write `Bytes`**: refcount 1 ⇒ mutate in place.
- **Arenas per request / per block** for short-lived allocation.

What this gives up: no stored references, so intrusive and reference-heavy structures are awkward
(see `PITCH.md`, "where Rust stays better").

---

## 7. Unsafe code and trust

- **Permission tokens** are erased affine ghost values. Holding the token for a memory region is
  the right to touch it. This is separation logic expressed in the existing affine type system.
- **Fractional permissions** model shared RC values; refcount == 1 ⇒ full permission ⇒ in-place
  update is sound.
- **Refinement proofs**: an unsafe implementation is proven to refine a safe model
  (e.g. the `Bytes` buffer implementation refines `Seq<U8>`).
- **Assembly** is translation-validated against ISA semantics (precedents: LNSym, Sail models).
- **Foreign code** (C, Rust) is admitted only through declared contracts, which are listed in the
  trust report as assumptions.

---

## 8. GPU and parallelism

- **`kernel fun` profile**, checked at compile time: no recursion, no heap allocation, no effects,
  flat arrays only. A violation is a **compile error**. There is **no silent CPU fallback**.
- **Race freedom by ownership**: a launch receives `&mut [T]` partitioned by index `i`, so
  `launch` is provably equivalent to a sequential loop and proofs about the loop carry over.
- **Data-parallel first.** Atomics are allowed only on operations proven to form a commutative
  monoid (order-independence is then a theorem, not a hope).
- **Kernels are AOT-compiled**; no runtime JIT (Metal: `metallib` built by `xcrun metal`).
- **Metal first** (user decision): Metal is the GPU target built now (`SPEC-v3.md` §5).
- **WebGPU / WGSL and CUDA are later targets**, specified but not built yet (no wgpu):
  - `u64` legalized to `u32` pairs (WGSL has no 64-bit integers), sharing the 32-bit limb
    legalization of the JS target;
  - uniformity checked statically;
  - async readback compiled to CPS state machines;
  - via Dawn the same output could run natively on AMD, Intel and Windows GPUs.
- CPU parallelism: `par` blocks and parallel `let` (from Bend).

---

## 9. Surface language

### 9.1 Sources

- **From Kotlin (ergonomics)**: `T?`, `?.`, `?:`, smart casts, exhaustive `when` (lazy arms),
  `data` classes with `copy`, value classes, extension functions, named and default arguments,
  string templates, `val` / `var`, operator overloading, trailing lambdas (as templates),
  `by` delegation, `suspend`, structured concurrency.
- **From Rust (model)**: ownership, `Result` + `?`, traits with **coherent, no-search instances**,
  enums, `derive` — which also **generates laws** (round-trip, canonicity) for derived codecs.
- **From Bend (soul)**: laws next to code, LAWS / PROOF, tiny kernel, `par`.
- **Deliberately not taken**: exceptions, inheritance, reflection.

### 9.2 Feature budget

A feature is admitted only if:
- it elaborates **locally**, in **near-linear time**, with **no search** (no backtracking
  instance resolution, no unification over the whole program);
- there is one canonical formatting of it (canonical formatter);
- its result is hashable: the **elaborated Core is hashed** and that hash is the definition's identity.

This is the direct response to the `let`-DAG blowup in Bend and to Lean's slow elaboration.

### 9.3 A sketch

```kotlin
data Account(val free: U128, val reserved: U128)

fun transfer(s: &mut Storage, from: AccountId, to: AccountId, amount: U128): Result<Unit, Error>
  requires amount > 0u128
  ensures total(s) == old(total(s))
{
  val a = s.account(from) ?: return Err(Error.NoAccount)
  if (a.free < amount) return Err(Error.Insufficient)
  s.setAccount(from, a.copy(free = a.free - amount))   // checked `-`, check removed once proven
  s.credit(to, amount)?
  return Ok(Unit)
}

law transfer_conserves(s: Storage, f: AccountId, t: AccountId, x: U128):
  total(transfer(s, f, t, x).state) == total(s)
  proof by ...
```

(Illustrative only. v0 syntax is in `../BRIEF.md`; `Result`, `?`, enums and `Storage` arrive in
week 2.)

---

## 10. Correctness features

| Feature | Rule |
|---|---|
| Arithmetic | `+ - *` **checked by default**; a check is removed only when proven unnecessary. Explicit `+%` (wrapping) and saturating ops |
| Resource model | Deterministic, **specified** memory and stack limits (consensus-critical: every node must fail the same way) |
| Constant time | `secret` qualifier; secret values cannot influence branches, addresses or variable-time ops |
| Evaluation order | Specified: strict, left-to-right |
| Floats | Excluded from consensus code. Elsewhere IEEE semantics with explicit deterministic / fast modes |
| Collections | Ordered maps by default (deterministic iteration) |
| Modules | Opaque by default; unfolding across a boundary is explicit |
| Logic axioms | Function extensionality as an axiom; canonical structures for algebra |
| Contracts | `requires` / `ensures` / `old(...)` desugar to laws |
| Law quality | Mutation testing of laws, vacuity checks, counterexample search, plain-language rendering of what a law says |
| Termination | Measures for loops; no fuel parameters (no "fuel cliffs") |
| Concurrency testing | Deterministic simulation testing |
| Code size | A budget is enforced and reported. The Bend runtime blob is 21 MB vs 3.1 MB for the real runtime (*measured*); for on-chain upgrades size is a cost |
| Observability | Debug info, profiler attribution back to source |
| Builds | Separate compilation keyed by content hash |
| Interop | C ABI and Rust interop for incremental migration |

---

## 11. Supply chain

- **No ambient authority.** Only `main` receives `Io`; it hands out attenuated capabilities.
  A dependency that is not passed a capability cannot use it.
- **Content-addressed, per-definition dependencies** (hash of elaborated Core).
- **The lockfile records the trust surface** of every dependency: `extern`s, `unsafe` blocks,
  primitives, assumed laws. A change in trust surface **blocks the build** until reviewed.
- **No install scripts.** `comptime` runs with **zero capabilities**.
- **Hermetic builds.**
- **Semantic update review**: on upgrade, the dependency's laws are re-proven and changes in
  them are surfaced.
- **Key-based namespaces** plus a **transparency log** for published packages.

---

## 12. CleverScript

Same language, script mode (`.clvs`):
- the program fragment with relaxed ownership (implicit sharing where Clever would demand a move);
- runs immediately: Flow interpreter plus cached compilation;
- laws run as **property tests**;
- `comptime` and macros replace external generators (the `order.py` / `fixplus.py` /
  `gen.py` role). The kernel still checks whatever code or proofs they emit;
- **promotion path**: script → typed → proven, one file at a time.

---

## 13. Trust report

Every build emits a report with three sections:

1. **Proven**: laws and removed checks discharged by the kernel.
2. **Assumed**: foreign contracts, unproven laws, axioms used.
3. **Trusted**: printers, external toolchains (clang, Metal compiler, driver), Lean compiler via
   `ofReduceBool` where `bv_decide` was used.

The report is diffable; the lockfile (§11) pins it per dependency.

---

## 14. Open questions

- Exact typing rules for the fragment boundary and for state-passing elaboration (Gate 0 checked
  a model of them, `GATE0.md`; the rules for the real kernel are part of Gate 1).
- Function extensionality as an axiom (§10) does not fit BendTT's consistency route (`GATE0.md`).
- Whether accelerate-with-agreement-proof can be stated once per type or must be per operation.
- How much of `bv_decide` can be replaced by kernel-checked certificates without a large slowdown.
- Yield-accessor design for lending without lifetimes: expressiveness limits are not yet known.
- Translation validation of clang's wasm output: whether it is feasible at useful coverage
  (`SPEC-v3.md` §6.8). (The earlier question, direct emitter vs LLVM, is settled: the direct
  emitter is frozen and consensus builds use LLVM, §5.)
