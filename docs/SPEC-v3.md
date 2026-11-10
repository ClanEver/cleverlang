# Clever v3: specification

Status: **contract for implementers.** Nothing in this file is implemented unless §15 says
so. It extends [`SPEC-v2.md`](SPEC-v2.md), [`SPEC-v1.md`](SPEC-v1.md) and
[`../BRIEF.md`](../BRIEF.md); where they disagree about a v3 feature, this file wins. The
reasons are in [`THESIS.md`](THESIS.md) and [`DESIGN.md`](DESIGN.md).

v1 and v2 made Clever a fast, checkable language for register-resident cryptography: no
heap, no sum types, no polymorphism, no effects, one file per program. v3 is everything else
that `DESIGN.md` promises, specified so that eleven streams can build it in parallel and the
result is **feature complete**: every promise of `DESIGN.md` is either built by a section of
this file or listed in §14 with the reason it is not, and the quantus transfer core (§12)
is the acceptance test that the pieces fit.

Contents: [0 Scope, ground rules, waves](#0-scope-ground-rules-waves) ·
[1 data](#1-data-sum-types-option-result-and-kotlin-ergonomics) ·
[2 bytes](#2-bytes-heap-memory-model-and-collections) ·
[3 poly](#3-poly-polymorphism-traits-derive-templates-recursion) ·
[4 effects](#4-effects-fragments-capabilities-interop) ·
[5 gpu](#5-gpu-metal-first) · [6 trust](#6-trust-reports-proven-passes-identity-builds) ·
[7 script](#7-script-cleverscript-comptime-tools) · [8 packages](#8-packages) ·
[9 kernel](#9-kernel-gate-1) · [10 concurrency](#10-concurrency) ·
[11 js](#11-js-target-unsafe-code-assembly-validation) ·
[12 quantus](#12-quantus-acceptance-stream) ·
[13 Acceptance and order of work](#13-acceptance-and-order-of-work) ·
[14 Not in v3](#14-not-in-v3) · [15 Amendments](#15-amendments) ·
[Appendix A Decisions](#appendix-a-decisions) · [Appendix B Open risks](#appendix-b-open-risks)

---

## 0. Scope, ground rules, waves

### 0.1 Where v3 starts

On `main`: v0 (scalars, arrays, records, total non-recursive functions, borrows, laws),
v1 (slices, tuples, carries, contracts, vectors, hardware intrinsics, secret data, CPU
`par for`, `clever test / spec-mutate / equiv / prove / trust`) and v2 (proof-based check
elimination, signed integers, `module`/`instance`/`const fun`, range views and record
slices, `while`/`break`, scheduling and `lanes for`, `clever profile`/`checks`). Being
landed by the kickoff stream `metal` (branch `work/metal`): `par(gpu) for` with
`clever metal`, an MSL printer (`Clever/Backend/Metal.lean`), `Clever/Flow/GpuKernel.lean`
and `runtime/clever_metal.m`, as described in that branch's SPEC-v1 §10.5. §5 builds on it.

What does not exist, and what v3 adds: heap memory of any kind, sum types, `Option` and
`Result`, type parameters, traits, closures, recursion, effects, capabilities, multi-file
programs and packages, a canonical formatter, an LSP server, script mode, a JS target,
Clever's own kernel, concurrency, and every tool that depends on those.

### 0.2 Feature completeness: DESIGN.md coverage

Every promise of `DESIGN.md` that is not on `main`, and where it is built. "§14" means
specified as refused or deferred, with the reason there.

| DESIGN.md | Promise | Owner | Section |
|---|---|---|---|
| §3 | `Bytes` defined as `List<U8>`, represented as a copy-on-write buffer | bytes | §2 |
| §3, §9 (kernel) | Define / accelerate / represent in the kernel evaluator (binary `Nat`, bitvectors, `Bytes`) | kernel | §9.5 |
| §4 | Logic fragment total vs `partial fun`; effects `partial`, `suspend`, `abort` in types | effects | §4.1–§4.3 |
| §4 | Capabilities as values; `&mut Storage` elaborates to state passing | effects | §4.4–§4.6 |
| §4, §9.1 | Recursion in the logic fragment (structural or measures) | poly | §3.7 |
| §5 | Mono layer: erasure and monomorphisation, erasure proven | poly (Mono), trust (validation) | §3.2, §6.3 |
| §5 | Legalization rewrites each a lemma | trust | §6.2 |
| §5 | Direct wasm emitter as the provable consensus backend | — | **changed**, §0.4 |
| §6 | Affine ownership of heap values, Perceus RC only for shared values, COW `Bytes`, arenas | bytes | §2.3–§2.6 |
| §6 | Projections and yield accessors for lending out of structures | bytes (with poly templates) | §2.8 |
| §7 | Permission tokens, fractional permissions, refinement proofs for unsafe code | js | §11.4 |
| §7 | Assembly translation-validated against ISA semantics | js (feasibility) | §11.5 |
| §7, §10 | C ABI and Rust interop through declared contracts | effects | §4.8 |
| §8 | `kernel fun` profile, launch with `&mut` partitioned by index, commutative-monoid atomics, AOT kernels | gpu | §5 |
| §8 | WGSL (u64 as u32 pairs, uniformity, async readback), CUDA | gpu (specified, not built) | §5.8 |
| §8 | `par` blocks and parallel `let` on the CPU | concurrency | §10.4 |
| §9.1 | `T?`, `?.`, `?:`, smart casts, exhaustive `when`, data-class `copy`, value classes, extension functions, named and default arguments | data | §1 |
| §9.1 | string templates | bytes | §2.7 |
| §9.1 | operator overloading, trailing lambdas as templates, `by` delegation, traits with coherent no-search instances, `derive` generating laws | poly | §3 |
| §9.1 | `Result` + `?`, enums | data | §1 |
| §9.1 | `suspend`, structured concurrency | concurrency | §10 |
| §9.2 | Canonical formatter | script | §7.5 |
| §9.2, §10 | Content hash of elaborated Core is the definition's identity; separate compilation keyed by it | trust | §6.4, §6.5 |
| §10 | Deterministic, specified memory and stack limits | bytes | §2.5 |
| §10 | Floats: excluded from consensus code, IEEE elsewhere with deterministic and fast modes | gpu | §5.7 |
| §10 | Ordered maps by default | bytes | §2.2, §2.9 |
| §10 | Modules opaque by default, explicit unfolding | packages | §8.1 |
| §10 | Function extensionality, canonical structures for algebra | kernel | §9.4 |
| §10 | Law quality: vacuity, counterexample search, plain-language rendering (mutation testing exists) | script | §7.7 |
| §10 | Deterministic simulation testing | concurrency | §10.6 |
| §10 | Code-size budget enforced and reported | trust | §6.7 |
| §10 | Debug info and profiler attribution to source | trust | §6.6 |
| §11 | No ambient authority: only `main` receives `Io` | effects | §4.5 |
| §11 | Content-addressed per-definition dependencies, trust-surface lockfile, hermetic builds, no install scripts, semantic update review | packages | §8 |
| §11 | Key-based namespaces and a transparency log | packages (specified; built after a registry exists) | §8.7, §14 |
| §11, §12 | `comptime` with zero capabilities, macros replacing external generators | script | §7.3, §7.4 |
| §12 | CleverScript (`.clvs`), laws as property tests in script mode, promotion path | script | §7.1, §7.2 |
| §12, §13 | Trust report: proven / assumed / trusted per build, diffable, pinned by the lockfile | trust | §6.1 |
| §2.2 | Fast checker (Gate 1) and small kernel; laws proven in Clever | kernel | §9 |
| §0 | JS target | js | §11.1–§11.3 |
| §2.2 | Self-hosting compiler passes in Clever | — | §14 (not in v3) |

### 0.3 Rules that bind every feature

SPEC-v1 §1.2 and SPEC-v2 §0.3 apply unchanged: the interpreter is the semantics; checks
leave only by proof; the four status words *proven, checked, tested, assumed*; expected
values come from independent models or published vectors, never from Clever; reserved
names; unchanged output for programs that do not use a new feature; the readability gate;
measurement hygiene; hardware-intrinsic functions are opaque. In addition:

1. **Four required backends.** Every feature is specified, built and tested for **interp**
   (`clever run`), **C** (`clever c`), **wasm-c** (`clever wasm`, C through clang/LLVM) and
   **lean** (`clever lean`). Each section's lowering table has those four rows. Where the
   Lean model cannot execute a construct (program fragment, §4.2; resource traps, §2.5), the
   section says what the model does instead and `tools/difftest.py` reports the lean target
   as `skip: <reason>` with the reasons fixed in this file, never as pass.
2. **Direct wasm is frozen** (SPEC-v2 §0.3 rule 7). No v3 feature has to support
   `clever wasm --direct`. A program the emitter does not handle fails there with a message
   containing `not supported by the reference wasm emitter` (`Flow.notInReference`), which
   the harness counts as a skip. What it compiles today must keep compiling and passing.
   The wasm-direct rows of this file's tables say "skip".
3. **Metal is the only GPU target built in v3** (user decision, §5). No wgpu, no WGSL, no
   CUDA code is written in this round; §5.8 specifies them as later targets.
4. **Elaboration stays local.** Every construct elaborates in one pass over its own syntax
   plus table lookups keyed by names or type heads (DESIGN §9.2). No backtracking, no
   unification across statements, no instance search. Each section states its inference
   rule; anything that needs more is an error that asks for an annotation.
5. **Generated code is printable.** Every desugaring (derive, templates, smart casts,
   defaults, state passing, coroutines) produces ordinary Core that `clever core F.clv`
   prints and `clever expand F.clv` prints as surface Clever. A reviewer can always read
   what runs.
6. **Logic stays consistent.** No construct lets the logic fragment call the program
   fragment (§4.1), and no construct adds a Lean `axiom` to an emitted model except the
   `extern.*` axioms of §4.7, which the trust report lists as assumed and
   `tools/proof_audit.lean` allows by name only.
7. **New trap reasons** (foundation F4): `unwrap` (rendered `unwrapped an empty value`),
   `outOfMemory` (`out of memory`), `stackOverflow` (`stack overflow`), `recMeasure`
   (`recursion measure did not decrease`). Like every trap, they are observable on C and
   wasm only as "trapped".

### 0.4 Consensus builds and the frozen direct wasm emitter

`DESIGN.md` §5 called the direct wasm emitter "intended to be provable; used for consensus
builds". The user has frozen that emitter (SPEC-v2 §0.3 rule 7). The two cannot both stand.
**Decision:**

- **Consensus builds go through wasm-c** (Flow legalized for wasm, printed as freestanding
  C, compiled and linked by clang/LLVM for wasm32). This is the route that is tuned and that
  every v3 feature supports.
- Until it is validated, **clang/LLVM and wasm-ld are in the trusted base** of a consensus
  build, exactly as clang already is for native builds, and the trust report says so
  (§6.1). Bit-for-bit agreement with the interpreter is **tested**, as for every backend.
- The path to remove LLVM from the trusted base is **translation validation** of the
  linked wasm against the legalized Flow, function by function (§6.8, a `trust` stage with
  a feasibility gate). A function that validates is reported `validated`; one that does
  not stays `trusted (clang)`. Nothing blocks on it.
- The direct emitter stays frozen as a **differential oracle**: it keeps running in
  `tests/run.sh` on what it supports. Proving it is **withdrawn from the plan**, not
  scheduled; reopening it is a user decision recorded in §15.

`DESIGN.md` §5, §8, §14 and `ROADMAP.md` (Gate 3, risks) are updated in the same commit as
this file to say so.

### 0.5 Owner keys

| Key | Builds | Wave |
|---|---|---|
| `data` | sum types, `when`, smart casts, `Option`/`T?`, `Result`/`?`, value classes, named and default arguments, extension functions; **the foundation §0.8** | 1 |
| `bytes` | heap, RC, arenas, resource limits, `Buf<T>`, `Bytes`, `String` and templates, `Map`, yield accessors | 1 |
| `poly` | type parameters and Mono, traits, derive, templates and trailing lambdas, operators, `by`, recursion | 1 |
| `effects` | fragments, effect checking, capabilities, state passing, no ambient authority, extern contracts, C/Rust interop | 1 |
| `gpu` | `kernel fun`, Metal launches with captures, reductions over proven monoids, AOT metallib, floats; WGSL/CUDA specified only | 2 |
| `trust` | trust report v3, proven legalization, Mono validation, content hashes, separate compilation, debug info, code size, wasm translation validation | 2 |
| `script` | `.clvs`, comptime, macros, `clever fmt`, `clever lsp`, law-quality tools | 2 |
| `packages` | multi-file packages and imports, opacity, lockfile with trust surface, hermetic builds, update review | 2 |
| `concurrency` | `suspend fun`, structured concurrency, actors, parallel `let`, deterministic simulation | 3 |
| `kernel` | Gate 1: Clever's kernel and fast checker behind a calculus interface fixed by Gate 0 | 3 (interface in 2) |
| `js` | JS printer, `unsafe` with permission tokens and refinement proofs, assembly validation feasibility | 3 |
| `quantus` | acceptance: the quantus transfer core in Clever, harness parity, 50-transfer block vs Rust | 1–3 (§12.5) |

### 0.6 Waves and dependencies

```
wave 1:  data ──┬──> bytes (Box for recursive enums, Map needs Option)
         poly ──┼──> bytes (Map<K,V> generic, yield accessors need templates)
         effects┘    effects (cap class needs data + bytes; Storage model is Map<Bytes,Bytes>)
wave 2:  gpu (needs the metal kickoff on main, poly traits for reductions)
         trust (needs Mono from poly, hashes of all Core)
         script (needs bytes for strings, poly for macro/comptime values)
         packages (needs trust's hashes)
wave 3:  concurrency (needs effects, bytes heap, poly closures)
         kernel (needs Gate 0's docs/GATE0.md; interface stage K0 may start in wave 2)
         js (needs bytes heap for the JS runtime; unsafe needs poly)
quantus: Q0–Q1 start with wave 1 (oracles, harness adapter), Q2 needs data+bytes+poly+effects
```

Hard dependencies (a stage may not land before): `bytes` stage B3 (`Map`) after `poly`
stage P2; `bytes` B4 (yield accessors) after `poly` P4 (templates); `data` stage D4 (recursive
enums) after `bytes` B1 (heap); `effects` stage E3 (`cap class`) after `data` D2 and
`bytes` B2; `gpu` G3 (reductions) after `poly` P3 (traits with laws); `trust` T3 (Mono
validation) after `poly` P2; `packages` PK3 after `trust` T4 (hashes); `concurrency`
after `effects` E2 and `bytes` B2. Everything else runs in parallel.

### 0.7 Interfaces between the wave-1 streams

The four wave-1 streams start together. They can only do that against fixed interfaces,
which the foundation (§0.8) lands as declarations before any stream fills them in:

| Interface | Provided by | Used before the provider lands by | Interim rule |
|---|---|---|---|
| `Option<T>`, `Result<T, E>` as Core types with fixed layout and Lean mapping | foundation F5 (`data`) | bytes (`get` returns `T?`), effects (`Storage.get`), poly (trait laws) | built-in generic enums, the only generic types before `poly` P2; after P2 they become ordinary `enum Option<T>` in `lib/std/prelude.clv` with the same layout, rendering and Lean mapping (no output change) |
| Heap types and `Ty.isHeap` | foundation F2 (`bytes`) | data (enum fields of heap type), effects (cap models) | `isHeap` is total from F2 on; heap values are rejected by every construct that does not yet handle them with `not implemented yet: heap values in <construct>` |
| Generic signatures | foundation F2 (`Ty.tvar`) | bytes (`Buf<T>`, `Map<K,V>` builtin methods), data (`Option<T>`) | builtin generic types and their methods are typed by the per-type tables in `Clever/Core/Builtins.lean` with `tvar`s instantiated by first-order matching (§3.3); user generics wait for `poly` |
| Effect bits on `Core.Func` | foundation F2 (`effects`) | poly (template effects), bytes (`partial` comptime) | every function is `{abort}` until `effects` E1 infers the bits |
| Templates | `poly` P4 | bytes (yield accessors), data (none) | bytes ships `Map.get` / `Map.set` first; `update { }` waits |

Reconciliation: when a provider lands, it replaces the interim rule and must leave every
test of the consumers unchanged; the provider runs the consumers' cases in its own branch
before landing.

### 0.8 Foundation (lands first)

Owner: `data`. Each bullet is one commit; until a construct's owner fills it in, it compiles
to `not implemented yet: <construct>`. Others start in their own new files (§0.9) until F1–F3
are on `main`.

- **F1. Grammar** of the whole wave-1 surface (§1.1, §2.1, §3.1, §4.1 grammar blocks), parsed
  to new AST constructors in `Clever/Syntax/AST.lean`. New keywords: `enum`, `value`,
  `null`, `is`, `trait`, `impl`, `operator`, `partial`, `cap`, `arena`, `where`, `this`,
  `This`. Contextual: `models`, `by`, `once`, `pure`, `it`. New tokens: `?`, `?.`, `?:`,
  `!!`, `->`, `::` (unused, reserved), byte-string literals `b"…"` and `x"…"`, string
  literals with templates.
- **F2. Types.** `Core.Ty` gains `adt (name : String) (args : List Ty)`,
  `buf (elem : Ty)`, `tvar (name : String)`, `fn (params : List Ty) (res : Ty)
  (eff : Eff) (once : Bool)`, `cap (name : String)`; `Core.Func` gains
  `eff : Eff := {abort}` with `structure Eff where partial suspend abort : Bool`. `Ty.isHeap`
  (true for `buf`, recursive `adt`, `cap` with a heap model, and anything containing them).
  `Core.Value` gains `variant`, `bytes`, `buf`, `str`, `map` for host I/O.
- **F3. Elab extension hooks.** `Clever/Core/ElabExt.lean` declares
  `structure ElabHooks` (one field per owner: `data`, `bytes`, `poly`, `effects`), each a
  record of functions taking the core elaborator's `elabExpr`/`elabStmt` as arguments
  (open recursion, so the owner files do not import `Elab.lean` and there is no import
  cycle). `Elab.lean` dispatches every new AST constructor to exactly one hook. After F3 an
  owner edits only its own `Clever/Core/Elab/<Owner>.lean`.
- **F4. Flow additions** (semantics in §2.4, §2.5): `TrapReason.{unwrap, outOfMemory,
  stackOverflow, recMeasure}`; `Inst.halloc`, `Inst.hfree`, `Inst.arenaEnter`,
  `Inst.arenaExit`, `Inst.stackEnter`, `Inst.stackExit`; `Func.stackCost : Nat := 0`; `Module.limits : Limits`; pointer values
  in memory (§2.4). Interpreter cases are filled by `bytes`; C and wasm printers print
  `not implemented yet` until `bytes` B1.
- **F5. `Option` and `Result`.** Built-in generic enums with the layout of §1.3, Lower,
  interp, C, wasm-c and Lean cases, constructors `Some`, `None`, `null`, `Ok`, `Err` and
  the `when`/`is` forms on them (the first users of §1). Rendering per F7.
- **F6. Harness.** `tools/c_harness.py`, `tools/wasm_run.mjs` and `tools/clvsig.py` learn
  enums, `Option`, `Result`, value classes, `Bytes`, `String`, `Buf`, `Map` arguments and
  results (heap arguments are built through the runtime's exported constructors, §2.4);
  `tools/expects/{data,bytes,poly,effects}.py` exist as empty registries; `tools/difftest.py`
  learns the lean skip reasons `resource trap` (§2.5) and `program fragment` (§4.2).
- **F7. Rendering** (one function, `Core.Value.render`, used by every target): unit variant
  `E.V`; payload variant `E.V(a, b)` (positional, like records); `Some(x)`, `None`,
  `Ok(x)`, `Err(e)` without a type prefix; value class `C(x)`; `Bytes` as `x"0a0b"`;
  `String` as a JSON string; `Buf` as `Buf[a, b]`; `Map` as `Map{k: v, ...}` in key order.

### 0.9 File ownership

New files have one owner each (listed per section under *Files*). Shared files follow
SPEC-v2 §9.2: any stream may edit them **only additively** (new match arms, new functions,
new table rows), in small commits, rebasing on `main` first; whoever lands second resolves
the conflict. To keep the two hot spots small:

| Shared file | Rule |
|---|---|
| `Clever/Core/Elab.lean` (2,900 lines) | after F3, a stream adds at most one dispatch arm per new AST constructor; all typing logic goes into `Clever/Core/Elab/<Owner>.lean` |
| `Clever/Syntax/Parser.lean` | F1 lands the whole wave-1 grammar; afterwards only bug fixes; wave-2/3 grammar goes into `Clever/Syntax/Parse/<Owner>.lean` called from one hook per statement/expression/declaration position |
| `Clever/Core/Core.lean`, `Clever/Core/Types.lean` | F2 lands all wave-1 constructors; later additions are additive |
| `Clever/Flow/IR.lean`, `Clever/Flow/Interp.lean` | F4 lands all v3 instructions; `bytes` fills interp; later additions additive |
| `Clever/Flow/Lower.lean` | one `lower<Owner>` function per owner in `Clever/Flow/Lower/<Owner>.lean`; `Lower.lean` gets dispatch arms only |
| `Clever/Backend/{C,Wasm,LeanModel}.lean` | additive arms; Lean-model helpers per owner in `Clever/Backend/LeanModel/<Owner>.lean` |
| `Clever/Driver.lean`, `Main.lean` | new passes and commands through the `Cli.<Owner>.dispatch` extension point (SPEC-v1 §2 F5) |
| `tests/run.sh`, `tools/difftest.py` | F6, then additive |
| `docs/SPEC-v3.md` | the owner of the section being amended (§15) |

---

## 1. data: sum types, Option, Result and Kotlin ergonomics

Owner: `data`.

### 1.1 Surface

```kotlin
enum DecodeError { Short, NonCanonical, BadTag(val tag: U8) }

enum Pallet: U8 { System = 0, Balances = 2, Utility = 9 }      // explicit discriminants

data Account(val free: U128, val reserved: U128 = 0u128) {
  fun total(this): U128 = free + reserved                      // member function
}

value class AccountId(val raw: Array<U8, 32>)
value class Percent(val v: U32) requires v <= 100              // checked at construction

fun U64.isPow2(this): Bool = this != 0u64 && this & (this - 1u64) == 0u64   // extension

fun code(e: DecodeError): U32 = when (e) {
  DecodeError.Short -> 1u32
  DecodeError.NonCanonical -> 2u32
  is DecodeError.BadTag -> 100u32 + e.tag.toU32()             // e smart-cast in this arm
}

fun find(xs: &Array<U64, 8>, x: U64): U32? {
  for (i in 0u32 until 8u32) { if (xs[i] == x) return i }
  return null
}

fun header(b: &Bytes): Result<Header, DecodeError> {
  val n = b.getLe32(0u64) ?: return Err(DecodeError.Short)    // ?: with early exit
  val h = decodeRest(b, 4u64)?                                 // propagate Err
  return Ok(Header(n, h, flags = 0u8))                         // named argument
}
```

Grammar additions (F1):

```
decl      ::= ... | enumDecl | valueClass
enumDecl  ::= 'enum' Name typeParams? (':' IntType)? '{' variant (',' variant)* ','? member* '}'
variant   ::= Name ('(' fieldDecl (',' fieldDecl)* ')')? ('=' INT)?
valueClass::= 'value' 'class' Name typeParams? '(' 'val' name ':' type ')' ('requires' expr)* ('{' member* '}')?
dataDecl  ::= 'data' Name typeParams? '(' fieldDecl (',' fieldDecl)* ')' ('{' member* '}')?
fieldDecl ::= 'val' name ':' type ('=' expr)?
member    ::= fun                                    // `this` is the first parameter
fun       ::= ... 'fun' (recvType '.')? name ...     // extension: `fun T.f(this, ...)`
param     ::= ... | 'this' | '&' 'this' | '&mut' 'this'
            | name ':' type '=' expr                 // default value
type      ::= ... | type '?'                         // Option<type>
expr      ::= ... | 'null' | expr '?.' name ('(' args ')')? | expr '?:' expr
            | expr '?' | expr '!!' | expr 'is' qualName
            | 'when' '(' expr ')' '{' whenArm+ '}'
whenArm   ::= (pattern (',' pattern)* | 'else') '->' expr
pattern   ::= qualName                // unit variant or constant
            | 'is' qualName           // payload variant, smart cast
            | literal
```

`return`, `break` and `!!` are expressions of type `Nothing` (they never produce a value),
so they may appear as the right operand of `?:` and as `when` arm bodies. `Nothing` is not
writable in source.

### 1.2 Typing

- **Enums.** `enum E { V1, V2(val f: T), ... }`, at most 2^16 variants, variant names unique
  in `E`, used as `E.V`. A payload variant is also a type, `E.V`, which only a smart cast
  produces; its fields are read as `x.f`. An enum with all unit variants may declare a
  repr type (`U8`..`U32`) and explicit discriminants (all or none; distinct; each fits the
  repr; default 0, 1, 2, ...). `e.discriminant` (repr type) and `E.fromDiscriminant(n): E?`
  exist for such enums. `data` (records) stay as they are: one variant, fields `val`.
- **`when (s) { arms }`.** The subject is evaluated once. Arms are tried in order; the
  first match runs and no other arm body is evaluated (lazy arms). Patterns: a unit variant
  `E.V`; `is E.V` for a payload variant; integer, `Bool` or enum-constant literals. The
  `when` must be **exhaustive** (every variant, or both `Bool`s, covered, or an `else`) in
  statement and expression position alike; an unreachable arm (variant already covered) is
  an error. The arms' types must be equal, with `Nothing` arms ignored. The v0 subject-less
  `when { c -> e }` is unchanged.
- **Smart casts.** Inside an arm `is E.V`, and in the then-branch of `if (x is E.V)` or
  `if (x != null)`, the subject has the narrowed type (`E.V`, or `T` for `T?`), and in the
  rest of a block after `if (x == null) <diverging>` or `if (x !is E.V) <diverging>`. A
  branch is *diverging* when its last statement is `return`, `break`, or an expression of
  type `Nothing`. Smart casts apply only to a name
  that cannot change in the scope: a `val`, a by-value parameter, or a `&` parameter; never
  a `var` or `&mut` parameter (error: `smart cast impossible: x is mutable; bind it with
  val first`). This is a syntactic rule on the arm, branch or block; there is no flow
  analysis beyond it.
- **`T?`** is `Option<T>`. `null` has type `T?` for the expected `T?` (from an annotation,
  parameter, return type or the other branch); with no expected type it is an error.
  `Some(x)`/`None` are the same values. `T??` is an error; `Option<Option<T>>` is allowed.
  `x?.f` is `when (x) { null -> null; is Some -> Some(x.value.f) }`, likewise `x?.m(args)`
  (args evaluated only when `x` is not null). `x ?: e` is `x`'s value when not null, else
  `e`; its type is `T` (`e : T` or `Nothing`). `x!!` is the value or the trap `unwrap`.
- **`Result<T, E>`** has variants `Ok(val value: T)` and `Err(val error: E)`. Postfix `e?`
  on `e : Result<T, E>` inside a function whose result type is `Result<U, E>` (the **same**
  `E`, no conversion) is the value on `Ok` and `return Err(error)` on `Err`; on
  `e : T?` inside a function returning `U?` it is the value or `return null`. Any other
  context is an error naming the required result type. `r!!` on a `Result` traps `unwrap` on
  `Err`. Methods from the prelude: `isOk`, `isErr`, `ok(): T?`, `mapErr { }` (needs poly
  templates), `unwrapOr(d)`; `isSome`, `isNull`, `unwrapOr(d)` on `T?`.
- **Malformed input is rejected, not trapped.** Every standard decoding API (§2.2
  `getLe32`, `fromUtf8`, `E.fromDiscriminant`, derived decoders §3.6) returns `T?` or
  `Result`; none traps on its input. `clever checks --input` (this stream) lists every trap
  site whose condition depends on bytes received through an `export`'s parameters
  (data-dependence from the parameter through Flow), so a decoder that still traps on
  malformed input is visible; `@noabort` (§4.3) turns that into a compile-time obligation.
- **Data-class `copy`** exists (`r.copy(f = v)`); v3 extends it to enum payload variants
  under a smart cast (`e.copy(tag = 1u8)` has type `E`) and to value classes.
- **Named and default arguments.** At a call (functions, constructors, `copy`), positional
  arguments come first, then named ones `name = e`; each parameter at most once; a
  parameter without an argument takes its default or is an error. **Evaluation order is
  the order the arguments are written**, then defaults in parameter order. A default is an
  expression over constants and *earlier* parameters, type-checked once at the declaration
  and copied into each call (so it is visible in Core). `extern` and `export` functions may
  have defaults (call side only; the ABI is unchanged). Function-typed parameters (§3.5)
  may not have defaults.
- **Extension and member functions.** `fun T.f(this, ...)` declares `f` for receiver head
  `T` (`U64`, `Array`, `Bytes`, a `data`, an `enum`, a value class, or a generic head
  `Buf<T>` with poly). The receiver parameter is `this` (by value), `&this` or
  `&mut this`; inside, fields are reachable unqualified. Members written inside a `data`,
  `enum` or `value class` body are extension functions of that type. `x.f(args)` resolves
  by one table lookup, in this order: builtin method of `x`'s type; field of function
  type (none in v3); extension `(head(typeof x), f)`. Declaring an extension whose name is
  a builtin method of that head, or two extensions with the same head and name, is an
  error at the declaration. No implicit borrowing beyond the v0 rule: a `&this` receiver
  borrows the place `x`, a `&mut this` receiver needs a writable place.
- **Value classes.** `value class C(val v: T)`: a distinct type with exactly the
  representation of `T` (Flow, C, ABI, Lean `structure` with one field). No implicit
  conversion either way; `C(e)` constructs, `c.v` reads. Its `requires` clauses are checked
  at every construction (trap `precondition failed`, SPEC-v1 §6) and become facts about
  `c.v` wherever a `C` is in scope (v2 fact set). `==` exists when `T` has it.
- **Equality.** `==` / `!=` on enums, records and value classes is structural (same
  variant, fields equal in order) and exists exactly when every field type has `==`. After
  `poly` lands it is the `Eq` instance that `@derive(Eq)` generates; before, builtin.

### 1.3 Semantics and layout

Values of an enum are aggregates like records. **Layout** (in `Core.Types`, the single
source of truth): tag width `t` = repr width if declared, else `U8` for at most 256
variants, else `U16`; the tag is at offset 0 and holds the discriminant (declared, or the
variant's index). Payload offset `p = alignUp(t, a)` where `a` is the largest alignment of
any payload field; each variant's fields are laid out from `p` like a record; size =
`alignUp(p + max payload size, max(t, a))`; alignment `max(t, a)`. Every byte not belonging
to the current variant's fields is **zero** (a constructor writes the whole object), so
exported enum memory is deterministic. `Option<T>` and `Result<T, E>` use exactly this
layout (no niche optimisation in v3: layout must be computable without knowing which
values are impossible).

Evaluation: constructor arguments left to right (as written, §1.2), then the object is
built. `when`: subject, then patterns in order (literal patterns compare, variant patterns
test the tag), then the chosen body. `x?.m(a)`: `x`, then the test, then `a` and the call.
`?:`: left, test, right only if null. `e?`: `e`, then test. `!!`: operand, then the test and
trap. A value-class `requires` is evaluated after the argument and before the object
exists. No new trap besides `unwrap`, `precondition failed` (value classes) and the traps
of the expressions involved.

### 1.4 Lowering

| Stage | Lowering |
|---|---|
| Core | `Expr.construct ty variant args`, `Expr.tag e`, `Expr.match scrut arms default` (each arm: pattern, optional smart-cast binder, body), `Expr.variantField e variant i` (unchecked; only under a smart cast). `?.`, `?:`, `?`, `!!`, defaults, named arguments and extension calls are desugared by Elab into these and ordinary calls; Core has no Kotlin sugar |
| Flow | An enum value lives in memory (`alloca`), like a record; construct = `memset 0` + tag store + field stores; `match` = tag load + `ite` chain in arm order (a `switch` instruction is not added; the optimizer may turn dense chains into a jump table later); field read = load at the variant's offset. By-value enum parameters and results use the record ABI (pointer / `sret`) |
| interp | nothing new (Flow loads, stores, branches) |
| C | as records; tag as `uint8_t`/`uint16_t`/repr type |
| wasm-c | as records |
| wasm-direct | skip (frozen); whatever compiles through its record path may pass |
| lean | `enum E` ↦ `inductive E` with the same constructors and field names, `deriving Repr, BEq, DecidableEq, Inhabited`; payload variant `E.V` as smart-cast type ↦ the constructor's fields bound by `match`; `Option` ↦ Lean `Option`; `Result` ↦ `Clever.Result ε α` (`ok`/`err`, defined in the model prelude; Lean's `Except` stays reserved for traps); `when` ↦ `match` with arms in order; value class ↦ one-field `structure`; repr enums get `E.discriminant : E → UIntN` and `E.fromDiscriminant`; `unwrap` trap ↦ `throw Trap.unwrap` |

### 1.5 Proven, tested, trusted

| Claim | Status |
|---|---|
| Exhaustiveness, smart-cast soundness (a `variantField` is read only under its tag) | tested (Elab is not proven); the interpreter reports reading a field of another variant as an **error** (Lower emits an `assume tag == V` in debug interp builds) |
| Layout identical on all targets | tested (`tools/clvsig.py` round-trips every enum case across C and wasm) |
| `?`, `?.`, `?:` desugaring equals its definition | tested by `tests/cases/adt_sugar_*` comparing with the hand-written `when` |
| Lean `inductive` equals Flow layout semantics | tested (lean target) |

### 1.6 Required tests

`tests/cases/adt_*.clv` with models in `tools/expects/data.py`: unit, payload and repr
enums (max discriminant, 256 and 257 variants: tag width change); every pattern kind;
exhaustive `when` as statement and expression; lazy arms (a trapping arm not taken); smart
casts in `when`, `if (x is ..)`, `if (x != null)`, after `if (x == null) return`; `?.` chains
with a null in the middle; `?:` with `return`, `break` and a value; `?` on `Result` and on
`T?`; `!!` on null and on `Err` (trap); `copy` on a variant; named arguments in every
order with side-effecting argument expressions (evaluation order observable through a
`&mut` counter); defaults referring to earlier parameters; extension functions on `U64`,
arrays, records, enums with `this`, `&this`, `&mut this`; value classes with and without
`requires` (trap). Enums and `Option`/`Result` as `export` parameters and results on C and
wasm-c. `err_adt_*.clv`: non-exhaustive `when`, unreachable arm, smart cast of a `var`,
`null` without expected type, `T??`, `?` with a different `E`, `?` outside a
`Result`/`Option` function, field access without smart cast, duplicate extension,
extension shadowing a builtin method, default referring to a later parameter, duplicate
named argument, discriminant out of repr range, 65,537 variants. The derived-decoder
property (zero trap sites) is tested in §3.9.

### 1.7 Files and stages

Files: `Clever/Core/Elab/Data.lean`, `Clever/Flow/Lower/Data.lean`,
`Clever/Backend/LeanModel/Data.lean`, `Clever/Cli/Data.lean` (`clever checks --input`),
`tests/cases/{adt,err_adt}_*`, `tools/expects/data.py`.

| Stage | Content |
|---|---|
| D0 | foundation F1–F7 (§0.8) |
| D1 | enums, `when`, smart casts, equality, layout, all four backends |
| D2 | `T?`, `?.`, `?:`, `!!`, `Result`, `?`; prelude methods |
| D3 | named and default arguments, extension and member functions, value classes, `copy` on variants, `clever checks --input` |
| D4 | recursive enums (needs `bytes` B1): a field whose type mentions the enum being declared is stored as a heap cell (RC, §2.3); the enum becomes a heap type; layout of the field is one pointer. No user-visible `Box` |

---

## 2. bytes: heap, memory model and collections

Owner: `bytes`.

### 2.1 Surface

```kotlin
@limits(heap = 64 MiB, stack = 1 MiB)                 // per program; consensus code states it

fun encodeCompact(out: &mut Buf<U8>, n: U64) {         // growable borrow
  if (n < 64u64) { out.push((n << 2).truncU8()) } else { ... }
}

fun events(n: U32): Bytes {
  var b = Bytes()                                      // owned, empty, no allocation yet
  for (i in 0u32 until n) { b.pushLe32(i) }
  b                                                     // moved out
}

fun twice(b: Bytes): (Bytes, Bytes) {
  val c = b.share()                                    // O(1): second reference, rc = 2
  (b, c)
}

fun total(m: &Map<AccountId, Account>): U128 {
  var t = 0u128
  for ((k, a) in m) { t = t + a.free }                 // ascending key order
  t
}

fun greet(name: String, n: U32): String = "hello ${name}, you have $n messages"

fun scratch(input: &Bytes): U64 = arena {             // everything allocated here is freed at once
  val parts = split(input)                             // heap values may not escape
  parts.len
}
```

Grammar additions: types `Buf<T>`, `Bytes`, `String`, `Map<K, V>`, `Set<K>`; literals
`b"text"` (Bytes from UTF-8 text with `\n \t \\ \" \xHH` escapes), `x"0a0b"` (Bytes from
hex), `"..."` (String, templates `$name` and `${expr}`, `\$` for a dollar); `arena { }`;
`for (x in e)` and `for ((k, v) in e)` over `Buf`, `Bytes`, `Map`, `Set`; the declaration
attribute `@limits(heap = N unit, stack = N unit)` with units `B`, `KiB`, `MiB`.

### 2.2 Types and APIs

- **`Buf<T>`**: an owned, growable, copy-on-write sequence of `T` (any value type except
  borrows; heap `T` allowed). Logic meaning: `List<T>` (Lean `Array T`, §2.9).
- **`Bytes`** in value position is `Buf<U8>`. In a **parameter position `&Bytes` and
  `&mut Bytes` keep their v1 meaning**: a borrowed byte view `(ptr, len)` of fixed length
  (`Slice<U8>`), with v1's ABI. 182 uses in `lib/` and `tests/` keep their meaning
  (SPEC-v1 §1.2 rule 7). An owned `Bytes` is a byte place, so it can be passed to them.
  To grow a buffer through a borrow, the parameter is `&mut Buf<U8>` (or `&mut Buf<T>`).
  `&Buf<T>` is a read borrow of the handle (rarely needed; `&Slice<T>` is preferred).
- **`String`**: `value class String(val utf8: Bytes)` in `lib/std/string.clv`, valid UTF-8
  by construction. Literals and templates build it; `String.fromUtf8(b: Bytes): String?`
  validates; `s.len` is the byte length; `s.utf8` the bytes; `codepoints()` iterates `U32`s;
  `==`, `compareTo` (bytewise = codepoint order). No indexing by character.
- **`Map<K, V>`**: ordered map; iteration in ascending key order; `K` must have the builtin
  order (integers, `Bool`, `Bytes`/`String` lexicographic, arrays, records, enums and value
  classes lexicographically by fields, variants by discriminant) or, after `poly`, an `Ord`
  impl. **No hash map exists in v3** (deterministic iteration, no hash-flooding). `Set<K>`
  is `Map<K, Unit>` with set methods.

| `Buf<T>` / `Bytes` method | Result | Traps |
|---|---|---|
| `Buf<T>()`, `Buf<T>.withCapacity(n)`, `Bytes()`, `Bytes.zeros(n)` | new value | `out of memory` |
| `b.len` | `U64` | |
| `b.get(i)` | `T?` (a `share` for heap `T`) | |
| `b[i]`, `b[i] = v` | element; write needs a `var`, a `&mut Buf` or a `&mut` record field | `index out of bounds` |
| `b.push(v)`, `b.append(s: &Slice<T>)`, `b.resize(n, fill)` | `Unit` | `out of memory` |
| `b.pop()` | `T?` | |
| `b.truncate(n)`, `b.clear()` | `Unit` (truncate to `min(n, len)`) | |
| `b.copyRange(off, n)` | `Buf<T>?` (`None` if out of range) | `out of memory` |
| `b.share()` | a second reference to the same contents | |
| `b.toArray<N>()`, `a.toBuf()` | `Array<T, N>?`, `Buf<T>` | `out of memory` (toBuf) |
| byte only: `getLe16/32/64/128(off)`, `getBe16/32/64/128(off)` | `U16?`..`U128?` | |
| byte only: `pushLe16..128(v)`, `pushBe16..128(v)` | `Unit` | `out of memory` |
| byte only: `b.sub(off, n)` etc. | the v1 slice place operations | v1 |
| `==`, `<` (Ord) | lexicographic | |

`Map<K, V>`: `Map<K, V>()`, `m.len`, `m.get(k: &K): V?` (a share for heap `V`),
`m.contains(k)`, `m.set(k, v)` (insert or replace), `m.remove(k): V?`, `m.first()`,
`m.last()`, `m.range(lo, hi)` (iteration over `lo <= k < hi`), `m.update(k) { v -> .. }`
(§2.8). `Set<K>`: `add`, `remove`, `contains`, `len`, iteration.

### 2.3 Ownership of heap values

- A **heap type** is `Buf`, `Bytes`, `String`, `Map`, `Set`, a recursive enum (§1.7 D4), a
  capability with a heap model (§4.4), or any record, enum, array or tuple containing one.
- Heap values are **affine**: assignment, passing by value and returning **move** them.
  Using a moved name is an error: `x was moved at line:col; write x.share() before the
  move to keep a second reference`. `share()` is the only way to get a second reference;
  it is O(1) (an RC increment). There is no implicit copy. (Script mode relaxes this, §7.1.)
- **Drops are implicit and exact**: a heap value that is not moved is dropped at the end
  of its scope, in reverse declaration order; a value overwritten by assignment is dropped
  first; a value moved on some paths only gets a *drop flag*. Drop order is part of the
  semantics only through memory accounting (§2.5).
- Borrows of heap values follow v0/v1: `&` and `&mut` parameters, never stored or returned.
  `&mut` grants element writes (in place when unique, else copy first: **copy-on-write**)
  and, for `&mut Buf`, growth.
- **Static values.** `const` and literal `Bytes`/`String` live in data segments and are
  *immortal* (§2.4); sharing and dropping them costs one compare.
- **No heap allocation inside `par for` / `par(gpu) for` bodies** (transitively): the
  allocation order would change the `out of memory` point between runs. Error:
  `par for bodies may not allocate (line:col: <what allocates>)`. Bodies may read captured
  heap values through `&`; `share()` and drops of captured values are errors.

### 2.4 Reference semantics in Flow

Flow gains (foundation F4), with these interpreter semantics:

| Addition | Interpreter semantics |
|---|---|
| pointers in memory | `store w64 a v` with `v : ptr` and `load dst w64 a` with `dst : ptr` are allowed anywhere (they were only allowed in `par` context blocks): an address occupies an 8-byte slot on every target (wasm stores the 32-bit address in the low half, zero high half), so layouts are target-independent |
| `Inst.halloc dst size align` | `size : bv 64`. If `heapUsed + cost(size) > limits.heap`, trap `out of memory`. Else `heapUsed += cost(size)` and `dst : ptr` := a fresh zero-filled block of `size` bytes aligned to `align` (≤ 16). `cost(s) = alignUp(s, 16) + 16`. Inside an arena (below), the block belongs to the innermost arena |
| `Inst.hfree p` | `p` must be the start of a live non-arena block (else interpreter **error**: compiler bug). `heapUsed -= cost(size)`; the block becomes inaccessible (later access is an error). On an arena block: no effect |
| `Inst.arenaEnter dst` | push a new arena; `dst : bv 64` := its id |
| `Inst.arenaExit a` | `a` must be the innermost arena (else error). Every block of the arena must have reference count 0 (else **error**: escape bug). `heapUsed -= Σ cost` of its blocks; pop |
| `Func.stackCost c` (`c > 0`) | at entry: if `stackUsed + c > limits.stack`, trap `stack overflow`; else `stackUsed += c`; at return `stackUsed -= c` |
| `Module.limits` | `{heap, stack : Nat}`, from `@limits` or the defaults heap 64 MiB, stack 1 MiB; printed into C and wasm as constants |

Addresses are not observable (no surface operation compares, prints or hashes them), so
each backend may place blocks anywhere; the interpreter uses its own allocator.

**Heap blocks.** Every block begins with a 32-byte header `{rc : U64, len : U64, cap : U64,
flags : U64}` (only `rc` for non-`Buf` cells); data starts at offset 32. `rc >= 2^62`
means *immortal* (static data). RC operations, COW and growth are **ordinary Flow code
generated by Lower** (helpers `clv$rc$inc`, `clv$rc$dec`, `clv$buf$reserve`,
`clv$drop$<T>`, ...) built from loads, stores, `halloc`, `hfree` and calls; backends need
nothing beyond the four instructions. Exact rules:

- `share(p)`: if `rc < 2^62`, `rc += 1` (no overflow possible below 2^62 within any heap
  limit).
- `drop(p)`: if `rc >= 2^62` nothing; else `rc -= 1`; if it reaches 0, drop each heap
  field/element in index order, then `hfree p`.
- A write through a unique owner (`rc == 1`) is in place; otherwise the contents are
  copied to a new block (`rc` of the old one decremented) first.
- **Growth policy** (affects accounting, so it is specified): a `Buf` needing capacity
  `need` elements with current `cap` gets `newCap = max(need, 2 * cap, ceil(32 / size(T)))`;
  `Buf()` allocates nothing until the first push (`ptr` = the shared immortal empty block).
  `withCapacity(n)` allocates exactly `n`.

**Host ABI for heap values** (exports): an owned heap parameter or result is a pointer to
its block; the C header and wasm exports provide `clv_bytes_new(len) -> ptr`,
`clv_bytes_data(ptr) -> ptr`, `clv_bytes_len(ptr) -> u64` and `clv_drop(ptr)`; ownership of
a parameter passes to Clever, of a result to the host. `&Bytes` parameters keep the
`(ptr, len)` ABI of v1.

**Allocators.** C: `runtime/clever_heap.c` on `malloc`/`free` with the abstract
accounting in a global counter (`_Thread_local` is not needed: no allocation in parallel
regions). wasm-c: the same file compiled freestanding with a first-fit free-list allocator
over `__builtin_wasm_memory_grow`; with `--heap=host` (Substrate) it calls the imports
`ext_allocator_malloc_version_1` / `ext_allocator_free_version_1` instead. The abstract
accounting is the same in every variant, so `out of memory` happens at the same allocation
everywhere; a *real* allocation failure before the abstract limit is reached is a runtime
abort reported as `ERROR` (a bug or an undersized host), never a trap.

### 2.5 Deterministic resource limits

DESIGN §10: every node must fail the same way. Both limits are part of the program
(`@limits`, or the defaults), and both traps are defined on **abstract** quantities that
every backend computes identically:

- **Heap**: `heapUsed` as in §2.4. It depends only on the sequence of `halloc`/`hfree`/arena
  operations, which the reference semantics fixes (strict left-to-right evaluation, drops
  at specified points, specified growth policy).
- **Stack**: a check point is (a) every `export` and `main`, and (b) every function in a
  recursive strongly connected component of the Core call graph. `frameCost(f) = 32 +
  alignUp(Σ sizeOf(t), 16)` over `f`'s parameters and local bindings (Core types; a heap
  handle is 8). `chainCost(f)` for a check point `f` is the maximum, over call paths that
  start at `f` and stop before the next check point, of the sum of `frameCost`s on the path.
  Lower sets `Func.stackCost = chainCost(f)` for check points and 0 elsewhere. A program
  without recursion therefore checks once per export call, against a bound computed at
  compile time.
- Costs are computed on Core, before optimization, and carried by the function through
  inlining (the optimizer keeps the entry check of an inlined check point as an
  `Inst.stackEnter`/`stackExit` pair, an F4 addition used only by the optimizer), so the
  optimized and reference paths trap at the same call.
- `par for` workers start with the caller's `stackUsed` (the runtime passes it), so a
  parallel run traps where the sequential one does.
- **Real stacks must be at least as deep.** The C runtime runs exports on a thread whose
  stack is `8 × limits.stack + 1 MiB`; wasm-c links with `-z stack-size=` of the same value.
  `clever c --check-stack` (trust §6.6) compiles with `-fstack-usage` and fails if the real
  frames along any abstract chain exceed the real stack. A real stack overflow before the
  abstract one is a bug (`ERROR`).
- **Lean model**: resources are not modelled (a law says nothing about runs that trap
  `out of memory` or `stack overflow`). `tools/difftest.py` reports the lean target as
  `skip: resource trap` when the interpreter's result is one of these traps.

### 2.6 Arenas

`arena { body }` is a block expression. Rules (compile errors otherwise): its result type
and the type of every assignment inside it to a place declared outside it are **heap-free**;
no `share()` of a value created inside is stored outside. Inside, heap values work as
everywhere (RC, COW). Semantics: `arenaEnter` before, `arenaExit` after; every block
allocated inside belongs to the arena and is released at exit. Drops inside still run
(so heap values from outside that were moved in are released correctly); only the memory
of arena blocks is returned at exit, in one step. The interpreter checks at exit that every
arena block is dead (an escape is a compiler bug). Runtime: a bump region per arena
(C, wasm-c); `hfree` of an arena block is a no-op.

### 2.7 Strings and templates

A template `"a ${e} b"` elaborates to: a new `Buf<U8>`, `pushStr` of each literal piece,
and for each `${e}` a call of the formatter of `e`'s type, left to right; the result is
wrapped in `String`. Formatters: integers in decimal (signed with `-`), `Bool` as
`true`/`false`, `String` as is, `Bytes` as lowercase hex, `Unit` as `()`, and, after
`poly`, any type with a `Show` impl (`@derive(Show)` renders like §0.8 F7). Hex and
padding: `${x.hex()}`, `${x.padStart(8, '0')}` are ordinary methods. No locale, no floats
in templates.

### 2.8 Yield accessors (after poly P4)

Lending out of a structure without lifetimes (DESIGN §6) uses templates (§3.4):
`m.update(k) { v -> v.free = v.free - x }` calls the lambda with `&mut V` for the value at
`k`, if present, and returns `Bool` (whether it was present); `b.withSlice(off, n) { s ->
.. }` lends `&mut Slice<T>`. The lambda cannot store the borrow (template rules), so no
lifetime is needed. `Map.update` on a shared map copies first (COW).

### 2.9 Lowering

| Stage | Lowering |
|---|---|
| Core | `Ty.buf`; `Map`, `Set`, `String` are library types (`lib/std/{map,string}.clv`), written in Clever over `Buf` (Map v3.0: a sorted `Buf<Pair<K,V>>` with binary search, O(n) insert; a B-tree may replace it later behind the same API and the same Lean model); builtin `Buf` methods are Core nodes `Expr.bufOp`; Elab inserts `share`/`drop` and drop flags (`Clever/Core/Drops.lean`, after Ownership) |
| Flow | `halloc`/`hfree`/arena instructions, generated helpers (§2.4), `stackCost` |
| interp | heap region and allocator in `Interp.lean`; use-after-free, double free, arena escape and a non-zero `heapUsed` after an export returns (minus returned values) are **errors** (leak check) |
| C | `runtime/clever_heap.{c,h}`; helpers are plain C functions from Flow |
| wasm-c | the same runtime, freestanding; `--heap=builtin` (default) or `--heap=host` |
| wasm-direct | skip (frozen) |
| lean | `Buf T` ↦ `Array T`; `Bytes` ↦ `Array UInt8` (with `toList` lemmas: the logic meaning is `List UInt8`); `String` ↦ one-field `structure`; `Map K V` ↦ `Clever.Map K V := List (K × V)` kept strictly sorted by every operation (sortedness is a proven lemma of the model prelude, not a subtype); `share` ↦ identity; drops, arenas, limits erased; growth policy invisible |

### 2.10 Proven, tested, trusted

| Claim | Status |
|---|---|
| RC is exact: no use after free, no double free, no leak, arenas never escape | tested (interp errors on every violation, on every test); proof target of §11.4 |
| The heap runtime (Flow helpers + allocator) refines the `Array T` model | tested (differential); proof target of §11.4 (until then the trust report lists `heap runtime refines model: tested`) |
| `out of memory` and `stack overflow` at the same point on every backend | tested (`tests/cases/mem_limit_*` on interp, C, wasm-c with `-O0` and `-O3`) |
| Real stack ≥ abstract stack | checked per build by `--check-stack` (§6.6), else tested |
| `Map` operations keep keys sorted; `get` after `set` | proven in the model prelude (`Clever.Map` lemmas) and laws in `lib/std/map.clv` |

### 2.11 Required tests

`tests/cases/heap_*.clv` with models in `tools/expects/bytes.py`: push/pop/append/resize
around capacity boundaries (growth policy visible through `withCapacity` + accounting);
COW after `share` (write to one, read the other); immortal literals shared and dropped
10^6 times; nested heap values (`Buf<Bytes>`, `Map<Bytes, Buf<U32>>`) dropped in order;
drop flags (moved on one branch); arenas with heavy allocation; every getter at offsets
`len-k` for `k` in 0..17 returning `None` correctly; `String.fromUtf8` on the Unicode test
vectors (overlong, surrogates, truncated sequences); templates of every formatter;
`Map` with 0, 1, 1000 keys inserted in random and sorted order, iteration order, `range`,
`remove`; `Set`. `mem_limit_*`: `out of memory` exactly at the allocation the Python model
predicts, for heap limits 1 KiB..1 MiB; `stack overflow` for recursion at depth limits;
both traps identical across interp, C and wasm-c. `err_heap_*.clv`: use after move,
`share` of a moved value, heap value escaping an arena (result and assignment), allocation
in a `par for` body (direct and through a call), `&mut Bytes` used to `push` (error points
to `&mut Buf<U8>`). Export tests passing and returning `Bytes` on C and wasm-c (host
frees). `--heap=host` linked against a stub Substrate allocator in `tests/heap/host/`.

### 2.12 Files and stages

Files: `Clever/Core/Elab/Bytes.lean`, `Clever/Core/Drops.lean`, `Clever/Flow/Lower/Bytes.lean`,
`Clever/Flow/Heap.lean` (helper generation, stack costs), `runtime/clever_heap.{c,h}`,
`lib/std/{map,string,set}.clv`, `Clever/Backend/LeanModel/Bytes.lean`, `tests/cases/{heap,
err_heap,mem_limit}_*`, `tests/heap/`, `tools/expects/bytes.py`.

| Stage | Content |
|---|---|
| B0 | Python models; interp heap (F4 filled) |
| B1 | `Buf<T>`, `Bytes`, `share`, drops, COW, literals, all backends, ABI |
| B2 | limits and check points (§2.5), arenas, `--heap=host` |
| B3 | `Map`, `Set` (after poly P2), `String` and templates |
| B4 | yield accessors (after poly P4), `Show` formatting |

---

## 3. poly: polymorphism, traits, derive, templates, recursion

Owner: `poly`.

### 3.1 Surface

```kotlin
data Pair<A, B>(val first: A, val second: B)

trait Ord {
  fun compare(&this, other: &This): Ordering
  fun lt(&this, other: &This): Bool = compare(this, other) == Ordering.Less   // default
}

trait Monoid {
  fun empty(): This
  fun combine(this, other: This): This
  law assoc(a: This, b: This, c: This): combine(combine(a, b), c) == combine(a, combine(b, c))
  law unit(a: This): combine(empty(), a) == a && combine(a, empty()) == a
}

impl Ord for AccountId { fun compare(&this, other: &AccountId): Ordering = raw.compare(other.raw) }
impl<T: Ord> Ord for Option<T> { ... }

value class Balance(val v: U128) : Ord by v               // delegation

@derive(Eq, Ord, Show, Codec<Scale>)
data Transfer(val dest: AccountId, val amount: Compact<U128>)

fun <T: Ord> max(a: T, b: T): T = if (a.lt(b)) b else a

fun <T> Buf<T>.forEachIndexed(&this, f: (U64, &T) -> Unit) {     // template parameter
  for (i in 0u64 until len) { f(i, this[i]) }
}

fun sumAmounts(xs: &Buf<Transfer>): U128 {
  var t = 0u128
  xs.forEachIndexed { i, x -> t = t + x.amount.v }                 // trailing lambda, &mut capture of t
  t
}

operator fun Fp.plus(this, other: Fp): Fp = add(this, other)

fun len(xs: Chain): U64 = when (xs) {                                // structural recursion
  Chain.End -> 0u64
  is Chain.Link -> 1u64 + len(xs.next)
}

fun gcd(a: U64, b: U64): U64 decreases (b) = if (b == 0u64) a else gcd(b, a % b)
```

### 3.2 Type parameters and Mono

- Type parameters on `fun`, `data`, `enum`, `value class`, `trait` methods (not on traits
  themselves in v3), `impl` and extension functions: `<T>`, bounds `<T: Ord>`,
  `<T: Ord + Show>`, or `where T: Codec<Scale>` after the signature. Type arguments are
  types; `const` parameters remain v2 `module` parameters (no `<N: U64>` in v3).
- **Generic bodies are checked once**, against their bounds (like Rust, unlike C++
  templates): inside `max`, `a.lt(b)` is legal because `T: Ord`; `a + b` is not. Errors are
  reported at the definition, not at the instance.
- **Mono** (`Clever/Core/Mono.lean`, after Ownership, before Lower): every generic
  function, type and impl used with concrete type arguments is copied with the arguments
  substituted, named `f<U64,Bytes>` (C symbol `f$U64$Bytes`, mangled as SPEC-v2 §3.3);
  trait method calls on a type parameter become direct calls of the chosen impl's method.
  Flow, C and wasm only see monomorphic code. More than 10,000 instances, or an instance
  chain that grows a type (polymorphic recursion), is an error showing the chain.

### 3.3 Inference rule (local, no search)

At a call `f(a1, ..., an)` of `fun <T1..Tk> f(p1: P1, ..., pn: Pn): R`: elaborate the
arguments left to right; for each `i`, match `Pi` against the argument's type by
**first-order matching** (a type variable not yet fixed is fixed by its first occurrence;
later occurrences must be equal, no subtyping, no conversion). Type variables still
unfixed are taken from the expected type of the call (annotation, parameter, return type),
matched the same way. Anything still unfixed is the error `cannot infer T in f: write
f<..>(..)`. Explicit `f<U64>(x)` is always allowed. A lambda argument is elaborated after
the other arguments, with its parameter types taken from the fixed `Pi`. `val b = Buf()`
without an annotation is therefore an error; `val b: Buf<U8> = Buf()` and `Buf<U8>()` work.

### 3.4 Traits and coherence

- `trait Name { members }`: method signatures with optional default bodies, `This` for the
  implementing type, associated constants `const SIZE: U64`, and `law`s. Supertraits:
  `trait Ord : Eq`. No associated types, no trait type parameters except formats in
  `Codec<F>` (a trait may take type parameters that are only used as markers, §3.6).
- `impl Trait for Head<params>` gives every method without default, may override
  defaults, and proves (or leaves unproven) each law; an unproven trait law is reported
  like any law (tested by `clever test`, or `assumed`).
- **Coherence rules** (each checked at the `impl`, error otherwise):
  1. at most one impl per (trait, head type constructor) in the whole program;
  2. **orphan rule**: the impl is in the package (file before `packages`) of the trait or
     of the head type;
  3. no blanket impls (`impl<T> Tr for T`);
  4. a generic impl's bounds are on the head's own parameters only.
- **Resolution** of `T: Tr` for a concrete `T` is a table lookup by (trait, head of `T`),
  then the same for each bound of that impl on `T`'s arguments; the argument types are
  strictly smaller, so this terminates and never backtracks. There are no trait objects:
  every call is static after Mono.
- **Builtin impls**: `Eq`, `Ord`, `Show` for integers, `Bool`, `Unit`, `Bytes`, `String`,
  arrays and tuples; `Monoid`/`CommMonoid` instances are never builtin (they need laws).
- **`by` delegation**: `value class C(val v: T) : Tr by v` and `data D(..., val f: T) : Tr
  by f` generate an impl whose methods unwrap `This` and call `T`'s impl; laws carry over by
  a generated proof (`simp` on the unwrapping).
- **Operators**: `operator fun T.plus(this, other: U): R` and likewise `minus`, `times`,
  `div`, `rem`, `unaryMinus`, `get` (`a[i]`), `set` (`a[i] = v`); `==`/`!=` use `Eq`;
  `< <= > >=` use `Ord.compare`. Resolution by the left operand's type head, exact; no
  operator for builtin integer, `Bool` or vector types may be declared (error); `+%`, `-%`,
  `*%`, shifts and bitwise operators are not overloadable. `a += b` is `a = a + b`.

### 3.5 Templates: lambdas and trailing lambdas

- A parameter of function type `(A1, ..., An) -> R` (optionally `partial`/`suspend`
  prefixed, §4.2; optionally `once`) makes the function a **template**. Function-typed
  values are **second class**, like borrows: they can be called, or passed on as the
  argument of another template's function parameter; they cannot be stored in a variable,
  field, collection, returned, or captured by another lambda that escapes.
- Lambda syntax `{ x, y -> body }`, `{ body }` with the implicit parameter `it` when the
  expected type has one parameter; a lambda as the last argument may follow the call's
  parentheses (trailing lambda), and `f { .. }` omits empty parentheses.
- **Captures** are by borrow: a name read inside is a `&` capture, a `var` assigned inside
  is a `&mut` capture. The aliasing rules of call arguments apply to captures for the
  duration of the template call (a `&mut`-captured root may not be another argument).
  An owned heap value moved inside the lambda makes it `once`: the template parameter must
  be declared `once (..) -> R` and the template body may call it at most once on every path
  (checked syntactically: one call, not inside a loop). This is the affine closure of
  DESIGN §4.
- Lambdas may not `return`, `break` or use `?` out of the enclosing function (error:
  `non-local exit from a lambda`); their value is their last expression.
- **Mono** specialises each template per call site: the lambda becomes a function
  `outer$lam<line>_<col>(captures..., params...)` (captures as `&`/`&mut`/by-value
  parameters) and the template copy calls it directly. No closure objects, no indirect
  calls exist in Flow.
- **Stored closures** (`Fn` values for the program fragment) are stage P6 and are
  defunctionalised: each function type that is stored gets an enum of the lambdas stored at
  that type, with a heap-allocated environment, and an `apply` match. Still no indirect
  calls.

### 3.6 Derive

`@derive(...)` on `data`, `enum` and `value class` generates ordinary Clever impls, printed
by `clever expand --derive F.clv`:

| Derive | Generates | Laws |
|---|---|---|
| `Eq` | structural `==` | reflexivity, symmetry (proven by the generated `decide`/`simp` script) |
| `Ord` | lexicographic by field order, variants by discriminant | total order laws (proven) |
| `Show` | rendering of §0.8 F7 | none |
| `Arbitrary` | generator for `clever test` (§7.2) | none |
| `Codec<F>` | `encode(&this, out: &mut Buf<U8>)`, `decode(b: &Bytes, off: U64): Result<Decoded<This>, DecodeError>` composed field by field from each field type's `Codec<F>` impl; enums encode the tag with `F.encodeTag` | `roundtrip`, `canonical` (below) |

`trait Codec<F>` is declared in `lib/std/codec.clv`; formats are marker types
(`data Le`, `data Scale` in `lib/std/codec/{le,scale}.clv`) with impls for the primitive
types (`Codec<Scale> for U32` fixed little-endian; `Compact<T>` value class with SCALE's
compact integers; `Buf<T>` with a compact length prefix; `Option`, `Result`, enums with a
one-byte tag). The laws, for every `x`, prefix `p` and suffix `s`:

```
law roundtrip: decode(p ++ enc(x) ++ s, p.len) == Ok(Decoded(x, p.len + enc(x).len))
law canonical: decode(b, off) == Ok(Decoded(x, n)) implies b[off until n] == enc(x)
```

A derived impl's laws are proven by the generated script `exact Codec.seq_roundtrip ..`
from the field impls' laws (lemmas in the model prelude of `lib/std/codec.clv`); the
status of a derived law is the weakest status among the field laws it uses, and the trust
report says which. Derived decoders contain no trap site: every read goes through
`T?`-returning getters and `?` (§1.2 rule on malformed input), which `tests/cases/derive_*`
check with `clever checks`.

### 3.7 Recursion in the logic fragment

- A `fun` may call itself or functions of its strongly connected component (mutual
  recursion; declaration order never matters). Each recursive call must be justified by
  one of:
  1. **Structural**: the function has a parameter of a recursive enum type, and at every
     recursive call (within the SCC, at the same parameter position of the callee) the
     argument is a field of a smart-cast variant of that parameter (a strict subterm). Checked
     syntactically.
  2. **Measure**: `decreases (m)` after the signature, `m` an unsigned integer expression
     or a tuple `(m1, m2)` (lexicographic) over the parameters, given on every function of
     the SCC. At each recursive call Lower evaluates the callee's measure on the new
     arguments and traps `recMeasure` unless it is strictly smaller (lexicographically) than
     the caller's. The check is a trap site like any other and leaves only by proof (the
     v2 `checks` engine handles it like a `while` measure).
- Without either: error `recursive function needs a structural argument or decreases (..);
  or make it partial fun` (§4.2).
- The stack limit applies (§2.5): recursive functions are check points.

### 3.8 Lowering

| Stage | Lowering |
|---|---|
| Core | `Ty.tvar`, generic `Func`/`AdtDef`/`Impl` with bounds; trait method calls as `Expr.traitCall tr method tyArgs args` until Mono; lambdas as `Expr.lam` only as template arguments |
| Mono | instances, impl selection, template specialisation, derived code (already Core) |
| Flow, interp, C, wasm-c | unchanged (monomorphic, first-order); recursion is ordinary calls with `stackCost`; `recMeasure` checks are ordinary guards |
| wasm-direct | skip (frozen) for programs using heap or recursion; monomorphic scalar code may pass |
| lean | **generic** definitions: a trait ↦ Lean `class` (methods and laws as fields of the class or as separate theorems over the class), an impl ↦ `instance` (Lean's instance resolution is used only inside the model, where coherence is already guaranteed), a generic function ↦ a Lean def with instance-implicit arguments, so laws can be stated and proven generically. Each Mono instance used by the program also gets `theorem f$U64.mono : f$U64 = @f UInt64 _ := rfl` (§6.3). Structural recursion ↦ Lean structural recursion; `decreases` ↦ `termination_by` with `decreasing_by` discharged from the `recMeasure` guard (`if h : m' < m then .. else throw Trap.recMeasure`); templates ↦ Lean higher-order functions (the lambda is a Lean `fun`), `&mut` captures by state passing through the lambda's result |

### 3.9 Proven, tested, trusted

| Claim | Status |
|---|---|
| Mono preserves meaning | proven per instance in the Lean model by the `rfl` theorems (§6.3) for logic-fragment code; Mono itself (the pass) is tested |
| Coherence and resolution terminate | tested (the rules are syntactic) |
| Derived laws | proven when the field laws are (generated scripts); status otherwise as §3.6 |
| Template specialisation | tested; the Lean model uses the unspecialised higher-order form, so a law is about the template, linked by the `rfl` theorem of the instance |
| Termination of recursion | structural: proven (Lean accepts the definition); measures: checked (trap), proven when the check is discharged |

### 3.10 Required tests

`tests/cases/poly_*.clv`: generic functions and data with one, two and three parameters;
inference from arguments, from the expected type, and explicit; bounds with defaults and
overrides; supertraits; generic impls (`Ord for Option<T>`); associated constants; `by`
delegation; every operator; templates with `&` and `&mut` captures, `it`, trailing lambdas,
nested templates, `once` lambdas moving a `Bytes`; derive of each kind on records, enums
and value classes; `Codec<Scale>` against the vectors of `parity-scale-codec` (compact
integers at every boundary 2^6, 2^14, 2^30, 2^64-1, `Vec<u8>` lengths, `Option`, enums)
recorded in `tests/vectors/scale/` from the Rust crate (the quantus `scale/` oracle), and
every non-canonical compact rejected with `Err`; structural recursion over a recursive
enum of depth 10^4; mutual recursion; `decreases` with lexicographic measures; a measure
that does not decrease (trap). `err_poly_*.clv`: uninferable type argument, body using an
operation not in its bounds, two impls for one head, orphan impl, blanket impl, operator on
`U64`, storing a lambda, returning a lambda, non-local `return` in a lambda, a `once`
lambda called twice or in a loop, `&mut` capture aliasing another argument, recursion
without justification, structural recursion on a non-subterm, polymorphic recursion. The
`.mono` theorems check in `tests/leanmodel/` for every `poly_*` case.

### 3.11 Files and stages

Files: `Clever/Core/Elab/Poly.lean`, `Clever/Core/Mono.lean`, `Clever/Core/Traits.lean`
(impl table, coherence), `Clever/Core/Derive.lean`, `Clever/Core/Recursion.lean`,
`Clever/Backend/LeanModel/Poly.lean`, `lib/std/{prelude,ord,show,codec}.clv`,
`lib/std/codec/{le,scale}.clv`, `tests/cases/{poly,err_poly,derive}_*`,
`tests/vectors/scale/`, `tools/expects/poly.py`.

| Stage | Content |
|---|---|
| P0 | Python models, SCALE vectors |
| P1 | generic functions, inference rule, Mono for functions |
| P2 | generic `data`/`enum` (then `Option`/`Result` move to the prelude, §0.7), extension functions on generic heads |
| P3 | traits, impls, coherence, laws in traits, `by`, operators, Lean classes |
| P4 | templates, lambdas, trailing lambdas, `once` |
| P5 | derive (`Eq`, `Ord`, `Show`, `Arbitrary`, `Codec<F>`) with laws; recursion (§3.7) may land any time after P1 |
| P6 | stored closures (defunctionalised); needed only by `concurrency` |

---

## 4. effects: fragments, capabilities, interop

Owner: `effects`.

### 4.1 Surface

```kotlin
// A model of storage: plain data, provable.
data MapStorage(val kv: Map<Bytes, Bytes>, val layers: Buf<Map<Bytes, Bytes?>>)
fun MapStorage.get(&this, key: &Bytes): Bytes? = ...
fun MapStorage.set(&mut this, key: &Bytes, value: &Bytes) { ... }

// The deployed storage: the host's, refined by the model.
cap class HostStorage models MapStorage {
  extern fun get(&this, key: &Bytes): Bytes?          = "ext_storage_get_version_1"
  extern fun set(&mut this, key: &Bytes, value: &Bytes) = "ext_storage_set_version_1"
}

// Logic fragment: total, provable, state passing through &mut.
fun transfer(s: &mut HostStorage, from: AccountId, to: AccountId, amount: U128): Result<Unit, Error>
  requires amount > 0u128
{ ... }

law transfer_conserves(s: MapStorage, f: AccountId, t: AccountId, x: U128):
  total(s) == total(transferM(s, f, t, x).state)     // transferM: the model instance, §4.6
  proof by ...

pure extern fun blake2b256(data: &Bytes): Array<U8, 32> models Blake2b.hash256  // C accelerator

partial fun serve(io: &mut Io) { while (true) { ... } }   // program fragment: may diverge

fun main(io: Io) {                                        // the only root of authority
  val out = io.stdout()
  out.println("hello")
}
```

### 4.2 The two fragments

| Declaration | Fragment | May | May call |
|---|---|---|---|
| `fun` | logic | terminate (bounded `for`, `while .. decreases`, justified recursion §3.7), trap | logic only |
| `partial fun` | program | additionally diverge: `while (c)` without `decreases`, `loop { }`, unjustified recursion | logic and `partial` |
| `suspend fun` | program | additionally suspend (§10) | everything |

- **Program may call logic; logic never calls program** (error at the call:
  `fun f is logic and cannot call partial fun g`). Laws, contracts, `const fun` and
  `comptime` are logic. Templates inherit the effects of their lambda arguments: a template
  declared `fun` with a parameter `f: partial (A) -> B` is `partial`.
- Capabilities (§4.4) are values and are usable in **both** fragments: their effects are
  modelled by state passing, so they do not make code partial.
- **Lean model**: logic functions are `def`s as today. Program-fragment functions are
  emitted as `partial def` (executable by the lean target, opaque to proofs): proofs see
  them only through their contracts (`requires`/`ensures` become hypotheses of the laws
  that mention them, as for `extern`). A program-fragment function that the lean target
  cannot run (`suspend`, world I/O) is reported `skip: program fragment`.

### 4.3 Effects in types

`Eff = {abort, partial, suspend}` (foundation F2). For every function the elaborator
infers the set bottom-up over the call graph (SCCs together): `abort` if any trap site
remains in its Core or a callee has `abort`; `partial`/`suspend` from the declaration and
callees. The declared form bounds the inferred one (`fun` excludes `partial`, `suspend`).
Function types write `partial`/`suspend` explicitly; `abort` is always allowed in a
function type. `clever check --effects F.clv` prints every function's set.

`@noabort` on a declaration is an obligation: after the v2 `checks` engine has run with the
proof manifest, the function and everything it calls must have **no remaining trap site**
(every check removed by proof or analysis, no `!!`, no `trap`). It is checked by
`clever prove` and `clever trust`, not by `clever check` (which cannot see proofs), and the
trust report lists it as `noabort: proven` or `noabort: FAILED (sites ...)`. `clever c`
with `--require-noabort` fails the build on a failed obligation.

### 4.4 Capabilities

- A **capability** is a value of a `cap class` type. User code can never construct one: a
  `cap class` has no constructor. Capabilities enter a program only as parameters of `main`
  and of `export` functions (§4.5), and are passed down by value (moved), by `&` or by
  `&mut`. A `share()` of a capability is allowed only for capabilities with no model state
  (`Out`, `Clock`); state capabilities are affine.
- `cap class C models M { members }`: `M` is an ordinary data type (the **model**). Every
  member is an `extern fun` with a `this`/`&this`/`&mut this` receiver and a host symbol, or
  an ordinary function (an *attenuation*: it returns another capability built from this
  one). For every `extern` member, an extension function of `M` with the same name and the
  same signature (with `M` for `C`) must exist: it is the member's meaning.
- **Two kinds of model**:
  - *state* models (storage, output logs, counters): the model is the state itself
    (`MapStorage`); the host implementation is assumed to refine it (§4.7).
  - *oracle* models (clock, randomness, input, network): the model is the sequence of
    answers the outside world will give (`data ClockModel(val readings: Buf<U64>, val
    next: U64)`); reading consumes one. Code that uses an oracle is deterministic given the
    oracle, so laws quantify over it.
- **Standard capabilities** (`lib/std/cap.clv`): `Io` (root; members `stdout(): Out`,
  `stderr(): Out`, `stdin(): In`, `args(): Buf<String>`, `fs(): Fs`, `clock(): Clock`,
  `rng(): Rng`, `net(): Net`, `gpu(): Gpu` reserved), `Fs` (attenuations `under(path)`,
  `readOnly()`), `Out`, `In`, `Clock`, `Rng`, `Net`. Their externs are provided by
  `runtime/clever_io.c` (C), by the interpreter (`clever run` with a sandbox root and
  seeded oracles: `--clock`, `--seed`), and by host imports on wasm.

### 4.5 No ambient authority

1. Only `main(io: Io)` receives `Io`. `main` exists only in programs built as executables
   (`clever c --exe`, `clever run`, scripts).
2. An `export` may take capability parameters of any `cap class` except `Io`; on the ABI
   they take no argument (the host is the authority for the module it loads), and the
   module's export table lists them (`clever trust` prints them per export; the lockfile
   records them, §8.4).
3. Every `extern fun` that is not a capability member must be `pure extern`: deterministic,
   no side effects, its meaning given by `models f` (a Clever function with the same
   signature) or by `ensures` clauses. An effectful extern outside a `cap class` is a
   compile error: `extern fun f has effects only a capability can grant; declare it in a
   cap class, or pure extern with a model`.
4. Consequently a function whose parameters contain no capability performs no I/O,
   transitively, by typing: a dependency that is not passed a capability cannot use it.

### 4.6 State passing: `&mut Storage` is provable

`&mut` parameters are already state passing in the Lean model (`f(&mut x)` is
`x := f'(x)`). For a capability, the Lean model replaces the capability type by its model
type and every extern member by the model's function of the same name. So `transfer` above
is, in the model, `transfer : MapStorage → AccountId → AccountId → BitVec 128 →
Except Trap (Clever.Result Unit Error × MapStorage)`, and laws about it are laws about the
STF. The surface name for the model instance in laws is `f` itself with model-typed
arguments: a law parameter of type `MapStorage` where `f` takes `&mut HostStorage` is
accepted (the elaborator applies the model substitution); the `transferM` spelling in the
sketch above is not needed.

Execution modes: `clever run`, `tests/run.sh` and every backend by default link the
**model** (the capability value is a model value, members call the model functions;
deterministic and differentially testable). `clever c --caps=host` and
`clever wasm --caps=host` link the externs (for deployment). The agreement of host and model
is **assumed** and listed (§4.7); `tests/caps/` tests it for the standard capabilities
against the runtime.

### 4.7 Extern contracts

- `pure extern fun f(...) models g`: in the Lean model and in `--caps=model` builds, `f` is
  `g` (no axiom). In C/wasm `--caps=host` builds it is the foreign symbol. Assumed: `f = g`.
- `pure extern fun f(...) ensures P` (v1 forbade `ensures` on externs; v3 allows it): the
  Lean model declares `opaque f` and `axiom extern.f.ensures_k : ∀ args, P` — the only
  axioms an emitted model may contain, listed as assumed in the trust report and allowed by
  name in the axiom audit.
- Capability members take their meaning from the model (§4.4); the refinement is assumed.
- `requires` on externs is checked as in v1 (§6.3 of SPEC-v1).

### 4.8 C and Rust interop

- **Clever calling C/Rust**: an `extern` (in a `cap class`, or `pure extern`) names a C
  symbol; the C ABI is v1's (scalars, `(ptr, len)` slices, records by pointer, tuples by
  `sret`) plus heap handles (§2.4). Link inputs are listed in the package manifest
  (`[link] objects`, `libs`, §8.2), never discovered.
- **C/Rust calling Clever**: `clever header F.clv -o F.h` writes the C declarations of every
  export, the record and enum layouts as C structs with `_Static_assert`s on size and
  offsets, and the heap runtime API. `clever rust F.clv -o f.rs` writes the same as Rust
  `extern "C"` declarations and `#[repr(C)]` types with layout assertions. A Rust crate
  links the C that `clever c` emits (built by its own `build.rs`, outside Clever's
  hermetic build).
- **Contracts at the boundary**: every export's host obligations (valid non-overlapping
  buffers, ownership transfer of heap values, discard after trap) are printed in the
  generated header as comments and listed in the trust report as assumed.

### 4.9 Lowering

| Stage | Lowering |
|---|---|
| Core | `Func.eff`; `Ty.cap name`; `CapDef {name, model, members}`; externs carry `pure`, `models`, `ensures` |
| Flow | a capability value is its model value in model mode, and a zero-size token (no Flow value) in host mode; extern members are `call extern`; nothing new |
| interp | model mode always; `Io` members are interpreter host functions (stdout, args, sandboxed fs, seeded oracles) |
| C | model mode by default; `--caps=host` declares and calls the externs; `runtime/clever_io.c` for `Io` |
| wasm-c | model mode by default; `--caps=host` imports the externs (module `env`) |
| wasm-direct | skip (frozen) |
| lean | capability ↦ model type; members ↦ model functions; `pure extern models g` ↦ `g`; `ensures` externs ↦ `opaque` + `axiom extern.*`; program fragment ↦ `partial def` |

### 4.10 Proven, tested, trusted

| Claim | Status |
|---|---|
| Logic never calls program; effect sets correct | tested (Elab); the rule's soundness for the logic is a Gate 0 question (DESIGN §14) |
| No ambient authority | tested (typing rules §4.5); a capability cannot be forged by typing |
| Host capability refines its model | **assumed**, listed per capability and per member |
| `pure extern` equals its model / satisfies its `ensures` | **assumed**, listed |
| `@noabort` | proven when the obligation holds (it rests on the proofs that removed each site) |
| Laws about STFs written with `&mut Storage` | proven about the model (state passing); hold for the deployed code modulo the assumed refinement |

### 4.11 Required tests

`tests/cases/eff_*.clv`: effect inference across SCCs; templates with `partial` lambdas;
`while (true)` with `break` in a `partial fun`; a law over a function taking
`&mut MapStorage`-modelled capability proven in the Lean model; a `cap class` with state
and oracle models; `main` printing through `Out` (interp and C executables, output compared
with the expect file); `--caps=host` builds of `tests/caps/storage_host.c` (a C hash-map
storage) agreeing with model mode on 1,000 random operation sequences; `pure extern`
with `models` in both modes; `clever header` and `clever rust` outputs compiled against a C
and a Rust test driver (`tests/interop/`), with layout assertions. `err_eff_*.clv`: logic
calling `partial`, constructing a capability, `Io` in a non-`main` function signature,
effectful `extern` outside a `cap class`, missing model function, model signature mismatch,
`share` of a state capability, `@noabort` with a remaining site (via `clever prove`).

### 4.12 Files and stages

Files: `Clever/Core/Elab/Effects.lean`, `Clever/Core/Effects.lean` (inference, fragment
rule), `Clever/Core/Caps.lean`, `Clever/Backend/LeanModel/Effects.lean`,
`Clever/Cli/Interop.lean` (`header`, `rust`), `lib/std/cap.clv`, `runtime/clever_io.{c,h}`,
`tests/cases/{eff,err_eff}_*`, `tests/caps/`, `tests/interop/`, `tools/expects/effects.py`.

| Stage | Content |
|---|---|
| E1 | `partial fun`, effect inference, fragment rule, `@noabort`, Lean `partial def` |
| E2 | `pure extern` with `models`/`ensures`, `main(io: Io)`, standard capabilities on interp and C |
| E3 | `cap class` with models, model/host modes, export capability parameters (needs data D2, bytes B2) |
| E4 | `clever header`, `clever rust`, `tests/interop` |

---

## 5. gpu: Metal first

Owner: `gpu`. **User decision: Metal is the first and, in v3, the only GPU target.** All
of this section is built on the kickoff stream `metal` (`par(gpu) for`, `clever metal`,
`Clever/Flow/GpuKernel.lean`, `Clever/Backend/Metal.lean`, `runtime/clever_metal.m`,
`tests/metal/run.sh`) and starts after it is on `main`. Everything is built and measured on
the macOS host (`mac sh -c ...`); the Linux VM has no Metal and runs only the
interp/C/wasm-c meaning of each construct.

### 5.1 Surface

```kotlin
kernel fun mix(i: U64, out: &mut U32, a: &Slice<U32>, k: U32) {   // profile checked here
  out = a[i] *% k ^ (i.truncU32())
}

export fun run(out: &mut Slice<U32>, a: &Slice<U32>, k: U32) {
  par(gpu) for (i, o in out.elements()) { mix(i, o, a, k) }          // & captures of slices
}

value class MaxU64(val v: U64)
impl CommMonoid for MaxU64 { ... law comm(..) proof by ...; law assoc ...; law unit ... }

fun maxOf(xs: &Slice<U64>): U64 =
  (par(gpu) reduce for (i, x in xs.elements()) { MaxU64(x) }).v
```

### 5.2 `kernel fun`

`kernel fun` is an ordinary logic function (callable from CPU code, where it means what it
says) whose body and callees must satisfy the **kernel profile** at the declaration,
not only at a launch (error `kernel fun f: <rule> at line:col`). The profile is the one
the `metal` stream checks on `par(gpu)` bodies (no `extern`, no `par`, no `Vec`, no
hardware intrinsic or primitive without a scalar expansion, no pointer stored or chosen at
run time between arrays) plus: no heap type, no capability, no recursion, no `partial`.
`par(gpu) for` bodies are checked against the same profile; a body may call `kernel fun`s
and ordinary functions that pass the profile.

### 5.3 Launches

- `par(gpu) for (i, c1 in X1.chunksExact(N1), ...)` as built by `metal`, plus
  `X.elements()` (= `chunksExact(1)` with `c : &mut T` instead of `&mut Array<T, 1>`).
- **Captures** extend the `metal` rules: besides by-value scalars, a body may read
  `&Slice<T>`, `&Array<T, N>` and `&` records from outside (as Metal `device const`
  buffers; constant tables as `constant` data). Writes stay limited to the chunks: **the
  only `&mut` a kernel sees is its own partition**, so a launch is provably the sequential
  loop (DESIGN §8), on the same argument as SPEC-v1 §10.3.
- **Meaning**: the sequential chunk loop, on every target. Only `clever metal` launches.
- **Kernels are AOT-compiled** (DESIGN §8): `clever metal` runs `xcrun metal` and
  `xcrun metallib` (present on the host: Metal toolchain 27.1) and embeds the `.metallib`
  in the launch stub; the runtime uses `newLibraryWithData`. Source compilation at first
  launch (today's `newLibraryWithSource`) stays available as `--msl-source` for machines
  without the toolchain and is reported in the trust report as `runtime MSL compilation`.

### 5.4 Reductions over proven commutative monoids

`par reduce for (i, c ...) { body }` and `par(gpu) reduce for (...) { body }` are
expressions of the body's type `M`, which must have an impl of `CommMonoid`
(`lib/std/algebra.clv`: `trait CommMonoid : Monoid { law comm(a: This, b: This):
combine(a, b) == combine(b, a) }`). Value classes make this cheap: `MaxU64(x)` is a `U64`.
Rules:

- `M`'s `assoc`, `unit` and `comm` laws must be **proven** (status `proven` in the
  manifest given with `--use-proofs`, or proven in the same build); a tested or assumed law
  is a compile error `reduce needs a proven commutative monoid: M.comm is tested`. On the
  reference path (interp, `--no-opt`) and on CPU without proofs, the construct still means
  its sequential fold, so programs run everywhere; only the parallel lowering requires the
  proof.
- `combine` must be a total `kernel fun` (no trap site after analysis), so evaluation order
  cannot change which trap fires. A checked sum is written with a wider accumulator and
  `+%`, then checked once.
- **Meaning**: `acc = empty(); for i in order: acc = combine(acc, body(i))`.
- **Order independence is a theorem**: `lib/std/algebra.clv` proves, in its Lean model,
  that any bracketing and any permutation of a fold over a proven commutative monoid gives
  the sequential result (`CommMonoid.fold_perm`, `fold_tree`). The lowering only uses
  bracketings and permutations.
- **Lowering**: CPU `par reduce`: each grain folds its range in order, the caller folds the
  grain results in grain order. Metal: per-thread values, a threadgroup tree reduction in
  threadgroup memory, one partial per threadgroup written to a buffer, partials folded by
  the host in index order. Hardware atomics are used **only** when `combine` is recognised
  as one of `+%`, `min`, `max`, `&`, `|`, `^` on `U32` (Metal `atomic_uint`), as an
  optimisation with the same meaning (the theorem covers it).

### 5.5 Lowering

| Stage | Lowering |
|---|---|
| Core | `Func.kernel : Bool`; `Stmt.parFor` with mode `gpu`; `Expr.parReduce monoid mode src body` |
| Flow | as `metal` (kernel outlining by `GpuKernel.extract`); reductions add a partials buffer and a host fold |
| interp | sequential loop / sequential fold |
| C, wasm-c | sequential loop / fold (`par reduce` on CPU through `clv_par_reduce` in `runtime/clever_rt.c`, C only) |
| metal | MSL printer + launch stub + AOT metallib; reductions as above |
| wasm-direct | skip (frozen) |
| lean | sequential `for` loop / fold (`List.foldl` over the index range); the order-independence theorem lives in the algebra prelude |

### 5.6 Proven, tested, trusted

| Claim | Status |
|---|---|
| `par(gpu) for` equals the sequential loop | tested (`tests/metal/run.sh` on the host); rests on the profile and capture rules (tested) and MSL printer, Metal compiler and driver (**trusted**) |
| Reduction equals the sequential fold | proven at the algebra level (`fold_perm`, `fold_tree`) given proven monoid laws; that the lowering is a bracketing/permutation is tested |
| Kernel profile | tested (compile-time rules) |

### 5.7 Floats

Owner `gpu` (floats matter first on GPUs). Types `F32`, `F64`; literals `1.5f32`,
`2.0f64`; `+ - * /`, `sqrt`, `fma`, comparisons, conversions `toF64`, `truncU32` (trap
`overflow` when out of range or NaN), `toBits()`/`F64.fromBits()`.

- **Excluded from consensus**: a module or package marked `@consensus` (or a build with
  `--consensus`) rejects every float type and operation (compile error naming the site).
- **Deterministic mode (default)**: IEEE 754 binary32/binary64, round to nearest even, no
  contraction (`-ffp-contract=off`, no fast math), `fma` only when written; `toBits` of a
  NaN returns the canonical quiet NaN (`0x7FC00000` / `0x7FF8000000000000`), so NaN
  payloads are never observable. On Metal, deterministic mode compiles with fast math off
  (`MTLMathModeSafe`) and allows only `+ - * fma`, comparisons and conversions in kernels
  (operations Metal specifies as correctly rounded); `/` and `sqrt` in a deterministic
  kernel are a compile error.
- **Fast mode**: `@fast` on a function permits contraction and Metal fast math; results
  may differ between targets, so `tools/difftest.py` compares `@fast` results only within
  the tolerance stated by the test (`expect` lines with `~ulp N`), and the trust report
  lists every `@fast` function.
- **Lean model**: Lean's `Float` and `Float32`; float laws are not provable in core Lean
  (its float operations are opaque), so they are tested only, and the report says so.
- Interp: Lean `Float`/`Float32` (hardware binary64/binary32 through the Lean runtime),
  with NaN canonicalised by `toBits`; listed as trusted.

### 5.8 Later targets (specified, not built in v3)

No wgpu, WGSL or CUDA code is written in this round.

- **WGSL**: `Target.wgsl` legalizes to 32-bit limbs (`bv 32` and `bv 1` only); `U64`
  becomes a `vec2<u32>` pair through the same limb rewrites as the JS target (§11.1), so
  the proofs of §6.2 cover both; `U128` four limbs. A static **uniformity** analysis
  rejects barriers and workgroup-uniform builtins under non-uniform control flow (WGSL's
  rule). Readback is asynchronous in WebGPU: a `par(gpu)` in a WGSL build is a `suspend`
  point and needs `concurrency` (§10). Run through Dawn or a browser, never a fallback.
- **CUDA**: PTX through NVRTC or `nvcc`; `mulhi` as `__umul64hi`; the same profile,
  captures and reductions (`atomicAdd` only for the recognised monoids).
- Both reuse §5.2–§5.4 unchanged; only the printer, the legalization and the runtime are
  new.

### 5.9 Required tests

On the host, through `tests/metal/run.sh` (skips without a device): `gpu_*` cases for
`elements()`, slice/array/record captures, constant tables, chunk sizes 1..64, counts that
are not multiples of the threadgroup width, traps in one thread; `reduce` with `+%`, `min`,
`max`, `^` on `U32` (atomic path) and `U64` (tree path), a user monoid on records, empty
ranges (result `empty()`), 1 and 2^24 elements; AOT and `--msl-source` builds identical;
`kernel fun` called from CPU code. `err_gpu_*`: profile violations at the declaration,
`&mut` capture from outside, `reduce` with a tested-only law, a trapping `combine`,
allocation in a kernel. Floats: `flt_*` cases against Python `struct`/`math` models
(edge values, NaN canonicalisation, signed zeros, subnormals, overflow to infinity,
`truncU32` traps), deterministic Metal kernels bit-identical to C; `err_flt_*`: floats in a
`@consensus` module, `/` in a deterministic kernel.

### 5.10 Files and stages

Files: `Clever/Core/Kernel.lean` (profile at declarations; not to be confused with §9's
`Clever/Kernel/`), `Clever/Flow/Reduce.lean`, additions to `Clever/Backend/Metal.lean`
and `runtime/clever_metal.m` (owned by `gpu` once `metal` has landed), `lib/std/algebra.clv`,
`Clever/Core/Elab/Float.lean`, `tests/cases/{gpu,err_gpu,flt,err_flt}_*`.

| Stage | Content |
|---|---|
| G1 | `kernel fun`, `elements()`, read-only captures |
| G2 | AOT metallib |
| G3 | reductions (after poly P3), CPU `par reduce` |
| G4 | floats, `@consensus`, `@fast` |

---

## 6. trust: reports, proven passes, identity, builds

Owner: `trust`.

### 6.1 Per-build trust report

`clever trust F.clv [--target c|wasm|metal|js] [--use-proofs M] [--json]` keeps SPEC-v1 §12
and adds, per build:

```
build    sha256:4c1e…  (Core hash of the program, §6.4)   compiler sha256:91aa…
target   wasm-c (consensus route, §0.4)   limits heap 64 MiB, stack 1 MiB
proven     laws 41, removed checks 212, noabort 3, mono instances 17 (rfl), derived laws 12
checked    trap sites 88 (overflow 40, bounds 31, unwrap 0, out of memory 9, stack 1, ...)
tested     laws 6 (clever test), passes: Elab, Ownership, Drops, Mono, Lower, Optimize, ...
assumed    extern contracts 4 (blake2b256 models Blake2b.hash256, ...)
           capability refinements 2 (HostStorage ⊑ MapStorage: get, set)
           host obligations per export 5, axioms extern.* 1
trusted    Lean kernel; Lean compiler (bv_decide native: 3 laws); clang 21.0.0 sha256:…;
           wasm-ld; Metal compiler 27.1 (AOT); legalization rewrites without lemma: 2
size       code 118,402 B (budget 200 KiB), per function in --json
```

Every row links to items (`--json`). The three DESIGN §13 headings map to the vocabulary:
*Proven* = proven; *Assumed* = assumed (incl. unproven laws, which are `tested` or
`assumed`); *Trusted* = the trusted base, now itemised with tool identities. The report is
deterministic (sorted, no timestamps), so `diff` between builds is meaningful, and
`clever trust --surface` prints the subset the lockfile pins (§8.4).

### 6.2 Proven legalization

Every rewrite in `Clever/Flow/Legalize.lean` gets a lemma in `Clever/Flow/LegalizeProofs.lean`
(the U128-pair rewrites are proven today). Remaining, in order: the "not proved here" gap of
that file (the emitted instruction sequence evaluates in `Interp` to the `bvOps`
computation: a symbolic-execution lemma for straight-line Flow over single-assignment
temps); narrow widths (masking of `bv 8/16` in `bv 32`); the 4-limb high product; rotates;
division; loads and stores of narrow widths; the **32-bit-limb** legalization shared by JS
and WGSL (§11.1; the pair algorithms are generalised to an arbitrary limb width `k` and
proven once). Each rewrite carries the name of its lemma; the trust report lists the
lemmas a build used and every rewrite that has none as `trusted (no lemma)`. Proofs use
`omega`/`grind`/bit extensionality where possible; a `bv_decide` proof is listed as
`proven-native`.

### 6.3 Mono validation and erasure

- **Mono**: for every instance the program uses, the Lean model emits
  `theorem <inst>.mono : <inst> = @<generic> <args> _ := rfl` (§3.8); the build fails if one
  does not check. Monomorphisation is then **proven per build** for the logic fragment.
- **Erasure**: types, laws, contracts' ghost parts, `Secret` labels and permission tokens
  (§11.4) have no Flow representation by construction (Lower has no case for them; a Core
  node of ghost type reaching Lower is an internal error). Tested.
- Neither makes Lower or the backends proven: they remain tested.

### 6.4 Content-hash identity

- The identity of a definition is `sha256` of a canonical serialization of its
  **elaborated Core** (after Elab, before Mono): constructors tagged, integers in LEB128,
  local variables as de Bruijn indices (names do not matter), source positions, comments
  and formatting excluded, references to other definitions replaced by **their** hashes
  (a Merkle DAG; a recursive SCC is hashed as one unit, members by index). Laws and
  contracts of a function are part of a separate *spec hash*, so a proof change does not
  change the code's identity, and a law change does not change the code's.
- `clever hash F.clv` prints `name sha256:… spec sha256:…` per definition. SHA-256 is
  implemented in Lean (`Clever/Hash/Sha256.lean`) and tested against Python `hashlib`.
- Invariance tests: reformatting (`clever fmt`), renaming locals, reordering declarations
  and adding comments do not change any hash; changing one literal changes exactly the
  hashes of that definition and its dependents.

### 6.5 Separate compilation

- The compilation unit is a definition hash. A cache (`$CLEVER_CACHE`, default
  `~/.cache/clever`) stores, per (definition hash, compiler hash, target, options), its
  Mono instances, Flow and generated C. The optimizer records which callees it inlined;
  their hashes are part of the key.
- A build is the link of cached units plus the units it has to build; the C backend emits
  one translation unit per SCC under `--split`, so clang work is also incremental.
- Required: a cached build is **byte-identical** to a clean build (test on every example
  and `lib/`); editing one function rebuilds only it and its dependents (test counts units).

### 6.6 Debug information and profiler attribution

- `clever c -g` / `clever wasm -g` emit `#line N "file.clv"` before every statement's C,
  so clang's DWARF maps machine code to Clever lines; wasm keeps a name section and DWARF.
- `clever profile` (SPEC-v2 §7.1) attributes samples through DWARF lines to Clever
  functions and lines (`--by line`), including inlined code (`inlinedAt` chains of trap
  sites, SPEC-v2 §8 F1).
- `clever c --check-stack` (§2.5): compiles with `-fstack-usage`, reads the `.su` files and
  checks every abstract stack chain against the real stack size; fails with the chain.

### 6.7 Code size

`@budget(code = 200 KiB)` on the program (or `[budget] code` in the manifest): after
linking, the build reports code size per function and in total and fails when the total
exceeds the budget. Measured for C objects (`size`) and wasm (code section bytes).

### 6.8 Translation validation of wasm-c (feasibility, §0.4)

Stage T6. A Lean semantics of the wasm subset clang emits for Clever code (integer ops,
locals, structured control, linear memory, calls), and a validator that, per function,
symbolically executes the wasm and the legalized Flow on the same inputs and proves the
results and memory effects equal (`bv_decide` on loop-free regions, loops matched by
structure). **Feasibility gate**: on `examples/poseidon2.clv` and three `lib/crypto`
functions, at least half of the functions validate within 60 s each. If the gate fails,
the attempt and its numbers are recorded in §15 and clang stays trusted; nothing else
changes.

### 6.9 Required tests and stages

Tests: golden trust reports (text and JSON) for `examples/goldilocks_contracts.clv`, a
data/bytes/effects program and the quantus core (§12); hash invariance (§6.4); cache
byte-identity and incrementality (§6.5); `#line` mapping (a trap's DWARF line equals the
site's line); `--check-stack` failing on a planted deep frame; the budget failing.

Files: `Clever/Trust/{Report,Json}.lean` (replacing the v1 report code, which moves),
`Clever/Hash/{Sha256,Canon}.lean`, `Clever/Build/Cache.lean`, `Clever/Cli/Trust.lean`,
`Clever/Flow/LegalizeProofs.lean` (extended), `Clever/Wasm/{Sem,Validate}.lean` (T6).

| Stage | Content |
|---|---|
| T1 | report v3 (all rows from the streams that exist; new rows appear as streams land) |
| T2 | legalization lemmas (§6.2) |
| T3 | Mono `rfl` theorems (after poly P2) |
| T4 | content hashes; `clever hash` |
| T5 | separate compilation, `-g`, profiler attribution, `--check-stack`, budget |
| T6 | wasm translation-validation feasibility |

---

## 7. script: CleverScript, comptime, tools

Owner: `script`.

### 7.1 CleverScript (`.clvs`)

- Same language; a `.clvs` file may have **top-level statements**, which form an implicit
  `main(io: Io)` with `io` in scope. Declarations may be mixed with statements.
- **Relaxed ownership**: where Clever would report "used after move" for a heap value, a
  script inserts `share()` at the move instead and continues (Perceus dup). Borrow rules
  and everything else are unchanged.
- **Literal defaults**: an unsuffixed integer literal with no expected type is `U64`
  (an error in `.clv`).
- `clever script F.clvs [args...]` runs it in the interpreter; compiled Flow is cached by
  content hash (§6.5); `--native` builds through C and caches the binary.
- **Laws run as property tests**: `clever script --test F.clvs` runs `clever test`
  (SPEC-v1 §11.1) on every law, with generators from `@derive(Arbitrary)` or the builtin
  ones for scalars, arrays, `Bytes`, `String`, `Buf`, `Map`.
- **Promotion**: `clever promote F.clvs -o F.clv` writes the typed program: inserted
  `share()`s become explicit, literals get suffixes, top-level statements become `main`.
  The result must check; promotion is script → typed → proven, one file at a time.

### 7.2 Generators for property tests

`@derive(Arbitrary)` produces a generator from field generators; enums choose variants
uniformly; collections choose sizes 0..16 with edge sizes (0, 1, 2^k) weighted up.
Shrinking: integers toward 0 and edges, collections by halving. All seeded and
reproducible (`--seed`).

### 7.3 comptime

`comptime` generalises v2's `const fun` evaluation: a `const` initializer, an array size or
a module argument may call any **logic** function whose transitive callees use no
capability (there is no way to obtain one: comptime code gets **zero capabilities**),
including heap types, loops and recursion; `comptime partial fun` may diverge and is
stopped by the budget (10^8 Flow instructions per constant, v2 §3.2). Heap results become
immortal static data. Evaluation is by the reference interpreter, so the value is by
definition the reference value. This replaces `tools/gen_poseidon2_consts.py`: the
Poseidon2 round constants are computed by a `const` initializer in `examples/poseidon2.clv`
(acceptance for this stage: the generator script is deleted and the C/wasm output is
byte-identical).

### 7.4 Macros

```kotlin
macro fun field(name: String, m: Array<U64, 4>): String = "instance $name = PastaField(...)"
generate field("Fp", FP_MODULUS)
```

- A `macro fun` is a comptime function returning `String` (Clever source). `generate
  m(args)` at top level invokes it at compile time with zero capabilities.
- The expansion is **materialised**: all expansions of `F.clv` are written, formatted by
  `clever fmt`, to `F.gen.clv`, which is checked in. A build re-expands and fails if
  `F.gen.clv` differs (`clever gen --update F.clv` rewrites it). So generated code is
  reviewed as text, diffs show in review, and the build stays hermetic.
- The expansion is parsed and elaborated like any source (the kernel and the checker see
  it); a declaration it introduces must start with a name given in the arguments (no
  hidden names). Macros may not invoke `generate` (no recursion).

### 7.5 `clever fmt`

- One canonical layout, no options: 2-space indentation, line width 100, one statement per
  line, spaces around binary operators, none inside parentheses, trailing lambdas on the
  call line, arguments broken one per line when over width, blank lines preserved (at most
  one), comments preserved and attached to the following token (the lexer keeps trivia).
- Laws: `fmt(fmt(x)) = fmt(x)`; the Core hash of `fmt(x)` equals that of `x`;
  `proof by` text is kept verbatim. `clever fmt --check` exits 1 on a difference.
- The whole repository is formatted in one commit once `fmt` lands; afterwards
  `tests/run.sh` runs `clever fmt --check` on every `.clv`.

### 7.6 `clever lsp`

Language Server Protocol over stdio, implemented with Lean's `Lean.Data.Lsp`/`Lean.Json`
(no new dependency): `initialize`; `textDocument/didOpen|didChange|didClose` →
`publishDiagnostics` (parse, Elab, Ownership, effect errors with ranges); `hover` (the
Core type of the expression at the position; for a function, its signature, contracts,
effect set and the status of each law from the last `clever prove` manifest);
`definition` (the declaration site, across files after `packages`); `documentSymbol`.
Elab records a position index (`Clever/Core/Index.lean`: ranges → type, definition) behind
a flag, at no cost when off. Tested by a scripted LSP session (`tests/lsp/`, JSON
transcripts).

### 7.7 Law-quality tools

`clever laws F.clv` (mutation testing already exists as `clever spec-mutate`):

- `--vacuity`: for a law of the form `H → C`, `!H || C`, or `A || B` where the
  disjuncts guard a precondition, searches for an input making the guard false (random,
  edge grid, and `bv_decide` for scalar-only laws); a law whose guard is never false
  (always vacuous) or never true is reported.
- `--cex`: counterexample search: SPEC-v1 `clever test`, plus `bv_decide` on scalar-only
  laws over the Lean model, printing the model's counterexample as Clever values.
- `--explain`: a deterministic plain-language rendering of each law from its AST
  ("for all a, b of type U64: if a < P and b < P, then add(a, b) as a 128-bit number equals
  (a + b) mod P"). Template-based, no language model; golden-tested.

### 7.8 Required tests and stages

Tests: scripts with top-level code, implicit shares (and their promotion), `--test` on
laws over heap types, the Poseidon2 constants by comptime (byte-identical output),
`generate` with a stale `.gen.clv` (build fails), `fmt` idempotence and hash invariance on
every file in the repository, LSP transcripts, `laws --vacuity/--cex/--explain` golden
files. Files: `Clever/Script/*.lean`, `Clever/Comptime.lean`, `Clever/Macro.lean`,
`Clever/Fmt/*.lean`, `Clever/Lsp/*.lean`, `Clever/Tools/Laws.lean`, `tests/{script,fmt,
lsp,laws}/`.

| Stage | Content |
|---|---|
| S1 | `clever fmt` (needs a trivia-keeping lexer; lands early to reduce later churn) |
| S2 | comptime, delete `gen_poseidon2_consts.py` |
| S3 | `.clvs`, relaxed ownership, `--test`, `promote` |
| S4 | macros and `.gen.clv` |
| S5 | `clever lsp` |
| S6 | law-quality tools |

---

## 8. packages

Owner: `packages`.

### 8.1 Files, packages, imports, opacity

- A **package** is a directory with `clever.toml`; each `.clv` file starts with
  `package a.b` (matching its directory). `import a.b.name`, `import a.b.{x, y}`,
  `import a.b.*` (a name visible from two wildcard imports is an error where used).
- Visibility: declarations are public by default (Kotlin); `private` restricts to the
  file, `internal` to the package.
- **Opacity** (DESIGN §10): across packages, a function's body is opaque to **proofs**:
  laws in another package see its signature, contracts and laws, not its definition, unless
  the function is declared `transparent fun`. The Lean model emits cross-package functions
  as `@[irreducible] def`. Code generation is unaffected (inlining still happens).
- `lib/std` becomes package `std`, imported implicitly (`std.prelude.*`); until this stage
  lands, wave-1 streams use the prelude concatenation (as the `@hw` prelude works today).

### 8.2 Manifest

```toml
[package]
name = "quantus.balances"
[deps]
std   = { hash = "sha256:…" }                       # the content hash pins it
codec = { path = "../codec", hash = "sha256:…" }
[link]                                               # foreign inputs, never discovered
objects = ["c/blake2b.c"]
[build]
limits = { heap = "64 MiB", stack = "1 MiB" }
budget = { code = "200 KiB" }
consensus = true
```

### 8.3 Content-addressed, per-definition dependencies

A dependency is resolved to a store entry `~/.clever/store/sha256-<hash>` (the package's
sources). What a program depends on is the set of **definition hashes** (§6.4) it uses,
transitively; `clever.lock` records them. An update of a dependency that changes none of
the used definitions' hashes (code or spec) is a no-op for the build and the review.

### 8.4 The lockfile records the trust surface

For each dependency, `clever.lock` records the hashes above and its **trust surface**:
every `extern` (symbol, signature, `models`/`ensures` text hash), every `cap class` and
its model, every `unsafe` block (§11.4, by hash), every primitive family and hardware
intrinsic used, every law with its status (proven / tested / assumed) and the axioms it
uses, the capabilities requested by its exports, use of comptime/macros, floats and
`@fast`. `clever build` computes the surface and **fails if it differs from the lock**,
printing the difference (e.g. `codec: new extern ext_foo_version_1`, `std.map: law
get_set changed from proven to tested`). `clever lock --accept` records the new surface;
it is the only command that writes the lock.

### 8.5 Hermetic builds, no install scripts

- A build reads only the package directory, the store and the toolchain; no network, no
  clock, no environment variables except `CLEVER_CC`, `CLEVER_CACHE` and `PATH`, whose
  toolchain identities (version string and binary hash) are recorded in the lock; a
  different toolchain is a lock change.
- Outputs are reproducible: two builds in different directories are byte-identical (test).
- There are no build hooks of any kind. Foreign C listed under `[link]` is compiled by the
  build with fixed flags. `comptime` and macros have zero capabilities (§7.3).
- `clever fetch` is the only networked command: it downloads by hash (path, git commit or
  tarball URL with hash) into the store and verifies the hash.

### 8.6 Semantic update review

`clever update <dep> --review` fetches the new version and prints, for every used
definition whose hash changed: the signature diff, the law and contract statement diffs
(added, removed, changed), status changes, and the trust-surface diff; it re-runs
`clever prove` on the dependency's laws (the laws are re-proven, not trusted from the
publisher) and reports the result. The lock changes only on `--accept`.

### 8.7 Namespaces and transparency log (specified; built when a registry exists)

Published package names are `<key fingerprint>/<name>`; publishing appends
`(name, version, hash, signature)` to an append-only transparency log (a Merkle log in the
style of Certificate Transparency); `clever fetch` of a published name verifies the
signature and an inclusion proof. No registry exists, so this is not built in v3 (§14).

### 8.8 Required tests and stages

`tests/packages/`: a multi-package workspace with imports of every form, visibility errors,
an opaque function a law cannot unfold and a `transparent` one it can; the lock blocking a
build on each kind of surface change (one fixture per kind) and `--accept`; hermeticity
(network disabled, different directory, byte-identical outputs); update review golden
output. Files: `Clever/Pkg/*.lean`, `Clever/Cli/Pkg.lean`.

| Stage | Content |
|---|---|
| PK1 | packages, imports, visibility (replaces the prelude concatenation) |
| PK2 | opacity in the Lean model |
| PK3 | store, `fetch`, lockfile with hashes (needs trust T4) |
| PK4 | trust surface in the lock; build blocking; `--accept` |
| PK5 | hermetic build checks; update review |

---

## 9. kernel: Gate 1

Owner: `kernel`. This section fixes the **interface and the staging** only. The calculus
(the terms, typing rules and their metatheory) is decided by the Gate 0 stream, running in
parallel, in `docs/GATE0.md`; wherever Gate 0 decides, this section is parametric and says
so. Lean stays the metatheory root permanently (DESIGN §2.2): the consistency of the
calculus and the soundness of the kernel's checking function are Lean theorems.

### 9.1 Goal

Laws are proven **in Clever** (`proof by` in a Clever proof language) and checked by
Clever's own small kernel, rechecking the output of a fast checker, instead of being
exported to Lean as today. The definitions checked are the elaborated Core of the code
that ships (§6.4 hashes identify them), not a copy.

### 9.2 Interface (parametric in Gate 0)

```lean
-- Clever/Kernel/Calculus.lean
class Calculus where
  Term   : Type
  Ctx    : Type
  Typing : Ctx → Term → Term → Prop                 -- the declarative rules (Gate 0)
  infer  : Ctx → Term → Except KErr Term            -- the kernel (executable)
  defEq  : Ctx → Term → Term → Bool
  sound  : infer Γ t = .ok T → Typing Γ t T          -- proven in Lean
  consistent : ¬ ∃ t, Typing [] t falseTy           -- proven in Lean (Gate 0)

-- Clever/Kernel/FromCore.lean
def fromCore [Calculus] : Core.Program → Except String (List (Name × Term × Term))
```

Gate 0 decides, and this section takes as parameters: the universe structure (DESIGN §1.1:
`Type : Type` guarded by a live/dead wall, or a hierarchy); whether the logic is affine;
the recursion principle (eliminators, structural recursion with a guard checker, or
well-founded recursion) that `fromCore` targets for §3.7; the equality and its
definitional rules; the fragment-boundary and state-passing rules (§4.2, §4.6); and
whether acceleration agreement (§9.5) is stated per type or per operation (DESIGN §14).

### 9.3 Staging

| Stage | Content | Depends on |
|---|---|---|
| K0 | `Calculus` interface; an instance that *is* today's route (Lean export: `infer` calls Lean's kernel on the emitted model), so `clever prove` goes through the interface with no behaviour change | — (wave 2) |
| K1 | `fromCore` for the logic fragment of v0–v3 Core to Gate 0's terms; the kernel type-checks every definition of `lib/` and `examples/` | GATE0.md |
| K2 | Clever proof terms and a small tactic layer producing them (`intro`, `exact`, `cases`, `induction`, `rewrite`, `simp` with a fixed lemma set, `decide`, `bv` = certificate-checked bit-blasting where feasible); `proof by` text is Clever unless it starts with `lean:`, which keeps the export route | K1 |
| K3 | fast checker (optimised, not proven, in Lean) whose results the small kernel rechecks; **Gate 1 measurement**: within ~3x of Bend's checker on comparable input (the corpus is `lib/`, `examples/` and the quantus port, ≥ 10,000 definitions; Bend's 12,800-definition figure is the reference point, re-measured on the host in the same session where Bend is available) | K2 |
| K4 | `clever prove` defaults to the Clever kernel; Lean export kept as a cross-check (`--via lean`) | K3 |

Gate 1's kill criterion (ROADMAP) applies to K3: not within ~10x means stop and
investigate before more surface language.

### 9.4 Axioms and algebra

Allowed axioms: Gate 0's choice, plus function extensionality (DESIGN §10) where the
calculus does not derive it. Canonical structures for algebra are provided by `poly`
traits: a trait with laws (`Monoid`, `CommMonoid`, `Field`) and its unique impl per type
(coherence, §3.4) is the canonical structure; the kernel sees it as a record of operations
and proofs.

### 9.5 Define, accelerate, represent

The kernel evaluator accelerates binary `Nat`, the machine-integer bitvectors and `Bytes`
(`List U8` as an array) with an **agreement proof in Lean** per accelerated operation
(or per type, as Gate 0 decides): `evalAccel t = evalRef t`. The consistency proof is
unchanged because the logic is unchanged (DESIGN §3). This is what makes curve-modulus
facts and `2^64` arithmetic checkable by evaluation.

### 9.6 Status and tests

New status word `proven (clever kernel)`, with the trusted base: Lean's kernel (for the
metatheory), the Clever kernel implementation (tested until `sound` is proven, then
proven), the accelerators' agreement proofs. Tests: every `lib/` law proven both ways
during K3–K4 (results must agree); planted false lemmas rejected; the Gate 1 benchmark
script `tools/bench_checker.py` with the same-session rule. Files: `Clever/Kernel/*.lean`,
`Clever/Proof/Tactic/*.lean`, `tests/kernel/`.

---

## 10. concurrency

Owner: `concurrency`.

### 10.1 Surface

```kotlin
suspend fun fetchBoth(net: &Net, a: Url, b: Url): (Bytes, Bytes) = scope {
  val x = spawn { net.get(a) }                  // Task<Bytes>
  val y = spawn { net.get(b) }
  (x.await(), y.await())
}

actor class Counter(var n: U64) {
  fun inc(by: U64) { n = n + by }
  fun get(): U64 = n
}

suspend fun use(): U64 {
  val c = Counter(0u64).start()                 // ActorRef<Counter>
  c.inc(1u64)                                   // a message; suspends until processed
  c.get()
}

fun hashBoth(a: &Bytes, b: &Bytes): (Array<U8, 32>, Array<U8, 32>) =
  par(sha256(a), sha256(b))                     // parallel let: fork-join, no suspend
```

### 10.2 Rules

- `suspend fun` (§4.2) may call `await`, `scope`, actor messages and other `suspend`
  functions; logic and `partial` code may not.
- **Structured concurrency**: `spawn` is only legal directly inside a `scope { }`; a scope
  returns only after every task spawned in it has finished; a task's lambda captures like a
  template lambda (§3.5) with the scope as its extent: `&` captures may be shared between
  tasks, a `&mut` capture belongs to one task, owned values are moved in (`once`). So tasks
  of one scope never share mutable state, and a scope's result does not depend on the
  schedule.
- **Actors**: `actor class` state is owned by the actor; `start()` returns an
  `ActorRef<A>` (shareable, RC); calling a member through the ref sends a message and is a
  `suspend` call; members run one at a time in mailbox (FIFO per sender) order; arguments
  and results are moved (no borrows across actors). Actors are where nondeterminism lives:
  messages from different senders interleave.
- **Channels**: `Channel<T>(capacity)` with `send`/`receive` (`suspend`), bounded.
- **Heap and limits**: every task and actor has its own heap budget (`spawn(heap = 1 MiB)`,
  default: the remaining parent budget split evenly at spawn) and its own abstract stack,
  so `out of memory` is per task and deterministic given the schedule.

### 10.3 Semantics

The reference is the interpreter with a **deterministic scheduler**: runnable tasks in a
queue, the next one chosen by `splitmix64` from a seed (`clever run --seed S`, default 0);
time and network come from the `Clock`/`Net` oracle models (§4.4). A run is determined by
(program, inputs, seed, oracles). Claims: for programs without actors and channels, the
result is the same for every seed (structured concurrency, no shared mutation); a real
runtime execution of any program corresponds to *some* schedule.

### 10.4 Parallel `let` and `par` blocks (CPU)

`par(e1, ..., en)` evaluates to the tuple `(e1, ..., en)`; its meaning is left-to-right
sequential evaluation. Each `ei` may read captured places through `&` and may not assign
outer places, allocate on the heap, or call `extern`s (the rules of SPEC-v1 §10.2 and
§2.3). The C runtime runs the components on the `par for` pool; other targets run them in
order. Trap: the first trap in sequential order is the meaning; in a parallel run any trap
aborts (unobservable, as SPEC-v1 §10.3).

### 10.5 Lowering

| Stage | Lowering |
|---|---|
| Core | `Coro.lean` (Core → Core, after Mono): every `suspend fun` becomes a frame type (a heap record of its live locals and a state number) and a `step(frame): Poll<T>` function, a state machine over its suspension points; `scope`/`spawn`/`await`/actors/channels become calls of `lib/std/task.clv` over frames |
| Flow | ordinary functions, heap, a `Task` enum; no new instruction (no indirect calls: the scheduler dispatches on a defunctionalised task enum, §3.5 P6) |
| interp | the seeded scheduler (written in Clever, `lib/std/sched.clv`, run by the interpreter) |
| C | `runtime/clever_sched.c`: a work-stealing executor on the `par for` pool; `-DCLEVER_SIM` uses the seeded scheduler instead |
| wasm-c | the seeded scheduler on one thread (wasm has no threads in v3) |
| wasm-direct | skip (frozen) |
| lean | program fragment: `partial def` for `step` functions; `suspend` entry points are `skip: program fragment`; the logic they call is modelled as usual |

### 10.6 Deterministic simulation testing

`clever sim F.clv --entry f --seeds 1000 [--faults net,clock]`: runs `f` under the seeded
scheduler for each seed (and with fault-injecting oracle models: dropped/reordered/delayed
messages, clock jumps), evaluates every law and `assert` of the program on each run, and
prints the first failing seed with a replayable command. A C build with `-DCLEVER_SIM`
gives the same results for the same seed (tested), so long simulations run natively.

### 10.7 Proven, tested; tests; stages

Status: schedule-independence of structured code rests on the capture rules (tested);
the coroutine transformation is tested (differential: a `suspend` program with one task
equals its synchronous version); the C executor is trusted and tested under TSan.
Tests `tests/cases/conc_*`, `tests/sim/` (a bank-transfer actor system with a planted
interleaving bug that `clever sim` must find within 1,000 seeds), `err_conc_*` (spawn
outside scope, `&mut` captured by two tasks, borrow sent to an actor, suspend call from
logic). Files: `Clever/Core/Coro.lean`, `lib/std/{task,sched,actor,channel}.clv`,
`runtime/clever_sched.c`, `Clever/Cli/Sim.lean`.

| Stage | Content |
|---|---|
| C1 | parallel `let` (needs only v1 runtime) |
| C2 | `suspend fun`, coroutine transformation, `scope`/`spawn`/`await`, seeded scheduler |
| C3 | actors, channels, per-task budgets |
| C4 | `clever sim`, fault models, `-DCLEVER_SIM` |
| C5 | C work-stealing executor |

---

## 11. js: JS target, unsafe code, assembly validation

Owner: `js`.

### 11.1 The 32-bit limb legalization

New `Target.w32` (shared with WGSL later, §5.8): only `bv 32`, `bv 1` (conditions) and
`ptr` (32-bit); `bv 8/16` widened with masking as for wasm; `bv 64` as `(lo, hi)` and
`bv 128` as four 32-bit limbs; `mulhiU 32` expanded through 16-bit halves; division and
shifts on limbs. The rewrites are the width-generic pair algorithms of §6.2 instantiated at
32, so their proofs are shared.

### 11.2 The JS printer

`clever js F.clv -o f.mjs` prints the `w32`-legalized Flow as an ES module: locals as
`let` numbers kept in `uint32` range (`>>> 0`), `Math.imul` for the low product, memory as
one growable `ArrayBuffer` with a `DataView` (little-endian), structured control as
labelled blocks/loops, traps as `throw new CleverTrap(reason)`, the heap runtime (§2.4)
as the same Lower-generated helpers plus a JS free-list allocator, `par for` sequential.
Exports take and return `number` for widths ≤ 32, `bigint` for `U64`/`U128` (split into
limbs at the boundary), `Uint8Array` for `&Bytes`/`Bytes` (copied in and out). The JS
target is a portability target: its speed is measured against wasm-c and reported, never
tuned at the expense of clarity.

| Backend row | |
|---|---|
| interp | runs the `w32`-legalized module too (as it runs wasm-legalized Flow), so legalization is differentially tested in the reference |
| C, wasm-c, lean | unchanged |
| js | `tools/difftest.py` target `js` (node), every program |

### 11.3 Required tests

Every `tests/cases`, `examples` and `lib/crypto` program on the `js` target, bit-identical
(traps included); exports with `bigint` and `Uint8Array`; `w32` legalization lemmas in
`LegalizeProofs.lean`.

### 11.4 Unsafe code: permission tokens, fractional permissions, refinement

```kotlin
unsafe fun bufPush(p: RawPtr, perm: Perm, v: U8): Perm      // perm: the right to touch [p, p+n)
```

- `unsafe fun` and `unsafe { }` blocks may use `RawPtr` and its operations
  (`load<T>(off)`, `store<T>(off, v)`, `alloc(n)`, `free`), which no safe code can.
- **Permission tokens**: `Perm<p, n>` (and its fractional form `Perm<p, n, q>`, `q` a
  positive rational ≤ 1) is an **erased affine ghost value**: every `load`/`store` needs
  a token covering the bytes (full for `store`, any fraction for `load`); `alloc` returns
  `Perm<p, n, 1>`, `free` consumes it; tokens split and join (`perm.split(at)`,
  `join(a, b)`, `frac(q)`). Affinity (the existing ownership checker) makes this separation
  logic: holding a full token is exclusive access. Tokens erase at Mono (§6.3).
- **Fractional permissions model RC**: a heap block with `rc = k` has its permission split
  in `k` fractions; `rc == 1` implies the holder has the full permission, so the in-place
  update of COW (§2.4) is sound.
- **Refinement proofs**: an unsafe implementation is proven to refine a safe model:
  `law refines_push(m: Array<U8>, ...): abs(bufPush(...)) == m.push(v)` with an abstraction
  function from (memory, token) to the model. The Lean model of unsafe code runs over an
  explicit memory `Mem := Nat → UInt8` with tokens as predicates over it.
- **Target**: rewrite the heap runtime's `Buf<U8>` helpers (§2.4, today Flow generated by
  Lower) as an unsafe Clever module `lib/std/unsafe/buf.clv`, prove push/get/len/drop refine
  `Array UInt8`, and have Lower call it; then the trust report's `heap runtime refines
  model` becomes proven for those operations.
- Stages: U1 syntax, typing and erasure of `unsafe`/tokens; U2 the Lean memory model and
  token predicates; U3 the `Buf<U8>` refinement. The lockfile records every `unsafe` block
  (§8.4).

### 11.5 Assembly translation validation (feasibility)

Target: the `@hw` intrinsic functions (SPEC-v1 §8) and small straight-line hot loops on
AArch64. Use a Lean AArch64 semantics (LNSym, Apache-2.0, covers the SHA/AES instruction
classes; else a minimal subset written for this), symbolically execute the `clever asm`
output of one function and the Flow, and prove equality with `bv_decide` per basic block.
**Feasibility gate**: the SHA-256 compression function with SHA2 instructions validates
within 10 minutes. If it fails, record the result in §15 and stop; assembly stays trusted
(through clang) as today.

### 11.6 Files and stages

Files: `Clever/Flow/LegalizeW32.lean`, `Clever/Backend/Js.lean`, `runtime/clever_rt.mjs`,
`Clever/Core/Unsafe.lean`, `Clever/Backend/LeanModel/Mem.lean`, `lib/std/unsafe/`,
`Clever/Asm/*.lean`, `tests/{js,unsafe,asm-tv}/`.

| Stage | Content |
|---|---|
| J1 | `w32` legalization with lemmas, interp on it |
| J2 | JS printer, difftest target |
| J3 | unsafe U1–U3 (U1 after poly P2) |
| J4 | assembly validation feasibility |

---

## 12. quantus: acceptance stream

Owner: `quantus`. Repository `/Users/betterclever/projects/quantus` (read only for other
streams). The acceptance test for v3 is ROADMAP weeks 2–3: **port the quantus transfer
core to Clever, reach parity on the existing harnesses, prove the transfer laws, remove
the checks they cover, and run a 50-transfer block faster than the Rust runtime.**

### 12.1 What is ported

The signed-extrinsic transfer path of `quantus/stf/tx/tx.bend` (see its README, "Pipeline
as implemented"): decode of the signed extrinsic (SCALE: signer, era, compact nonce,
compact tip, mode, call `Balances.transfer_keep_alive`/`transfer_allow_death` with
`MultiAddress::Id` and `Compact<u128>` amount); `CheckNonce`; `ChargeTransactionPayment`
withdraw; the transfer with existential deposit, reaping and new-account creation; events;
declared and actual weights, fee computation and refund, `TotalIssuance` and
`MiningRewards` updates; `BlockWeight`/`AllExtrinsicsLen` bookkeeping; the
`ApplyExtrinsicResult` output. Not ported in v3 (stays in Bend and is called): ML-DSA-87
signature verification and the Poseidon2 account-id hash (the Clever path receives the
verdict), wormhole proof verification, governance, multisig, reversible transfers,
scheduler.

### 12.2 How it links

ROADMAP week 2: "link it into the Bend runtime". The Bend runtime is compiled to C and
linked by clang for wasm32 (`quantus/stf/build.sh`, `wasm/subrt.c`); the Clever core is
compiled by `clever wasm-c` (with `--caps=host --heap=host`) and linked into the same
blob. The Bend side calls the Clever entry points as host effects (the pattern of
`stf/host/eff_*.c`); the Clever side reaches storage through `cap class HostStorage`
whose externs are Substrate's `ext_storage_*` imports (and the `ext_storage_start/commit/
rollback_transaction` layers), and allocates through `ext_allocator_*`.

### 12.3 Acceptance criteria

1. **Parity**: every harness of `quantus/stf/README.md` "Status pass 4", at the quantus
   commit recorded when the port starts, is identical with the Clever core linked in:
   `wasm/diffexec` (18/18), `diffrun` (20 blocks), `wasm/diffexec2` (465/465, validate
   89/89, 22 real-built blocks executed), `diffexec_canon` (14/14), `diffexec_rt`
   (543/543), `diffexec_ms` (339/339), `diffexec_gov` (705/705), `diffexec_misc` (320/320,
   4/4), `diffexec_wh` (240 steps). (ROADMAP's 598/543/355/755 are the earlier counts; the
   current README's are the gate.) Non-canonical inputs trap exactly where the real blob
   traps (consensus parity overrides §1.2's "reject, do not trap" for those entry points:
   the trap is the specified behaviour there, written as an explicit `trap` with a
   comment citing the real runtime).
2. **Proofs** (ROADMAP week 3), about the model (§4.6): conservation (total issuance plus
   burned fees is unchanged by a transfer), fee split, no overflow on the transfer path
   (`@noabort` on the arithmetic helpers), bounds of every storage-derived index; the
   corresponding checks removed by `--use-proofs`, each removal in the trust report.
3. **Speed**: `Core_execute_block` of the 50-transfer block (`diffexec2` case c22) with
   the Clever core is faster than the real Rust blob **in the same session on the host**,
   alternating, load recorded, with the same harness. ROADMAP's 27.0 ms (Rust, 50
   transfers) and `stf/README.md`'s 58.8 ms (real blob, c22, `diffexec2`) come from
   different harnesses; neither is compared with a new number from another harness. Both
   blobs are re-measured together, and the ratio is reported with the thread count (1).
   ML-DSA verification dominates the Bend blob's time (README: about 5 ms per transfer),
   so the result is also reported for the Clever core alone (transfer path, signature
   verdict precomputed) against the same path in the real runtime where it can be
   isolated; a loss is reported as plainly as a win.

### 12.4 What the port needs from each stream

| Stream | Needs | Stage needed |
|---|---|---|
| data | enums for `Call`, `DispatchError`, `TransactionValidityError`, `Event`; `Result` + `?`; `T?`; exhaustive `when`; value classes `AccountId`, `Balance`, `Nonce`; named/default arguments for event records | D1–D3 |
| bytes | `Bytes`, `Buf<U8>` output buffers, `Map` for the overlay and event lists, `--heap=host`, `@limits` (consensus) | B1–B3 |
| poly | `Codec<Scale>` derive with `roundtrip`/`canonical` laws, `Compact<T>`, `Ord` for keys, templates for iteration | P1–P5 |
| effects | `cap class HostStorage models MapStorage` with transaction layers; `pure extern` hashes (`blake2_128/256`, `twox_64/128`) with Clever models; export capability parameters; `@noabort` | E1–E3 |
| trust | trust report of the blob; consensus route (§0.4) | T1, T4 |
| script | fixture and vector generation as scripts (replacing Python generators where Clever can do it) | S3 |
| crypto (in `lib/`, by `quantus`) | Blake2b-256/128 and xxHash64 (twox) in Clever, bit-exact against `quantus/chain` and `quantus/storage` vectors; Poseidon2 exists | Q1 |
| packages, gpu, kernel, concurrency, js | nothing for acceptance | — |

### 12.5 Stages

| Stage | Content | Can start |
|---|---|---|
| Q0 | inventory of the Bend transfer path; a harness adapter that runs any blob through the harnesses and prints the counts; Python models of fee/weight arithmetic from the README's constants table | wave 1, now |
| Q1 | `lib/crypto/{blake2b,xxhash}.clv`; SCALE codecs for the transfer types (hand-written first, derive when P5 lands) against the quantus `scale/` oracle vectors | wave 1 |
| Q2 | the transfer core over `MapStorage` (model mode), differential against recorded real traces (storage key/value diffs per extrinsic) | after data D2, bytes B2, poly P3, effects E3 |
| Q3 | host mode, linked into `runtime_tx.wasm`; full harness parity (§12.3.1) | after Q2 |
| Q4 | proofs and check removal (§12.3.2) | after Q3 |
| Q5 | measurement (§12.3.3) | after Q4 |

Files: `ports/quantus/` in the Clever repository (the Clever sources, harness adapter
scripts), `lib/crypto/{blake2b,xxhash}.clv`; nothing is committed to the quantus
repository by this stream except, if needed, a build option there to link the Clever
object (recorded in its README).

---

## 13. Acceptance and order of work

A stage is done when its required tests pass on every backend it names, `tests/run.sh`
and `tests/run.sh --no-opt` pass, and, for features motivated by existing code, the rewrite
of that code is merged and is plainer (SPEC-v2 §0.3 rule 4). Readability rewrites:

| Stream | Rewrite that must get plainer |
|---|---|
| data | trap-on-malformed helpers in `lib/crypto` decoders (Ed25519 point/scalar decoding) return `Result` |
| bytes | the quantus core's byte-list handling (the Bend `T.len`/take/drop pattern) as `Bytes` |
| poly | `lib/crypto/pasta.clv` field ops through `operator fun` and a `Field` trait; v2 `module` stays for constants |
| effects | `clever run` drivers that fake I/O through exports become `main(io)` programs |
| script | `tools/gen_poseidon2_consts.py` deleted (comptime) |
| gpu | `examples/par_hash.clv` GPU form uses `elements()` and captures instead of copying tables into chunks |

Order (columns run in parallel; a row is roughly a week of one stream, an estimate):

| Step | data | bytes | poly | effects | quantus | wave 2 / 3 |
|---|---|---|---|---|---|---|
| 0 | foundation F1–F7 | models, interp heap | models, SCALE vectors | models | Q0 | `metal` kickoff lands; trust T1, script S1 |
| 1 | D1 enums, `when` | B1 `Buf`, `Bytes` | P1 generic funs | E1 fragments | Q1 | trust T2, kernel K0 |
| 2 | D2 `T?`, `Result` | B2 limits, arenas | P2 generic data | E2 externs, `main` | Q1 | gpu G1–G2, trust T3–T4 |
| 3 | D3 ergonomics | B3 `Map`, strings | P3 traits | E3 `cap class` | Q2 | packages PK1–PK3, script S2–S3, js J1–J2 |
| 4 | D4 recursive enums | B4 accessors | P4 templates, P5 derive | E4 interop | Q2–Q3 | gpu G3–G4, concurrency C1–C2, kernel K1 (after GATE0.md) |
| 5 | | | P6 closures | | Q3–Q5 | packages PK4–PK5, concurrency C3–C5, trust T5–T6, script S4–S6, js J3–J4, kernel K2–K4 |

---

## 14. Not in v3

Stated so that nobody builds them by accident and reports can say "refused" or "deferred"
rather than "missing":

- **Proving the direct wasm emitter** (withdrawn, §0.4); new features in it (frozen).
- **wgpu, WGSL, CUDA code** (specified in §5.8, not built: user decision Metal first);
  threadgroup memory and barriers in user kernels (race freedom across barrier phases is
  not designed yet); GPU atomics beyond the recognised `U32` monoids.
- **Hash maps** and any collection with unspecified iteration order.
- **Trait objects, associated types, higher-kinded types, specialisation, blanket impls,
  implicit conversions, subtyping, inheritance, exceptions, reflection** (THESIS refusals
  and DESIGN §9.1 "deliberately not taken").
- **Stored references and lifetimes**; borrows inside data; returning borrows.
- **Non-local exits from lambdas**; closures stored outside P6's defunctionalised form.
- **Self-hosting compiler passes in Clever** (DESIGN §2.2 "may later"): no stream owns it.
- **Package registry, key-based namespaces and the transparency log** (specified §8.7;
  needs a registry).
- **Floats in consensus code** (DESIGN §10).
- **Threads in wasm**; heap allocation inside parallel regions (§2.3, §10.4).
- **Bounded/refinement types in the surface** (SPEC-v2 §0.2 reasoning unchanged).
- **Run-time CPU feature dispatch** (unchanged from v1).
- **Language-model-based tooling** in the compiler (law explanations are templates, §7.7).

---

## 15. Amendments

A change to this contract is a commit `spec: <what changed>` that edits the section and
adds a dated line here, as in SPEC-v1 §17 and SPEC-v2 §11. The owner of a section amends
it; §0 is amended by whoever needs a cross-stream change, with every affected owner named
in the commit.

- 2026-11-10: first version (stream `spec3`). DESIGN.md §0, §2.3, §5, §8, §14 and ROADMAP.md
  (Gate 3, risks) updated for §0.4 and the Metal-first decision.

---

## Appendix A. Decisions

Choices this specification makes that the design documents left open, with the reason.

| # | Decision | Why |
|---|---|---|
| A1 | Consensus builds use wasm-c; LLVM trusted until translation validation; direct emitter frozen as an oracle, its proof withdrawn (§0.4) | resolves DESIGN §5 vs the user's freeze; keeps one tuned wasm route |
| A2 | `&Bytes`/`&mut Bytes` keep the v1 slice meaning; owned `Bytes` is `Buf<U8>`; growth through a borrow is `&mut Buf<U8>` (§2.2) | 182 existing uses keep meaning and ABI (SPEC-v1 §1.2 rule 7); mirrors Rust's `&mut [u8]` vs `&mut Vec<u8>` |
| A3 | Heap values are affine with explicit `share()`; drops implicit and exact; script mode inserts shares (§2.3, §7.1) | DESIGN §6 "one owner unless explicitly shared", and "RC only for shared values" falls out |
| A4 | RC, COW and growth are Lower-generated Flow; backends add only `halloc`/`hfree`/arena/stack instructions (§2.4) | every backend agrees by construction; the refinement target of §11.4 is Clever code |
| A5 | Resource limits are abstract quantities with specified costs and check points (§2.5) | the only way "every node fails the same way" survives different allocators, stacks and optimisation |
| A6 | No heap allocation in parallel regions (§2.3, §10.4) | allocation order would make the `out of memory` point schedule-dependent |
| A7 | Enum layout fixed, no niche optimisation (§1.3) | layout computable locally and identical on every target and ABI |
| A8 | Smart casts only on immutable names, syntactic scopes (§1.2) | no flow analysis, DESIGN §9.2 |
| A9 | Generic bodies checked once against bounds; first-order local inference; coherence by head-keyed table with orphan rule (§3.2–§3.4) | no search, errors at definitions, deterministic resolution |
| A10 | Lambdas are second-class templates; stored closures defunctionalised (§3.5) | no closure objects or indirect calls; Flow stays first-order |
| A11 | Lean model keeps generics as classes, with per-instance `rfl` theorems linking Mono (§3.8, §6.3) | laws can be generic, and Mono is validated per build for free |
| A12 | Capabilities usable in the logic fragment via state/oracle models; only divergence and suspension are program-fragment (§4.2, §4.4) | makes STFs and I/O code provable; DESIGN §4's state-passing promise generalised |
| A13 | Effectful externs only as capability members; others `pure extern` with a model or `ensures` axioms (§4.5, §4.7) | no ambient authority by typing; the only axioms in models are named and listed |
| A14 | `abort` inferred, `@noabort` as a prove-time obligation (§4.3) | almost every function can trap (checked arithmetic); writing `abort` everywhere would be noise |
| A15 | Metal AOT through `xcrun metal`/`metallib`; runtime source compile as an option (§5.3) | DESIGN §8 "no runtime JIT"; the toolchain exists on the host |
| A16 | Reductions only over `CommMonoid` impls with **proven** laws and total `combine` (§5.4) | order independence is then a theorem, and traps cannot depend on order |
| A17 | Floats owned by `gpu`; NaN canonicalised at `toBits`; deterministic Metal kernels restricted to correctly rounded ops (§5.7) | determinism across C, wasm, Metal without slowing every op |
| A18 | Definition identity hashes code and spec separately, locals de Bruijn (§6.4) | proof and law edits do not invalidate code caches and vice versa; formatting is identity-neutral |
| A19 | Macros return source text, materialised in checked-in `.gen.clv` files (§7.4) | generated code is reviewed as text; builds stay hermetic; no AST API to stabilise |
| A20 | Maps are sorted arrays in v3.0 behind a stable API and model (§2.9) | simplest correct implementation in Clever; replaceable without changing semantics |
| A21 | Cross-package bodies opaque to proofs, `transparent fun` to unfold (§8.1) | DESIGN §10 modules opaque by default |
| A22 | Kernel interface parametric (`Calculus` class) with a K0 instance that is today's Lean route (§9.2) | lets Gate 1 work start before Gate 0 lands without guessing the calculus |
| A23 | JS via a shared 32-bit-limb legalization (§11.1) | one set of proofs for JS and the later WGSL |
| A24 | `quantus` parity gate uses the current harness counts; speed is re-measured for both blobs in one session (§12.3) | ROADMAP's numbers come from different harnesses |

## Appendix B. Open risks

| Risk | Why it matters | Mitigation |
|---|---|---|
| Wave-1 merge pressure on `Elab.lean`, `Parser.lean`, `Lower.lean` | four streams edit the same files | foundation lands the whole grammar and the hook records first (§0.8 F1, F3); owner files per stream (§0.9) |
| Heap correctness (RC, drop flags, COW) is tested, not proven | a use-after-free in generated code would be a memory-safety bug | interp checks every free, escape and leak on every test; sanitizer builds of C heap tests; refinement proofs (§11.4) |
| Abstract stack bound vs real stack | clang frames can exceed the abstract cost | real stack sized at 8x plus `--check-stack` per build (§2.5, §6.6) |
| Lean model gaps: resource traps, program fragment, floats | proofs say nothing about those runs | stated per law in the trust report; lean target reports `skip` with the reason, never pass |
| Gate 0 may change the fragment or state-passing rules | §4.2/§4.6 assume they are sound | kernel stays parametric; if Gate 0 rejects a rule, §4 is amended before E3 lands |
| SCALE parity requires traps where DESIGN prefers `Err` | consensus parity wins over style | explicit, commented traps at the cited entry points (§12.3) |
| quantus speed gate may not be reachable while ML-DSA stays in Bend | ML-DSA dominates block time | report the transfer path alone too; porting ML-DSA (a `mlkem`-style stream) is the follow-up |
| Metal deterministic math restrictions may block useful kernels | `/` and `sqrt` refused in deterministic kernels | `@fast` with tolerance tests; integer kernels unaffected |
| Translation validation of LLVM output may be infeasible | clang stays in the consensus TCB | feasibility gate with a recorded outcome (§6.8); the decision of §0.4 does not depend on it |
| Template specialisation can blow up code size | one copy per call site | code-size budget (§6.7); Mono instance limit |
| Mono `rfl` theorems may be slow for large programs | build time | they are checked with the Lean model, per instance, cached by hash (§6.5) |
