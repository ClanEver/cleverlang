# Clever Zero — build brief (the contract every component follows)

Clever is a verified systems language: Kotlin-like surface, Rust-like ownership (no lifetimes,
second-class borrows), Bend-like laws next to code, compiler written in Lean 4, many targets.
This repo is **Clever Zero**: the first working slice. Pitch: *AI rewrites critical software fast,
identical to the original, proven where it matters, and faster.*

Toolchain: Lean 4.34.0 via `~/.elan/bin` (`export PATH=$HOME/.elan/bin:$PATH`), Lake. **No Mathlib**
(core Lean only: `omega`, `bv_decide`, `simp`, `decide`, `grind`). Node 24 runs wasm for tests.
clang (Apple or Homebrew `/opt/homebrew/opt/llvm/bin/clang`) builds emitted C.

## v0 language (`.clv`)

Top level:
```
const NAME: T = expr                       // compile-time constant (scalars and arrays)
data Name(val f1: T1, val f2: T2)          // record (value type, copied by value)
fun name(p: T, q: &Array<U64, 12>, r: &mut Array<U64, 12>): T { ... }   // total function
fun name(p: T): T = expr                   // expression body
export fun name(...)                       // exported (C symbol / wasm export)
extern fun name(...): T                    // imported (C extern / wasm import "env")
law name(x: U64, y: U64): <bool expr>      // a claim; emitted to the Lean model as a theorem
  proof by <lean tactic text until end of line or indented block>
import "dir/file.clv"                      // on a line of its own: include another source file
```
`import` is textual and resolved before parsing (`Driver.loadSource`): the path is relative
to the importing file, every file is included once, and everything it declares (exports and
laws too) becomes part of the program. `clever expand F` prints the combined source.
Types: `Bool`, `U8`, `U16`, `U32`, `U64`, `U128`, `Unit`, `Array<T, N>` (fixed size N, value
type), records from `data`. (Bytes, enums, Option come in week 2.)

Statements / expressions (strict, left-to-right evaluation):
- `val x = e`, `val x: T = e`, `var x = e`, `x = e`, `a[i] = e` (on `var` or `&mut` arrays),
  `r.f` field read, `R(f1 = a, f2 = b)` construction (named or positional), `r.copy(f2 = b)`.
- `if (c) { ... } else { ... }` and as expression; `when { c1 -> e1  c2 -> e2  else -> e3 }`.
- `for (i in a until b) { ... }` (bounded loop, i: U32 or U64), `return e`.
- Literals: decimal / hex / `_` separators, optional suffix `u8 u16 u32 u64 u128`; otherwise
  typed from context (error if ambiguous).
- Arithmetic: `+ - *` are **checked** (trap on overflow); `+% -% *%` wrap; `/ %` trap on zero;
  `& | ^ ~ << >>` (shift amount must be < width, else trap); comparisons; `&& || !` (short-circuit).
- Casts: `x.toU8()` ... `x.toU128()` (narrowing truncates explicitly: `x.truncU32()`), `b.toU64()`
  for Bool. Intrinsics: `mulHi(a: U64, b: U64): U64` (high 64 bits of the 128-bit product),
  `mulWide(a, b): U128`, `rotl(x, k)`, `rotr(x, k)`.
- Traps: overflow, div by zero, out-of-bounds index, bad shift → `abort` (C: `__builtin_trap()`,
  wasm: `unreachable`). A check is omitted only when the compiler can prove it (v0: constant
  ranges / literal bounds; later: proofs).
- Ownership (v0): all v0 types are values. Parameters `&T` = read-only borrow, `&mut T` =
  exclusive borrow (passed by pointer, never stored, never returned). The checker rejects passing
  the same variable as `&mut` and any other argument in one call, assigning to non-`var`, and
  borrows escaping. Records/arrays passed by value are copied.

Comments `//` and `/* */`. Kotlin-style: no semicolons needed (newline ends a statement).

## Pipeline (module ownership — each file has ONE owner component)

```
.clv ──Lexer/Parser──▶ AST ──Elab/Check──▶ Core (typed) ──Lower──▶ Flow IR ──Optimize──▶ Flow ──Legalize(target)──▶ Flow
                                    │                                   │
                                    └──LeanModel──▶ .lean (defs + law theorems)   ├─▶ C printer
                                                                                    ├─▶ Wasm binary emitter
                                                                                    ├─▶ WGSL printer (kernels, later)
                                                                                    └─▶ Interp (reference semantics)
```
- `Clever/Syntax/{Token,Lexer,AST,Parser}.lean`
- `Clever/Core/{Types,Core,Elab,Ownership}.lean` — typed Core: every node carries its type;
  literals resolved; implicit checks made explicit (`checkedAdd` etc. as distinct ops).
- `Clever/Flow/{IR,Lower,Legalize,Interp}.lean` — Flow: structured SSA-ish IR over bitvector
  values `iN` (N ∈ 1,8,16,32,64,128), ops mirroring SMT-LIB bitvector ops (`add.wrap`, `mul.hi`,
  `ult`, ...), explicit `trap` on failed checks, `block`/`loop`/`if`/`br`/`ret`, memory only for
  arrays/records (`alloca`, `load`, `store` with explicit index). Legalize per target: wasm has no
  i128 → split to i64 pairs; C keeps `unsigned __int128`.
- `Clever/Backend/{C,Wasm,LeanModel,WGSL}.lean`
- `Clever/Flow/Optimize.lean` — bounded helper inlining, interval/constant propagation,
  fixed-buffer scalar replacement, and dead scalar definitions. C expands small constant
  loops; Wasm expands only innermost ones, flattens small scalar helpers, turns boolean
  products into selects, if-converts small arms and folds again after legalization.
  These passes are tested,
  not yet formally proved. `--no-opt` restores the original C/Wasm compilation path.
- `Main.lean` → `clever` CLI: `clever check F`, `clever run F fn args...` (interpreter),
  `clever c F -o out.c`, `clever wasm F -o out.wasm [--direct]`, `clever lean F -o Model.lean`.
  `clever wasm` takes the LLVM wasm route, the fast path: Flow legalized for wasm
  (`Legalize.legalizeWasmC`, which keeps `mulhiU 64`) printed by the C backend's `wasm32`
  dialect and linked by clang (`CLEVER_CC`). `--direct` selects the direct wasm emitter, a
  small reference backend with the same wasm ABI: keep it correct, do not tune it.

## Semantics source of truth
`Clever/Flow/Interp.lean` is the reference semantics. Every backend must agree with it bit-for-bit
(differential tests). The LeanModel backend emits definitions whose meaning matches the
interpreter (UInt64/BitVec arithmetic; checked ops as `Option`/`Except` or a trap model).

## First programs (bit-exact targets)
- `examples/goldilocks.clv`: p = 2^64 - 2^32 + 1; add, sub, mul (via mulHi + reduce), canonical.
- `examples/poseidon2.clv`: Poseidon2 width 12 over Goldilocks, bit-exact against
  `qp-poseidon-core 3.1.0`. Reference: `/Users/betterclever/projects/quantus/poseidon2/gen.py`,
  `poseidon2.bend`, constants `ref/poseidon2_constants.json`, oracle outputs
  `ref/poseidon2_perm_vectors.txt` (chained permutations from state [0..11]; `perm N` = 12 u64).
  Oracle binary: `~/.cache/quantus-m5/oracle-target/release/quantus-oracle perm N` (Rust, native).
- `examples/u128.clv`: 128-bit arithmetic exercising legalization.

## Rules for agents
- Only edit files you own (listed in your task). Shared type files (`AST.lean`, `Core.lean`,
  `Flow/IR.lean`) are owned by the foundation step; later changes go through the integrator.
- Everything must build: `export PATH=$HOME/.elan/bin:$PATH; lake build` from the repo root.
- No `sorry` in compiler code. Proof files may use `sorry` only if listed in `PROOF_STATUS.md`.
- Keep functions total where easy; `partial def` is fine for the compiler itself.
- Report honestly: what works, what doesn't, with the commands you ran.
