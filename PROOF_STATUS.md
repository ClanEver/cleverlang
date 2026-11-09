# Proof status

Every `law` in the repository and how it is discharged in the generated Lean model
(`clever lean`, core Lean 4.34, no Mathlib). A law with no `proof by` is emitted as
`theorem … := by sorry`; BRIEF.md allows that only for laws listed here as **sorry**.

`proofs/check.sh` keeps the first table honest: it fails if the model's set of `sorry` laws
differs from the rows marked **sorry** below, if a law has no row, or if a proved law depends
on any axiom other than `propext`, `Classical.choice`, `Quot.sound` (so: no `sorryAx`, and no
`bv_decide`/native-code axioms). The workflow is in `proofs/README.md`.

Notation: p = 2^64 - 2^32 + 1 (`P`). "canonical" means `< p`. Laws whose claim is
`a >= P || b >= P || …` require the claim (including "does not trap") only for canonical
a, b, because `||` short-circuits in Clever and in the model.

## `examples/goldilocks_laws.clv` (field code copied verbatim from `examples/goldilocks.clv`)

| law | status | statement | method |
|---|---|---|---|
| `canon_lt` | proven | `canon(x) < P` for every U64 x | split + `omega` |
| `canon_idem` | proven | `canon(canon(x)) == canon(x)` for every U64 x | split + `omega` |
| `mulHi_spec` | proven | `mulHi(a, b) == (a * b) >> 64` in U128, i.e. ⌊a·b / 2^64⌋ over Nat, every a, b | `bv_decide` (closed by its rewriting preprocessor; no SAT call, no native axiom) |
| `add_spec` | proven | canonical a, b: `add(a, b) == (a + b) mod p` over Nat, and `add` does not trap | split + Nat translation + `omega`, quotient witness |
| `add_lt` | proven | canonical a, b: `add(a, b) < P` | corollary of `add_spec` |
| `sub_spec` | proven | canonical a, b: `sub(a, b) == (a + (p - b)) mod p` over Nat, and `sub` does not trap | split + Nat translation + `omega`, quotient witness |
| `sub_lt` | proven | canonical a, b: `sub(a, b) < P` | split + `omega` |
| `reduce128_spec` | proven | every lo, hi: `reduce128(lo, hi) == (hi · 2^64 + lo) mod p`, and it does not trap | split + Nat translation + `omega`, with 2^96 ≡ -1 folded by an explicit quotient |
| `mul_spec` | proven | every a, b (canonical or not): `mul(a, b) == (a * b) mod p` over Nat, no trap | `reduce128_spec` + `mulHi` / low-word recombination (`omega`) |
| `mul_lt` | proven | every a, b: `mul(a, b) < P` | corollary of `mul_spec` |

All ten are proven; none uses `sorry`. The model checks in about 3 s (`proofs/check.sh`).

Notes on what is and is not claimed:

* `add` and `sub` are only specified for canonical inputs. That is not a weakness of the
  proof: for non-canonical inputs `add` really traps (`add(2^64-1, 2^64-1)`: the carry branch
  overflows the checked `+`), which `examples/goldilocks_laws.expect` checks (interpreter and
  Lean model; the file has no exports, so C and wasm do not run it).
* `mul` / `reduce128` are proven for **all** U64 inputs, which is stronger than the
  canonical-input statement that was asked for.
* "over Nat" is stated in U128 inside the Clever law (Clever has no Nat type). No U128
  operand in these laws can wrap (a + b, a + (p - b) and a · b are all < 2^128), and the
  proofs translate both sides to `Nat` with `BitVec.toNat`, so the theorems Lean checks are
  the Nat statements. For `sub` the Nat form is `(a + (p - b)) mod p`, the truncation-free
  way to write `(a - b) mod p`.
* The laws are about the model emitted by `Clever/Backend/LeanModel.lean`. That the model
  means the same as the interpreter, and that the C / wasm backends agree with the
  interpreter, is checked by differential tests (`tests/run.sh`, which also runs this file
  through all targets), not proven.
* `exp7` and `pow` have no laws yet.

## `examples/poseidon2_lazy.clv` (noncanonical Goldilocks Poseidon2; laws in the source)

The kernel keeps any U64 as a representative of its residue mod p and canonicalizes only at the
exports. These laws are stated next to the code that ships (no copy) and proved against the
model `clever lean` emits for the file. "≡" below means equal mod p, stated in the law as
`f(..).toU128() % P.toU128() == exact % P.toU128()`, where the exact side cannot wrap in U128.

| law | status | statement | method |
|---|---|---|---|
| `canon_spec` | proven | every word x: `canon(x) == x mod p` (so canonical), no trap | split + `omega` |
| `addRaw_spec` | proven | every a, b: `addRaw(a, b) ≡ a + b` | carry cases to Nat, `omega` with an explicit multiple of p |
| `addRoundConstant_spec` | proven | every a, canonical b: `addRoundConstant(a, b) ≡ a + b` | as `addRaw` (one carry fix suffices because b < p) |
| `reduceRaw_spec` | proven | every lo, hi: `reduceRaw(lo, hi) ≡ hi · 2^64 + lo` | split hi = 2^32·q + r, borrow/carry cases, `omega` with witness q·(2^32+1) + r ± 1 |
| `mulRaw_spec` | proven | every a, b: `mulRaw(a, b) ≡ a · b` | `reduceRaw_spec` + hi:lo of the exact product |
| `exp7Raw_spec` | proven | every x: `exp7Raw(x) ≡ x^7`, the right side computed as seven exact products each reduced mod p | `mulRaw_spec` + `Nat.mul_mod` |

None uses `sorry`; all depend only on `propext`, `Classical.choice`, `Quot.sound`. Five mutants
(canon with `>`, addRaw without its second carry, reduceRaw without its borrow fix or its
2^96 term, exp7Raw computing x^6) each break a proof (`proofs/check.sh`).
`Clever/Tests/LazyFieldProofs.lean` proves the same contracts on hand-written Nat models
(including `exp7Raw_correct : exp7Raw x ≡ x^7`), and `Clever/Tests/LazyFieldConstants.lean`
proves every round constant is < p (the precondition of `addRoundConstant_spec`).

Not proven (tested only): that the permutation as a whole equals the canonical Poseidon2
(`tests/run.sh` checks the canonicalized outputs against the reference vectors and
`tools/check_lazy_field.mjs`/the Rust oracle), and compiler/backend correctness.

## Other laws in the repository (not part of this track)

| law | file | status | why |
|---|---|---|---|
| `add_comm` | `examples/goldilocks.clv` | **sorry** | no proof text given; follows from `add_spec` (for `gl_add`, which canonicalizes first) but laws cannot reference another file yet |
| `mul_comm` | `examples/goldilocks.clv` | **sorry** | no proof text given; follows from `mul_spec` |
| `canon_lt` | `examples/goldilocks.clv` | **sorry** | no proof text given; same statement as the proven `canon_lt` above (via `gl_canon`) |
| `mul_one` | `examples/goldilocks.clv` | **sorry** | no proof text given; follows from `mul_spec` and `canon_lt` |
| `sub_add` | `examples/goldilocks.clv` | **sorry** | no proof text given; follows from `add_spec`, `sub_spec` |
| `add_sub` | `examples/u128.clv` | **sorry** | no proof text given |
| `make_split` | `examples/u128.clv` | **sorry** | no proof text given |
| `double_is_add` | `tests/cases/laws.clv` | proven | `simp` |
| `xor_self` | `tests/cases/laws.clv` | proven | `simp` |
| `and_comm` | `tests/cases/laws.clv` | proven | `bv_decide` |
| `wrap_add_comm` | `tests/cases/laws.clv` | **sorry** | deliberately unproved (tests the `sorry` path) |

The Lean-model backend's own unit models (`tests/leanmodel/*.lean`) keep their status in
`tests/leanmodel/<Name>.PROOF_STATUS.md`.
