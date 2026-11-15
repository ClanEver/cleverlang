# Proof status

Every `law` in the repository and how it is discharged. Two checkers exist (SPEC-v3 §9):

* **proven**: `proof by lean: …`, Lean tactic text checked by Lean's kernel against the
  generated Lean model (`clever lean`, core Lean 4.34, no Mathlib);
* **kernel**: a Clever proof (`proof by bv`, or a script of the tactics of SPEC-v3 §9.3:
  `rewrite`, `simp`, `use`, `cases`, `induction`, `decide`, ...), checked by Clever's own
  kernel (`Clever/Kernel/`): the claim is translated from the elaborated Core with every call
  unfolded; `bv` bit-blasts it, CaDiCaL refutes its negation and the kernel checks the LRAT
  certificate with Lean's verified checker; the other rules (laws used as lemmas,
  instantiation, rewriting, case splits, induction over a word, evaluation) are proved sound
  in Lean. `clever prove` reports `proven (clever kernel)`. The Lean model states these laws
  as the axioms `kernel.L` (they are not Lean proofs); a Lean proof may use them, and
  `clever prove` then requires the kernel to have proved each one it uses.

  **What a kernel law is about.** For a law over words and Booleans (the word kernel), the
  translation from Core is proven (`Clever/Kernel/FromCoreSound.lean`: `law_valid`,
  `ensures_valid`): a valid kernel claim is true in `CoreSem`, the total semantics of scalar
  Core (`Clever/Kernel/CoreSem.lean`), for every argument, traps included. `CoreSem` itself is
  tested against the interpreter (`clever kernel diff`), not proven. For a law over data (the
  data kernel, message `script (data)` / `auto (data)`) the translation `Rec/FromCore.lean`
  is tested (`clever kernel rec-diff`), not proven. `clever prove F --via lean` proves the
  kernel laws of `F` a second time in Lean, against the model, and fails if Lean refutes one
  (SPEC-v3 §9.7, K4).

A law with no `proof by` is emitted as `theorem … := by sorry`; docs/spec/SPEC-v0.md allows that only for
laws listed here as **sorry**.

`proofs/check.sh` keeps the first table honest: it fails if the model's set of `sorry` laws
differs from the rows marked **sorry** below, if `clever prove` does not report every
**kernel** row `proven (clever kernel)`, if a law has no row, or if a proved law depends on any
axiom other than `propext`, `Classical.choice`, `Quot.sound` and the `kernel.L` of **kernel**
rows (so: no `sorryAx`, and no `bv_decide`/native-code axioms). The workflow is in `proofs/README.md`.

Notation: p = 2^64 - 2^32 + 1 (`P`). "canonical" means `< p`. Laws whose claim is
`a >= P || b >= P || …` require the claim (including "does not trap") only for canonical
a, b, because `||` short-circuits in Clever and in the model.

## `examples/goldilocks_laws.clv` (field code copied verbatim from `examples/goldilocks.clv`)

| law | status | statement | method |
|---|---|---|---|
| `canon_lt` | **kernel** | `canon(x) < P` for every U64 x | `bv` |
| `canon_idem` | **kernel** | `canon(canon(x)) == canon(x)` for every U64 x | `bv` |
| `mulHi_spec` | **kernel** | `mulHi(a, b) == (a * b) >> 64` in U128, i.e. ⌊a·b / 2^64⌋ over Nat, every a, b | `bv` |
| `add_spec` | **kernel** | canonical a, b: `add(a, b) == (a + b) mod p` over Nat, and `add` does not trap | `bv` |
| `add_lt` | **kernel** | canonical a, b: `add(a, b) < P` | `bv` |
| `sub_spec` | **kernel** | canonical a, b: `sub(a, b) == (a + (p - b)) mod p` over Nat, and `sub` does not trap | `bv` |
| `sub_lt` | **kernel** | canonical a, b: `sub(a, b) < P` | `bv` |
| `reduce128_spec` | proven | every lo, hi: `reduce128(lo, hi) == (hi · 2^64 + lo) mod p`, and it does not trap | split + Nat translation + `omega`, with 2^96 ≡ -1 folded by an explicit quotient |
| `mul_spec` | proven | every a, b (canonical or not): `mul(a, b) == (a * b) mod p` over Nat, no trap | `reduce128_spec` + `mulHi` / low-word recombination (`omega`) |
| `mul_lt` | **kernel** | every a, b: `mul(a, b) < P` | `bv` |

Eight are proven by the Clever kernel (`bv`) and two by Lean (`reduce128_spec`, `mul_spec`:
their 128-bit reduction mod p is out of reach of bit-blasting, CaDiCaL does not refute
`reduce128_spec` in 10 minutes). Before SPEC-v3 §9 all ten had Lean proofs (in git
history); the kernel now proves the same eight statements. The model checks in about 3 s and
the kernel laws in about 3 s (`proofs/check.sh`).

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
| `reduceSmall_spec` | proven | every lo and hi < 2^32: `reduceSmall(lo, hi) ≡ hi · 2^64 + lo` | hi · 2^64 ≡ hi · (2^32 - 1), one carry case, `omega` |
| `reduceWS_spec` | proven | every v < 2^96: `reduceWS(v) ≡ v` | `reduceSmall_spec` on the two halves |
| `reduceW_spec` | proven | every 128-bit v: `reduceW(v) ≡ v` | `reduceRaw_spec` on the two halves |
| `mat4_bound` | proven | every x0..x3: each output of the 4x4 block M4 is at most 7 · (2^64 - 1) (its sums do not wrap) | to Nat, `omega` |
| `extLane_spec` | proven | y, c < 2^70, every a: `y + c + a` does not wrap and `extLane(y, c, a) ≡ y + c + a` | `reduceWS_spec` |
| `extLinearAdd_spec` | proven | every state s, constants a and lane i < 12: lane i of `extLinearAdd` ≡ lane i of M_E s + a, M_E = circ(2 M4, M4, M4) as in the Poseidon2 paper | the twelve lanes as `extLane` of exact M4 sums (`mat4_bound`, `extLane_spec`), then a linear identity per lane (`grind`) |
| `intLane_spec` | proven | d < p, base < 2^70, every x: `d · x + base` does not wrap and `intLane(x, d, base) ≡ d · x + base` | `reduceW_spec` |
| `intLane0_spec` | proven | rest < 2^70, every y, rc: `(DIAG[0] + 1) · y + rest + rc` does not wrap and `intLane0(y, rest, rc) ≡` it | `reduceWS_spec` for rest + rc, `reduceW_spec` for the sum |
| `intRound_lanes` | proven | every s, y, rc and lane i < 12: lane 0 of `intRound` is `intLane0(y, rest, rc)`, lane i ≥ 1 is `intLane(s[i], DIAG[i], rest + y)`, rest the sum of lanes 1..11 | the twelve writes, case by case |
| `restSum_spec` | proven | every s, y: rest ≤ 11 · (2^64 - 1) and the sum y + s1 + ... + s11 of the specification equals rest + y | to Nat, `omega` |
| `diag_lt` | proven | every `DIAG[i]` is < p | `decide` per lane |
| `intRound_spec` | proven | every s, S-box output y, rc and lane i < 12: lane i of `intRound` ≡ DIAG[i] · t_i + (t_0 + ... + t_11) (+ rc on lane 0), t = (y, s1, ..., s11), and that value does not wrap | `intRound_lanes`, `restSum_spec`, `diag_lt`, `intLane_spec`, `intLane0_spec`; lane 0 uses (DIAG[0] + 1) · y = DIAG[0] · y + y |

The linear layers sum each lane exactly in U128 and reduce once; the laws from `reduceSmall_spec`
on carry the bounds that make this sound (no U128 sum wraps, the small reduction only sees
values below 2^96). With `exp7Raw_spec` (the S-box) and `addRoundConstant_spec` they cover
every operation of `permuteFast`.

None uses `sorry`; all depend only on `propext`, `Classical.choice`, `Quot.sound`. The model
checks in about 10 s and 1 GB. Nine mutants (canon with `>`, addRaw without its second carry,
reduceRaw without its borrow fix or its 2^96 term, exp7Raw computing x^6, reduceSmall without its
carry fix, a wrong M4 coefficient, the external layer using the wrong column sum, intRound
missing y in the base of lanes 1..11) each break a proof (`proofs/check.sh`).
`Clever/Tests/LazyFieldProofs.lean` proves the same contracts on hand-written Nat models
(including `exp7Raw_correct : exp7Raw x ≡ x^7`), and `Clever/Tests/LazyFieldConstants.lean`
proves every round constant is < p (the precondition of `addRoundConstant_spec`).

Not proven (tested only): that `permuteFast` composes these rounds in the order of the
specification (the loop structure and the folding of the next round's constants into each linear
layer), that the permutation as a whole equals the canonical Poseidon2
(`tests/run.sh` checks the canonicalized outputs against the reference vectors and
`bench/poseidon2/check_lazy_field.mjs`/the Rust oracle), and compiler/backend correctness.

## `lib/crypto/sha256.clv` and `lib/crypto/sha512.clv` (SHA-2, laws in the source)

Each file has the compression function twice: `specCompress`, written from FIPS 180-4 as
printed (64- or 80-word schedule, working variables that shift, `specCh` / `specMaj` /
`specBigSigma*` / `specSmallSigma*` with rotations spelled as two shifts), and `compress`,
the one that ships (16-word rolling schedule, renamed variables, cheaper `ch` / `maj`,
`rotr`), plus `compressHw`, the one the exports use since the hardware intrinsics landed
(SPEC-v1 §8: the same compression function built from `sha256Rounds4` / `sha256Sched4` or
`sha512Rounds2` / `sha512Sched2`, which are the Arm SHA2 / SHA512 instructions on a C target
that has them and their reference bodies in `Clever/Prelude/hw.clv` everywhere else; the
scalar `compress` stays as the portable reference, exported as `sha256_portable` /
`sha512_portable`). The laws tie each optimized piece to its specification-style
definition for all inputs. The same ten laws exist in both files (32-bit words in one,
64-bit in the other).

| law | status | statement | method |
|---|---|---|---|
| `ch_spec` | **kernel** | `ch(x, y, z) == specCh(x, y, z)`: `z ^ (x & (y ^ z))` is `(x & y) ^ (~x & z)` | `bv` |
| `maj_spec` | **kernel** | `maj(x, y, z) == specMaj(x, y, z)`: `(x & y) \| (z & (x \| y))` is `(x & y) ^ (x & z) ^ (y & z)` | `bv` |
| `bigSigma0_spec`, `bigSigma1_spec` | **kernel** | Σ0, Σ1 written with `rotr` equal (4.4), (4.5) / (4.10), (4.11) written with shifts | `bv` |
| `smallSigma0_spec`, `smallSigma1_spec` | **kernel** | σ0, σ1 likewise, (4.6), (4.7) / (4.12), (4.13) | `bv` |
| `schedule_spec` | **kernel** | the rolling-window schedule word equals `σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]` | `bv` (operands of `+%` put in one order first) |
| `round.ensures.0` | proven | `round(a..h, kw)` returns `(d + T1, T1 + T2)` with `T1`, `T2` of §6.2.2 / §6.4.2 step 3 built from the `spec*` functions: the two values the standard assigns to `e` and `a` | Lean: the `ch`, `maj`, Σ facts re-proved inside the proof (bit cases, `rfl`), then rewriting |
| `compress_spec` | proven | every output word of `compress(st, blk)` equals that of `specCompress(st, blk)`, for every state and block | Lean, uses `round.ensures.0` and `schedule_spec` (kernel): both loops as folds, the specification's schedule written once per word (`foldNat_writeOnce`), each pass of eight renamed rounds simulating eight shifting rounds with the window holding W[8i-16 .. 8i+7] mod 16 (`foldNat_sim`), every pass checked symbolically (below) |
| `compressHw_spec` | proven | every output word of `compressHw(st, blk)` equals that of `compress(st, blk)`, the intrinsics being their reference bodies | Lean, uses `compress_spec` and the kernel laws for Σ / σ: the hardware path equals `specCompress` as a function; each pass of four `sha256Rounds4` (eight `sha512Rounds2`) simulates sixteen rounds, the 4 (8) message vectors holding W[16i .. 16i+15]; the block's bytes load as `loadBe32`/`loadBe64`, the vector stores are the eight additions (below) |

Per file, seven laws are proven by the Clever kernel, `round.ensures.0`, `compress_spec` and
`compressHw_spec` by Lean, using only `propext`, `Classical.choice`, `Quot.sound` and the kernel
laws `schedule_spec`, `bigSigma*_spec`, `smallSigma*_spec` (`clever prove`'s audit; no
`bv_decide`, no native code). No law of either file is `sorry`. `python3 tests/crypto/sha2_proofs.py`
(also run by `proofs/check.sh`) checks these statuses and that fourteen planted one-token bugs per
file each break a proof: a wrong operator in `ch` or `maj`, a wrong rotation or shift count in
each Σ / σ, the wrong window word in `schedule`, `T2` for `T1` in `round`, three in the loop
structure of `compress` that no per-piece law sees (a wrong window index in the schedule step, the
schedule starting a pass late, a round fed the wrong constant), and three in the hardware path
(a constant block of the wrong rounds, a schedule intrinsic fed the wrong vector, a state half
added to the wrong vector).

`compressHw_spec` is the same kind of proof: `sha256CompressHw` (`sha512CompressHw`) equals
`specCompress` as a function, so with `compress_spec` it equals `compress`. Its four (five)
passes are related to the specification's rounds by `foldNat_sim`, sixteen rounds per pass, the
invariant being that the message vectors hold the specification's words W[16i .. 16i+15]; one
`sha256Rounds4` is four rounds and one `sha512Rounds2` two (`hwSha*Round` is the specification's
`T1`/`T2`, the Σ laws from the kernel), a `sha256Sched4`/`sha512Sched2` lane is `specSchedule`
of the window, `Vec.loadBe` of the block is `loadBe32`/`loadBe64` of its bytes, and the vector
stores into the chaining value are the specification's eight additions. The model checks the
SHA-256 file in about 45 s and the SHA-512 file in about 3 min.

`compress_spec` is a whole-algorithm proof: `compress` and `specCompress` are equal as functions
(`compress st blk = specCompress st blk`), from which the per-word law follows. The model's loops
are folds (`loopNat_yield`, `foldNat` in the model prelude, SPEC-v3 §9.7); the specification's
64- or 80-word schedule is characterised by `foldNat_writeOnce` (word t is `specSchedule` of the
words below it, the first sixteen are the block's); `foldNat_sim` relates the eight or ten passes
of `compress` to the rounds of the specification, eight per pass, with the invariant that the
16-word window holds the specification's words W[8i-16 .. 8i+7] at their index mod 16. Each pass
is then checked on symbolic working variables and a symbolic schedule: the window update gives
the next eight words, the eight renamed rounds give what eight shifting rounds give. The model
checks in about 45 s (SHA-256) and 75 s (SHA-512), most of it Lean's kernel.

What is and is not claimed:

* **No trap.** `compress`, `specCompress` and every helper are modelled as pure functions
  (no `Except` in their Lean type): the elaborator's range analysis removed every check, so
  for these functions "does not trap" is a property of the model's type, not a separate
  law. That analysis is tested, not proven.
* **The hardware path is proven only through the intrinsics' reference bodies**
  (`compressHw_spec` is about the model, in which `sha256Rounds4` .. `sha512Sched2` are the
  bodies in `Clever/Prelude/hw.clv`). That the Arm instruction computes the reference body is
  **assumed** and listed by `clever trust` (SPEC-v1 §8.4); it is tested: the NIST vectors run
  through `sha256` / `sha512` (the hardware path) next to `*_portable` and `*_spec` on every
  backend, and on arm64 C once with the instructions and once with `-DCLEVER_NO_HW`
  (tests/crypto/sha2_kat.py); and each intrinsic's instruction is compared with its reference
  body and an independent Python model on 10,000 random inputs (tests/hw/check.py).
* **Not proven: that the specification-style code is FIPS 180-4.** It is written to be read
  against the standard, and it is tested against the NIST CAVP vectors (ShortMsg, LongMsg,
  Monte Carlo) and Python's hashlib. The `K` and `IV` tables are checked against values
  computed from the primes (`tools/crypto/sha2_expect.py --consts`).
* **Not proven: padding and the streaming functions** (`finish`, `sha*_update`,
  `sha*_final`). Tested: every message is hashed one-shot and through five different ways
  of cutting it into `update` calls, and the context bytes after each step are compared
  with an independent Python model.
* Compiler and backend correctness, as everywhere in this file, is tested, not proven.

## `lib/crypto/mlkem768.clv` (ML-KEM-768 field arithmetic and compression, laws in the source)

The reductions and the compression functions of ML-KEM-768 (q = 3329) are stated for every
input in their range. Five are proven by the Clever kernel (`bv`); `fqShoup_spec` and
`fqMontRed_spec` (whose products CaDiCaL does not refute in 60 s) by translating the words to
`Nat` (`toNat` lemmas) and `omega`, with the products of two variables and the quotients
named explicitly where `omega` needs them.

| law | status | statement | method |
|---|---|---|---|
| `fqCsub_spec` | **kernel** | `fqCsub(x) == x % q` for every `x < 2q` (the masked conditional subtraction) | `bv` |
| `fqBarrett_spec` | **kernel** | `fqBarrett(x) == x % q` for every 16-bit `x` | `bv` |
| `fqShoup_spec` | proven | for every 16-bit `a`, every `w < q` and `ws = floor(w 2^16 / q)`: `fqShoup(a, w, ws) < 2q` and `fqShoup(a, w, ws) == a w (mod q)` | Shoup's bound: `2^16 (a w - t q) = q (a ws mod 2^16) + a (w 2^16 mod q) < 2^17 q` |
| `fqMontRed_spec` | proven | for every `x < 2^16 q`: `fqMontRed(x) < 2q` and `fqMontRed(x) 2^16 == x (mod q)` | `x + m q` is divisible by `2^16` because `q * 3327 = -1 (mod 2^16)` |
| `compress10_spec`, `compress4_spec`, `compress1_spec` | **kernel** | for every `x < q`: the multiply-shift computes `Compress_d(x) = floor((2^(d+1) x + q) / 2q) mod 2^d` (FIPS 203 §4.2.1), d = 10, 4, 1 | `bv` |

The Lean proofs use only `propext`, `Classical.choice` and `Quot.sound` (`clever prove`'s
audit). `python3 tests/crypto/sha2_proofs.py mlkem768` (run by `proofs/check.sh`) checks
the statuses and that seven planted bugs (the wrong constant in `fqCsub`, `fqShoup`,
`fqBarrett` and `fqMontRed`, an off-by-one rounding constant or multiplier in each
compression) each break a proof.

Not proven: the NTTs, the lazy-reduction bounds between butterflies, decompression, the
byte encodings and the KEM itself. These are tested: `tests/models/crypto/mlkem768_ref.py`, a
textbook FIPS 203 model that reproduces all 80 NIST ACVP ML-KEM-768 vectors, supplies the
expected values for every backend. That no branch, index or division depends on a secret
is checked by `clever secrets` only once `Secret<..>` labels are added; today the
constant-time discipline is by review.

## `Eq.lawful` and the `Eq` laws (SPEC-v3 §3.4; every program with `Eq` impls)

The `Eq` trait (`Clever/Prelude/ord.clv`) states `reflexive`, `symmetric` and `transitive` for
every impl. Which impls prove them:

| impls | `Eq.lawful<T>` | `reflexive`, `symmetric`, `transitive` | method |
|---|---|---|---|
| `Bool`, `U8` .. `U128` | not stated | **kernel** | `bv` (`law .. proof by bv` in the impl) |
| `I8` .. `I128` | proven | proven | `clever_eq_laws` (`law .. proof by lean:` in the impl) |
| derived (`@derive(Eq)`) on a non-generic record or enum whose fields are integers, `Bool` or such types | proven | proven | the impl's laws get `proof by lean: clever_eq_laws` from `Core.Derive` |
| derived on a generic, recursive or other type; written by hand | not stated | tested (`clever test`) | |

`Eq.lawful<T>` is stated by the Lean model, not in Clever: `∀ a b, Eq.eq<T>(a, b) = .ok (decide (a = b))`,
i.e. `eq` does not trap and is equality (Lean's `LawfulBEq`). The model proves it by splitting
`a` and `b` into constructors, unfolding `eq` and rewriting the fields' own `Eq.lawful`;
`clever_eq_laws` (a tactic of the model prelude) proves the three laws from it. `clever prove`
reports both as `proven` (Lean, axiom audit: propext and Quot.sound only).
`python3 proofs/eq_lawful.py` (run by `proofs/check.sh` and by `tests/run.sh`) checks the
statuses on `tests/cases/derive_eq_lawful.clv` (records, an enum with a record payload, a
record nesting both, an empty record, the signed impls) and plants three one-token bugs in a
hand-written impl that claims the same proofs (an equality that ignores a field, a `!=`, an
`||`): each makes a law fail. Not claimed: that `Core.Derive` writes the `eq` it documents
(the proofs are about the `eq` it wrote, whatever it is), and the `Ord` laws of derived and
hand-written impls (tested).

The `Ord` laws (`consistent`, `antisymmetric`, `leTransitive`, `Clever/Prelude/ord.clv`) of the
prelude impls for `Bool`, `U8` .. `U128` and `I8` .. `I128` are **kernel** (`law .. proof by
simp` in the impl, the data kernel: `compare` returns the enum `Ordering`; 33 laws, tested
only before 2026-11-15). `clever prove` reports them `proven (clever kernel)` in every program
that includes the prelude (`tests/kernel/data.clv` is one).

## Imperative and heap code (`tests/kernel/imperative.clv`, data kernel, SPEC-v3 §9.7)

`&mut` parameters by state passing, early `return`, loops, arrays and `Bytes` as lists, in
the data kernel (`proof by` scripts, `clever prove` reports `proven (clever kernel)`):

| law | status | statement | method |
|---|---|---|---|
| `bumpAdds` | **kernel** | a `&mut` update and the result of the same call | `simp` |
| `twoWrap` | **kernel** | two `&mut` values (a word and a `Buf`) and a `Bool` result | `simp` |
| `clampLe` | **kernel** | an early `return` bounds the result | `simp` |
| `sumKnown`, `whileKnown`, `firstKnown`, `breakKnown` | **kernel** | a `for` over `b.len`, a `while` with a measure, `return` inside a loop, `break`: closed claims | `decide` |
| `idxSmall` | **kernel** | an index below the length of an array literal | `simp` |
| `loadKnown` | **kernel** | `loadLe16` of two bytes | `decide` |
| `pushLen` | **kernel** | `push` adds one to the length, every `Bytes` | `induction b; simp` |

Planted and refused in the same file: `bumpForgot`, `clampLt`, `whileWrong`, `firstWrong`,
`idxAll` (index 4 of four traps), `loadPast` (a load past the end traps), `pushSame`, and `ifCondTraps`, `ifCondTrapsStmt`, `ifCondTrapsRet` (an `if` whose branches agree still traps in its condition: a fault of the translation, fixed).

**Tested, not proven** (they translate: every `apps/kv` law and the heap laws of `lib/std`
except the float ones): `apps/kv/cmd_laws.clv` (`starAll`, `escapedExact`, `questionOne`,
`prefixStar`, `intRoundTrip`), `apps/kv/table_laws.clv` (`tableIsModel`, `getAfterSet`,
`delRemoves`), `apps/kv/resp.clv` (7 laws), `lib/std/collections.clv` (4), `lib/std/strings.clv`
(7 of 9; `f64_roundtrip`, `f32_roundtrip` read floats), `lib/std/time.clv`'s `iso_roundtrip`.
Each runs a loop over a run-time bound, and a proof about a loop needs a lemma about its loop
function, which a script cannot name yet (SPEC-v3 §9.7 Not built: the proposed loop
`invariant`); `starAll` and `questionOne` also overflow `globMatch`'s checked guard
`(pl + 2) * (sl + 2)` at lengths near `2^64`, which a list type allows. `lib/std/json.clv`'s
laws read `F64`.

## Other laws in the repository (not part of this track)

| law | file | status | why |
|---|---|---|---|
| `add_comm` | `examples/goldilocks.clv` | **kernel** | `bv` |
| `mul_comm` | `examples/goldilocks.clv` | **kernel** | `bv` (the kernel orders the operands of `*%` first, so `a * b` and `b * a` are one circuit) |
| `canon_lt` | `examples/goldilocks.clv` | **kernel** | `bv` |
| `mul_one` | `examples/goldilocks.clv` | **kernel** | `bv` |
| `sub_add` | `examples/goldilocks.clv` | **kernel** | `bv` (about 30 s of SAT solving) |
| `add_sub` | `examples/u128.clv` | **kernel** | `bv` |
| `make_split` | `examples/u128.clv` | **kernel** | `bv` |
| `double_is_add` | `tests/cases/laws.clv` | proven | `simp` |
| `xor_self` | `tests/cases/laws.clv` | proven | `simp` |
| `and_comm` | `tests/cases/laws.clv` | proven | `bv_decide` |
| `wrap_add_comm` | `tests/cases/laws.clv` | **sorry** | deliberately unproved (tests the `sorry` path) |

The Lean-model backend's own unit models (`tests/leanmodel/*.lean`) keep their status in
`tests/leanmodel/<Name>.PROOF_STATUS.md`.
