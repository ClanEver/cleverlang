# Verified Curve25519 / X25519 / Ed25519 — status and receipts

Branch `feat/verified-curve25519` (from `main` @ `7db9a290`). All proofs are in
`proofs/curve25519/` (core Lean 4.34.0, no Mathlib) and are about the models that
`clever lean` emits for the production sources `lib/crypto/x25519.clvr` and
`lib/crypto/ed25519.clvr`; `proofs/curve25519/check.sh` regenerates those models on every run.
No `.clvr` source, compiler, runtime or test file was changed
(`git diff 7db9a290 -- lib Clever runtime tests tools Main.lean lakefile.toml` is empty), so the
generated C and wasm are byte-identical to the branch base.

## Headline results

| Claim | Theorem | Status |
|---|---|---|
| p = 2^255 − 19 is prime | `C25519Prime.prime_p25519` | proven (Pratt certificate, 52 nodes, kernel-checked) |
| Fermat's little theorem | `C25519Prime.fermat` | proven (for every prime) |
| **X25519 is RFC 7748** | `X25519.C25519.x25519_correct` | proven, **one explicit hypothesis**: safegcd's `Inv.invSecret z = z^(p−2)` for canonical z |
| The production ladder = RFC 7748 ladder (all clamped k, all u incl. u = 0) | `X25519Spec.cfinal_eq_ladder` | proven, no hypothesis |
| Every x25519.clvr field op correct mod p (except the inversion) | Layer A below | proven |
| Montgomery x-only differential addition / doubling; RFC step computes x(2P), x(P+Q) | `Montgomery.diffadd`, `dbl_x`, `ladder_add_x`, `ladder_dbl_x` | proven |
| Every ed25519.clvr field op on the secret path correct mod p, incl. inversion = z^(p−2) | Layer C below | proven |
| `edAddCompleteSecret` implements the complete Edwards group law | `Ed25519.E25519.edAddCompleteSecret_group_law` | proven (with `complete`, `d_nonsquare`, closure) |
| `edMulSecret` loop invariant (all intermediates valid curve points) | `Ed25519.E25519.edMulSecret_valid` | proven; [k]P itself not stated (see boundaries) |

`x25519_correct`, verbatim:

```lean
theorem x25519_correct (out k u : Vector UInt8 32)
    (hinv : ∀ z : V, val4 z < P → fe (Inv.invSecret z) = fe z ^ (pp - 2)) :
    x25519 out k u = .ok (X25519Spec.x25519 k u)
```

`X25519Spec.x25519` is RFC 7748 §5 written as a Lean function over F_p: decodeScalar25519
(`clamp`), decodeUCoordinate (mask bit 255, reduce), the 255-iteration ladder with `cswap` and
a24 = 121665, the final cswap, `x_2 * z_2^(p−2)`, encodeUCoordinate (little-endian canonical value).
`x25519` on the left is the model of the exported production function (bytes in, bytes out; it
also shows the function never traps).

## Layer A — `lib/crypto/x25519.clvr`, 4×64-bit limbs (`X25519Field`, `X25519Ladder`)

value `val4 a = a0 + 2^64 a1 + 2^128 a2 + 2^192 a3`; "loose" = `val4 < 2^255 + 2^23`.

| # | Spec item | Theorem | Statement |
|---|---|---|---|
| 1 | feAdd | `feAdd_spec`, `fe_feAdd` | `val4 (feAdd a b) ≡ val4 a + val4 b`, loose, all inputs |
| 2 | feSub | `feSub_spec`, `fe_feSub` | for `val4 b < 2^256 − 38` (every loose b): `feSub a b + b ≡ a`; never wraps |
| 3 | feMul | `feMul_spec`, `fe_mulP` | all four schoolbook rows (`feRow0..3`, exact) + `feReduce` (2^256 ≡ 38): never traps, `≡ a·b`, loose |
| 4 | feSq | `feSq_spec` | doubled cross products + squares: `≡ a²`, loose |
| 5 | feMul121666 (the source's constant; RFC's a24 = 121665 appears as 121666 − 1) | `feMul121666_spec` | `≡ 121666·a`, loose |
| 6 | feCanon | `feCanon_spec` | `val4 (feCanon a) < p ∧ val4 (feCanon a) = val4 a % p` (all inputs; hence unique encoding) |
| 7 | feInvert | — | **not proven**: safegcd (`lib/crypto/safegcd.clvr`); hypothesis of `x25519_correct` |
| 8 | feSelect | `feSelect_spec` | `feSelect c x y = if c then x else y` |

Also `feFold_val`/`feFold_spec`, `feReduce_spec`, `feToBytes_spec` (= encodeUCoordinate),
`fe_feFromBytes` (= decodeUCoordinate), `code_bit` (the ladder's byte/shift read is
`testBit` of the little-endian scalar).

## Layer B — the ladder (`X25519Ladder`, `X25519Main`, `Montgomery`)

1. Curve and x-line: `Montgomery.OnCurve` (v² = u³ + 486662u² + u), `addX`, `dblX`; projective
   points as `(X : Z)` with `X = x·Z`.
2. Differential addition and doubling: `diffadd` (x(P+Q)·x(P−Q)·(x_P − x_Q)² = (x_P x_Q − 1)²),
   `dbl_x`; `ladder_add_x` / `ladder_dbl_x`: one `X25519Spec.step` maps representatives of x(P2),
   x(P3) with x(P2 − P3) = x1 to representatives of x(P2 + P3) and x(2P2).
3. Ladder: the production code never swaps; it doubles `m` when the bit differs from the previous
   one, peels bit 254 (= 1) and bits 2..0 (= 0). `rel_step` (all four bit/prev cases),
   `rel_init`, `fold_rel` (251 iterations), `rel_final` (three zero bits, final cswap, the
   projective factor cancels by Fermat) and the degenerate u = 0 track (`rel0_*`) give
   `cfinal_eq_ladder`; `x25519_correct` connects the concrete model (bytes, limbs, both loops,
   `feMul` never trapping) to it.
4. Clamping: the source has no `clampScalar` function (the ladder reads bits 253..3 and hard-codes
   the rest). `clamp_bits` proves RFC 7748's constraints on decodeScalar25519 (bits 0, 1, 2, 255
   clear, 254 set) and `clamp_testBit` + `code_bit` prove the code reads exactly the clamped bits.
   This is a Lean proof, not `proof by bv`: adding a `clampScalar` function to the production file
   only to prove a law about it would not be about the code that runs.

## Layer C — `lib/crypto/ed25519.clvr`, 5×51-bit limbs (`Ed25519Field`, `Edwards`, `EdwardsMul`)

value `val5 a = a0 + 2^51 a1 + … + 2^204 a4`; `Lim k a`: every limb < 2^k.

1. Field: `feCarryWide_spec`; `feMul_spec`, `feSq_spec` (limbs < 2^54 → `≡ a·b`, `≡ a²`, limbs
   < 2^52); `feAdd_spec` (exact); `feWeak_spec`; `feSub_spec` (`≡ a − b`, limbs < 2^52);
   `fe5_feSqN` (the squaring loop: `z^(2^n)`); `feInvert_spec` (the whole addition chain:
   `z^(p−2)`, which is 1/z by Fermat). The `…Secret` functions are the same functions
   (`feMulSecret_eq`, …, `feInvertSecret_eq`); `feSelectSecret_spec`.
2. Curve: `ED_D_eq` (the source's d satisfies d·121666 = −121665), `ED_2D_eq` (2d), `iE_sq`
   (SQRT_M1² = −1), `OnCurveE` (−x² + y² = 1 + dx²y²), extended points `EP`, `ValidE` (Z ≠ 0,
   XY = ZT, affine point on the curve).
3. Group law: `edAddCompleteSecret_fe` (the production addition computes the
   Hisil–Wong–Carter–Dawson unified formulas over F_p, limbs stay < 2^52), `hwcd_xyzt`,
   `hwcd_affine` (the affine Edwards addition law), `dE_euler` / `d_nonsquare` (d^((p−1)/2) = −1),
   `complete` (1 ± d·x1x2y1y2 ≠ 0 on the curve), `eadd_on_curve` (closure), and
   `edAddCompleteSecret_group_law`: valid + tight in ⇒ valid + tight out, with affine coordinates
   equal to the Edwards sum.
4. Scalar multiplication: `edMulSecret_valid` (table, four doublings, constant-time selection,
   addition: every intermediate is a valid curve point with tight limbs).

## Receipts

`SKIP_BUILD=1 proofs/curve25519/check.sh` (2026-11-28, Apple M-series, Lean 4.34.0, run while
other test jobs shared the machine):

```
== 1. models (clever lean)
  Functions: 81, laws: 4, unproved laws (by sorry): none       (x25519.clvr)
  Functions: 116, laws: 2, unproved laws (by sorry): none      (ed25519.clvr)
== 2. clever prove (fresh cache)
proven (clever kernel)  feSelect_spec / feFold_bound / feCanon_step_lt_p / feCanon_fold_range
proven (clever kernel)  feWeak_bounds / feSubLazy_bounds
== 3. compile models and proofs (lake env lean)
  Prime25519: 1 s   PrimeCert: 1 s   Fp25519: 0 s   X25519Tac: 4 s   X25519Field: 14 s
  X25519Ladder: 9 s   X25519Main: 1 s   Montgomery: 3 s   Ed25519Field: 4 s   Edwards: 3 s
  EdwardsMul: 1 s
== 4. axiom audit
  304 theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}
== 5. source grep
  no sorry / axiom / native_decide / bv_decide
OK (54 s)
```

Axiom audit breakdown (`#print axioms` on all 304 theorems): 174 `[propext, Classical.choice,
Quot.sound]`, 94 `[propext, Quot.sound]`, 16 `[propext]`, 18 none. No `sorryAx`, no
`Lean.ofReduceBool`, no `kernel.*` law axiom. Selected lines, verbatim:

```
'C25519Prime.prime_p25519' depends on axioms: [propext, Classical.choice, Quot.sound]
'C25519Prime.fermat' depends on axioms: [propext, Classical.choice, Quot.sound]
'X25519.C25519.feMul_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'X25519.C25519.feSq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'X25519.C25519.feCanon_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'X25519Spec.cfinal_eq_ladder' depends on axioms: [propext, Classical.choice, Quot.sound]
'X25519.C25519.x25519_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Montgomery.diffadd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Montgomery.ladder_add_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'Montgomery.ladder_dbl_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ed25519.E25519.feMul_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ed25519.E25519.feSq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ed25519.E25519.feInvert_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ed25519.E25519.d_nonsquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ed25519.E25519.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ed25519.E25519.edAddCompleteSecret_group_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ed25519.E25519.edMulSecret_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The certificate's big numbers (modular exponentiations of 255-bit numbers, gcds) and the
constant checks (`ED_D_eq`, `dE_euler`, …) are evaluated by the Lean kernel (`decide`,
`decide +kernel`; GMP-backed `Nat`), not by compiled code.

Regressions (same compiler binary as the branch base; nothing it is built from changed):

| Check | Result |
|---|---|
| `lake build clever` | `Build completed successfully (448 jobs).` |
| `python3 tools/perf_expect.py --kinds static,count` | all 12 pass, incl. `ok checks: x25519 static trap sites: 0`; exit 0 |
| `SKIP_BUILD=1 tests/run.sh x25519 ed25519` (RFC 7748 §5.2/§6.1, RFC 8032 §7.1, Wycheproof) | `lib/crypto/x25519.clvr` interp 102/102, C/wasm/JS 705/705; `lib/crypto/ed25519.clvr` interp 71/71, C/wasm/JS 484/484 |
| `SKIP_BUILD=1 tests/run.sh --targets lean x25519 ed25519` (the vectors on the Lean model the theorems are about) | `lib/crypto/x25519.clvr` lean 8/8, `lib/crypto/ed25519.clvr` lean 8/8, `tests/sched/x25519_hand.clvr` lean 102/102 |
| — both runs, other sections | 2 FAIL, both wasm `--direct` SIMD lowering (`tests/sec/check_tbl16.py`: "wasm --direct (SIMD): no i8x16.swizzle"; `tests/wasm_direct`), unrelated to Curve25519 and independent of this branch |
| `SKIP_BUILD=1 SKIP_TBL16=1 tests/sec/run.sh` (how `tests/run.sh` invokes it) | `tests/sec: all checks passed` (the full run without `SKIP_TBL16` hits the same tbl16 failure) |
| `clever secrets` on both files | constant-time `Secret<T>` report, exit 0 |
| `clever c … --require-noabort` on both files | exit 0 |
| `clever c … --tv=strict` on both files | exit 0 (x25519 C identical to the plain build) |

## Boundaries (what is *not* proven)

1. **X25519's inversion.** `feInvert` calls `Inv.invSecret` from `lib/crypto/safegcd.clvr`
   (Bernstein–Yang safegcd, 10 batches of 59 divsteps). Its correctness for every input rests on
   the bound that 590 divsteps suffice for 256-bit inputs, which is a computer-assisted
   convex-hull argument not formalized here. `x25519_correct` therefore takes
   `∀ z, val4 z < P → fe (Inv.invSecret z) = fe z ^ (pp - 2)` as an explicit hypothesis (that is
   exactly the modular inverse, and 0 for 0). Everything else in X25519 is unconditional.
2. **Group associativity.** No elliptic-curve group (associativity of chord-and-tangent or of the
   Edwards law) is formalized, so neither "the ladder computes x([k]P)" nor "edMulSecret computes
   [k]P" is stated. Instead: X25519 refines RFC 7748's normative ladder exactly, each ladder step is
   proven to compute (2P, P+Q) on the x-line, and `edMulSecret` is proven to keep every
   intermediate a valid curve point built from complete additions.
3. **Ed25519 coverage.** Proven: the field (secret path), inversion, constants, the complete
   addition, `edMulSecret`'s invariant. Not proven: the public verification path
   (`edDoubleScalarMul`, `edAdd`/`edSub`/`edDouble` with `feSubLazy`, `edDecodePoint`,
   `fePow22523`, Ed25519's `feToBytes`, scalar reduction mod L, SHA-512) and hence no
   `ed25519_verify` = RFC 8032 theorem.
4. **Trusted base.** The theorems are about the Lean model of the source. That the model matches
   the reference interpreter and that the compiled C/wasm match the source are the compiler's
   obligations (its own proofs, translation validation, differential tests), not shown here.
   Lean's kernel, `propext`, `Classical.choice`, `Quot.sound` are trusted.
5. **Constant time** is not part of these proofs; it is the `Secret<T>` checker's claim
   (`clever secrets` lists what is checked, tested and assumed).
6. **A source-comment imprecision found:** `ed25519.clvr`'s `feSub` comment allows limbs of b
   below 2^55, but limb 0 of 16p is 2^55 − 304, so b's limb 0 must stay below that for the
   subtraction not to wrap; `feSub_spec` assumes b below 2^54. Every caller passes values below
   2^52, so no code path is affected.
7. `clever prove` printed "Lean 4.34.0 was not started (all keys cached)" even with a fresh
   `--cache` directory: the six in-file laws are checked by Clever's own kernel. None of the Lean
   proofs above uses the `kernel.*` axioms the model states for them (the audit would show it).
