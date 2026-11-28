import X25519Field
import Fp25519

/-!
# Layer B: the X25519 ladder of `lib/crypto/x25519.clvr` against RFC 7748

* `fe a : F` reads four limbs as an element of F_p; the Layer A theorems become ring equations.
* `X25519Spec.x25519` is RFC 7748 §5 verbatim (decodeScalar25519, decodeUCoordinate, the ladder
  with `cswap` and a24 = 121665, `x_2 * z_2^(p-2)`, encodeUCoordinate), over F_p.
* `x25519_correct`: the model of the production `x25519` returns exactly the RFC output for every
  scalar and u-coordinate, assuming only that the safegcd inversion `Inv.invSecret` (a separate
  module, `lib/crypto/safegcd.clvr`) computes `z^(p-2)` — stated as an explicit hypothesis.
-/

namespace X25519
namespace C25519
open C25519Prime

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Limbs as field elements -/

/-- The field element four limbs denote. -/
def fe (a : Vector UInt64 4) : F := F.ofNat (val4 a)

theorem fe_val (a : Vector UInt64 4) : (fe a).val = val4 a % P := F.val_ofNat _

theorem fe_eq_iff {a b : Vector UInt64 4} : fe a = fe b ↔ val4 a % P = val4 b % P :=
  ⟨fun h => by rw [← fe_val, ← fe_val, h], fun h => F.ext (by rw [fe_val, fe_val, h])⟩

theorem F.ofNat_add (x y : Nat) : F.ofNat (x + y) = F.ofNat x + F.ofNat y :=
  F.ext (by rw [F.val_add, F.val_ofNat, F.val_ofNat, F.val_ofNat, Nat.add_mod])

theorem F.ofNat_mul (x y : Nat) : F.ofNat (x * y) = F.ofNat x * F.ofNat y :=
  F.ext (by rw [F.val_mul, F.val_ofNat, F.val_ofNat, F.val_ofNat, Nat.mul_mod])

theorem F.ofNat_mod (x : Nat) : F.ofNat (x % P) = F.ofNat x :=
  F.ext (by rw [F.val_ofNat, F.val_ofNat]; exact Nat.mod_mod x pp)

theorem fe_of_mod {a : Vector UInt64 4} {x : Nat} (h : val4 a % P = x % P) : fe a = F.ofNat x := by
  rw [fe, ← F.ofNat_mod, h, F.ofNat_mod]

theorem fe_feAdd (a b : Vector UInt64 4) : fe (feAdd a b) = fe a + fe b := by
  rw [fe_of_mod (feAdd_spec a b).1, F.ofNat_add]; rfl

theorem fe_feSub (a b : Vector UInt64 4) (hb : Loose b) : fe (feSub a b) = fe a - fe b := by
  have h := feSub_spec a b (by unfold Loose at hb; omega)
  have : fe (feSub a b) + fe b = fe a := by
    rw [fe, fe, ← F.ofNat_add, ← F.ofNat_mod, h, F.ofNat_mod]; rfl
  rw [← this]; grind

theorem fe_feSq (a : Vector UInt64 4) : fe (feSq a) = fe a * fe a := by
  rw [fe_of_mod (feSq_spec a).1, F.ofNat_mul]; rfl

theorem fe_feMul121666 (a : Vector UInt64 4) : fe (feMul121666 a) = F.ofNat 121666 * fe a := by
  rw [fe_of_mod (feMul121666_spec a).1, F.ofNat_mul]; rfl

theorem fe_feSelect (c : Bool) (x y : Vector UInt64 4) :
    fe (feSelect c x y) = if c then fe x else fe y := by
  rw [feSelect_spec]; cases c <;> rfl

/-- `feMul` never traps; `mulP` is its result. -/
noncomputable def mulP (a b : Vector UInt64 4) : Vector UInt64 4 := Classical.choose (feMul_spec a b)

theorem feMul_ok (a b : Vector UInt64 4) : feMul a b = .ok (mulP a b) :=
  (Classical.choose_spec (feMul_spec a b)).1

theorem fe_mulP (a b : Vector UInt64 4) : fe (mulP a b) = fe a * fe b := by
  unfold mulP; rw [fe_of_mod (Classical.choose_spec (feMul_spec a b)).2.1, F.ofNat_mul]; rfl

theorem loose_mulP (a b : Vector UInt64 4) : Loose (mulP a b) :=
  (Classical.choose_spec (feMul_spec a b)).2.2

theorem loose_feSq (a : Vector UInt64 4) : Loose (feSq a) := (feSq_spec a).2
theorem loose_feAdd (a b : Vector UInt64 4) : Loose (feAdd a b) := (feAdd_spec a b).2

theorem loose_feSelect (c : Bool) {x y : Vector UInt64 4} (hx : Loose x) (hy : Loose y) :
    Loose (feSelect c x y) := by
  rw [feSelect_spec]; cases c <;> assumption

end C25519
end X25519

/-! ## RFC 7748 §5, over F_p -/

namespace X25519Spec
open C25519Prime
set_option linter.unusedSimpArgs false

/-- a24 = (486662 - 2) / 4. -/
def A24 : F := F.ofNat 121665

/-- The ladder state of RFC 7748: `(x_2 : z_2)`, `(x_3 : z_3)` and `swap`. -/
structure St where
  x2 : F
  z2 : F
  x3 : F
  z3 : F
  swap : Bool

/-- One iteration of the RFC 7748 loop for the bit `kt` (cswap, then the formulas). -/
def step (x1 : F) (kt : Bool) (s : St) : St :=
  let sw := s.swap ^^ kt
  let x2 := if sw then s.x3 else s.x2
  let x3 := if sw then s.x2 else s.x3
  let z2 := if sw then s.z3 else s.z2
  let z3 := if sw then s.z2 else s.z3
  let A := x2 + z2
  let AA := A ^ 2
  let B := x2 - z2
  let BB := B ^ 2
  let E := AA - BB
  let C := x3 + z3
  let D := x3 - z3
  let DA := D * A
  let CB := C * B
  ⟨AA * BB, E * (AA + A24 * E), (DA + CB) ^ 2, x1 * (DA - CB) ^ 2, kt⟩

/-- The state after the bits 254, 253, ..., 255 - n of `k`. -/
def ladderSt (k : Nat) (x1 : F) : Nat → St
  | 0 => ⟨1, 0, x1, 1, false⟩
  | n + 1 => step x1 (k.testBit (254 - n)) (ladderSt k x1 n)

/-- The ladder: 255 iterations, the final cswap, and `x_2 * z_2^(p-2)`. -/
def ladder (k : Nat) (x1 : F) : F :=
  let s := ladderSt k x1 255
  let x2 := if s.swap then s.x3 else s.x2
  let z2 := if s.swap then s.z3 else s.z2
  x2 * z2 ^ (pp - 2)

/-- decodeScalar25519 as an integer: clear bits 0, 1, 2 and 255, set bit 254. -/
def clamp (k : Nat) : Nat := 2 ^ 254 + k % 2 ^ 254 / 8 * 8

/-- Little-endian bytes as a number. -/
def bytesNat : List UInt8 → Nat
  | [] => 0
  | x :: l => x.toNat + 256 * bytesNat l

def bytesToNat (b : Vector UInt8 32) : Nat := bytesNat b.toList

/-- decodeUCoordinate: mask bit 255, reduce mod p. -/
def decodeU (u : Vector UInt8 32) : F := F.ofNat (bytesToNat u % 2 ^ 255)

/-- encodeUCoordinate: the canonical value, little endian. -/
def encodeU (x : F) : Vector UInt8 32 := Vector.ofFn fun i => UInt8.ofNat (x.val / 256 ^ i.val)

/-- **X25519(k, u)** (RFC 7748 §5). -/
def x25519 (k u : Vector UInt8 32) : Vector UInt8 32 :=
  encodeU (ladder (clamp (bytesToNat k)) (decodeU u))

/-! ### The clamped scalar meets the RFC bit constraints -/

theorem clamp_lt (k : Nat) : clamp k < 2 ^ 255 := by unfold clamp; omega

theorem clamp_bits (k : Nat) :
    (clamp k).testBit 0 = false ∧ (clamp k).testBit 1 = false ∧ (clamp k).testBit 2 = false ∧
    (clamp k).testBit 254 = true ∧ (clamp k).testBit 255 = false := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, clamp, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-! ### The production ladder, over F_p, and why it computes the RFC ladder

`x25519.clvr` keeps `(m, n)` instead of RFC's `(x_3, x_2)` with a lazy swap: it doubles `m` when
the bit differs from the previous one (`pickM = bit != prev`) and never swaps. Its first step (bit
254 = 1) starts from `m = (u : 1)` where RFC has `(4u^2 : 4u)`, so the states agree up to a nonzero
projective factor per point (`Rel`), or, for u = 0, are both degenerate (`Rel0`). -/

/-- The code's ladder state, read as field elements. -/
structure CSt where
  xm : F
  zm : F
  xn : F
  zn : F
  prev : Bool

/-- One iteration of the production loop body (`x25519.clvr`, lines "the step in RFC 7748's
order ..."), over F_p. -/
def cstep (x1 : F) (bit : Bool) (c : CSt) : CSt :=
  let pick := bit != c.prev
  let sm := c.xm + c.zm
  let dm := c.xm - c.zm
  let sn := c.xn + c.zn
  let dn := c.xn - c.zn
  let s := if pick then sm else sn
  let d := if pick then dm else dn
  let ss := s * s
  let dd := d * d
  let pe := ss - dd
  let dmsn := dm * sn
  let dnsm := dn * sm
  ⟨(dmsn + dnsm) * (dmsn + dnsm), (dmsn - dnsm) * (dmsn - dnsm) * x1, ss * dd,
    pe * (dd + F.ofNat 121666 * pe), bit⟩

/-- `feDbl` over F_p: doubling `(x : z)` from `s = x + z`, `d = x - z`. -/
def cdbl (x z : F) : F × F :=
  let s := x + z
  let d := x - z
  let ss := s * s
  let dd := d * d
  let pe := ss - dd
  (ss * dd, pe * (dd + F.ofNat 121666 * pe))

/-- The code's state agrees with RFC's up to nonzero factors (m ~ x_3, n ~ x_2). -/
def Rel (c : CSt) (s : St) : Prop :=
  ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ s.x3 = α * c.xm ∧ s.z3 = α * c.zm ∧ s.x2 = β * c.xn ∧
    s.z2 = β * c.zn ∧ s.swap = c.prev

theorem A24_eq : F.ofNat 121666 = A24 + 1 := by
  apply F.ext; rw [F.val_ofNat, F.val_add, A24, F.val_ofNat, F.val_one]; decide

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have : a * b * (a⁻¹ * b⁻¹) = 1 := by
    have h1 := Lean.Grind.Field.mul_inv_cancel ha
    have h2 := Lean.Grind.Field.mul_inv_cancel hb
    grind
  rw [h] at this; grind

theorem rel_step (x1 : F) (b : Bool) {c : CSt} {s : St} (h : Rel c s) :
    Rel (cstep x1 b c) (step x1 b s) := by
  obtain ⟨α, β, hα, hβ, h1, h2, h3, h4, h5⟩ := h
  have e := A24_eq
  simp only [cstep, step, h5]
  cases b <;> cases hp : c.prev <;> simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false,
    Bool.not_false, Bool.not_true, Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.false_eq_true,
    ite_true, ite_false]
  · -- bit 0, prev 0: double n
    refine ⟨α * α * β * β, β * β * β * β, mul_ne_zero (mul_ne_zero (mul_ne_zero hα hα) hβ) hβ,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hβ hβ) hβ) hβ, ?_, ?_, ?_, ?_, rfl⟩ <;>
      rw [h1, h2, h3, h4] <;> grind
  · -- bit 0, prev 1: double m
    refine ⟨α * α * β * β, α * α * α * α, mul_ne_zero (mul_ne_zero (mul_ne_zero hα hα) hβ) hβ,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hα hα) hα) hα, ?_, ?_, ?_, ?_, rfl⟩ <;>
      rw [h1, h2, h3, h4] <;> grind
  · -- bit 1, prev 0: double m
    refine ⟨α * α * β * β, α * α * α * α, mul_ne_zero (mul_ne_zero (mul_ne_zero hα hα) hβ) hβ,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hα hα) hα) hα, ?_, ?_, ?_, ?_, rfl⟩ <;>
      rw [h1, h2, h3, h4] <;> grind
  · -- bit 1, prev 1: double n
    refine ⟨α * α * β * β, β * β * β * β, mul_ne_zero (mul_ne_zero (mul_ne_zero hα hα) hβ) hβ,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hβ hβ) hβ) hβ, ?_, ?_, ?_, ?_, rfl⟩ <;>
      rw [h1, h2, h3, h4] <;> grind

/-- The degenerate case u = 0 (the point of order 2): every z that matters is 0. -/
def Rel0 (c : CSt) (s : St) : Prop := s.z2 = 0 ∧ s.z3 = 0 ∧ c.zn = 0 ∧ c.xm * c.zm = 0

theorem rel0_step (b : Bool) {c : CSt} {s : St} (h : Rel0 c s) : Rel0 (cstep 0 b c) (step 0 b s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [cstep, step]
  cases b <;> cases c.prev <;> cases s.swap <;>
    simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false, Bool.not_true,
      Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.false_eq_true, ite_true, ite_false] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The code's initial state: `m = (u : 1)`, `n = feDbl(u + 1, u - 1)`, `prev = true`. -/
def cinit (u : F) : CSt := ⟨u, 1, (cdbl u 1).1, (cdbl u 1).2, true⟩

/-- The code over F_p: 251 loop iterations on bits 253..3, select k'P, double three times, and
multiply by `z^(p-2)` (what the inversion computes). -/
def cfinal (k : Nat) (u : F) : F :=
  let c := X25519.foldNat 0 251 (cinit u) (fun i c => cstep u (k.testBit (253 - i)) c)
  let x := if c.prev then c.xm else c.xn
  let z := if c.prev then c.zm else c.zn
  let d1 := cdbl x z
  let d2 := cdbl d1.1 d1.2
  let d3 := cdbl d2.1 d2.2
  d3.1 * d3.2 ^ (pp - 2)

theorem F.mul_pow (a b : F) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  apply F.ext; rw [F.val_mul, F.pow_val, F.pow_val, F.pow_val, F.val_mul, ← Nat.pow_mod, Nat.mul_pow,
    Nat.mul_mod]

theorem rel_init (k : Nat) (u : F) (hu : u ≠ 0) (hk : k.testBit 254 = true) :
    Rel (cinit u) (ladderSt k u 1) := by
  have e := A24_eq
  have h4 : (4 : F) ≠ 0 := by
    intro h; have := congrArg F.val h; revert this; decide
  refine ⟨4 * u, 1, mul_ne_zero h4 hu, by grind, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ladderSt, step, cinit, cdbl, hk, Nat.sub_zero, Bool.false_xor, ite_true] <;> grind

theorem rel0_init (k : Nat) (hk : k.testBit 254 = true) : Rel0 (cinit 0) (ladderSt k 0 1) := by
  have e := A24_eq
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [ladderSt, step, cinit, cdbl, hk, Nat.sub_zero, Bool.false_xor, ite_true] <;> grind

theorem fold_rel (k : Nat) (u : F) : ∀ n, n ≤ 251 → ∀ c s, Rel c s →
    Rel (X25519.foldNat (251 - n) n c (fun i c => cstep u (k.testBit (253 - i)) c))
      (X25519.foldNat (252 - n) n s (fun i s => step u (k.testBit (254 - i)) s))
  | 0, _, c, s, h => h
  | n + 1, hn, c, s, h => by
    rw [X25519.foldNat_succ, X25519.foldNat_succ]
    have e1 : 251 - (n + 1) + 1 = 251 - n := by omega
    have e2 : 252 - (n + 1) + 1 = 252 - n := by omega
    have e3 : 254 - (252 - (n + 1)) = 253 - (251 - (n + 1)) := by omega
    rw [e1, e2, e3]
    exact fold_rel k u n (by omega) _ _ (rel_step u _ h)

theorem ladderSt_add (k : Nat) (u : F) (a : Nat) : ∀ n,
    ladderSt k u (a + n) = X25519.foldNat a n (ladderSt k u a) (fun i s => step u (k.testBit (254 - i)) s)
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, ladderSt, ladderSt_add k u a n, X25519.foldNat_add, X25519.foldNat_succ,
      X25519.foldNat_zero]

/-- The point RFC's state denotes after the pending swap. -/
def selX (s : St) : F := if s.swap then s.x3 else s.x2
def selZ (s : St) : F := if s.swap then s.z3 else s.z2

/-- RFC's step on a zero bit doubles the selected point, exactly as `cdbl` does. -/
theorem sel_step_zero (u : F) (s : St) :
    selX (step u false s) = (cdbl (selX s) (selZ s)).1 ∧
      selZ (step u false s) = (cdbl (selX s) (selZ s)).2 := by
  have e := A24_eq
  cases h : s.swap <;> simp only [selX, selZ, step, cdbl, h, Bool.xor_false, ite_true, ite_false,
    Bool.false_eq_true] <;> constructor <;> grind

theorem cdbl_scale (γ x z : F) : cdbl (γ * x) (γ * z) =
    (γ * γ * γ * γ * (cdbl x z).1, γ * γ * γ * γ * (cdbl x z).2) := by
  simp only [cdbl, Prod.mk.injEq]; constructor <;> grind

theorem ne_zero_pow4 {γ : F} (hγ : γ ≠ 0) : γ * γ * γ * γ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero hγ hγ) hγ) hγ

theorem proj_out (γ X Z : F) (hγ : γ ≠ 0) : (γ * X) * (γ * Z) ^ (pp - 2) = X * Z ^ (pp - 2) := by
  have h := F.pow_pred γ hγ
  have e : pp - 1 = 1 + (pp - 2) := by decide
  rw [e, F.pow_add, F.pow_one] at h
  rw [F.mul_pow]
  generalize γ ^ (pp - 2) = g at *
  generalize Z ^ (pp - 2) = w at *
  grind

/-- Three doublings of `(x : z)`. -/
def cdbl3 (x z : F) : F × F :=
  let d1 := cdbl x z
  let d2 := cdbl d1.1 d1.2
  cdbl d2.1 d2.2

theorem cdbl3_scale (γ x z : F) (hγ : γ ≠ 0) : ∃ δ : F, δ ≠ 0 ∧
    (cdbl3 (γ * x) (γ * z)).1 = δ * (cdbl3 x z).1 ∧ (cdbl3 (γ * x) (γ * z)).2 = δ * (cdbl3 x z).2 := by
  simp only [cdbl3]
  rw [cdbl_scale]; simp only []; rw [cdbl_scale]; simp only []; rw [cdbl_scale]
  exact ⟨_, ne_zero_pow4 (ne_zero_pow4 (ne_zero_pow4 hγ)), rfl, rfl⟩

theorem sel_three (u : F) (s : St) :
    selX (step u false (step u false (step u false s))) = (cdbl3 (selX s) (selZ s)).1 ∧
    selZ (step u false (step u false (step u false s))) = (cdbl3 (selX s) (selZ s)).2 := by
  obtain ⟨a1, b1⟩ := sel_step_zero u s
  obtain ⟨a2, b2⟩ := sel_step_zero u (step u false s)
  obtain ⟨a3, b3⟩ := sel_step_zero u (step u false (step u false s))
  rw [a3, b3, a2, b2, a1, b1]; exact ⟨rfl, rfl⟩

/-- The last three (zero) bits and the final cswap: RFC's output is the code's. -/
theorem rel_final (u : F) (c : CSt) (s : St) (h : Rel c s) :
    selX (step u false (step u false (step u false s))) *
        selZ (step u false (step u false (step u false s))) ^ (pp - 2) =
      (cdbl3 (if c.prev then c.xm else c.xn) (if c.prev then c.zm else c.zn)).1 *
        (cdbl3 (if c.prev then c.xm else c.xn) (if c.prev then c.zm else c.zn)).2 ^ (pp - 2) := by
  obtain ⟨α, β, hα, hβ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨γ, hγ, hx, hz⟩ : ∃ γ : F, γ ≠ 0 ∧ selX s = γ * (if c.prev then c.xm else c.xn) ∧
      selZ s = γ * (if c.prev then c.zm else c.zn) := by
    simp only [selX, selZ, h5]; cases c.prev
    · exact ⟨β, hβ, h3, h4⟩
    · exact ⟨α, hα, h1, h2⟩
  obtain ⟨t1, t2⟩ := sel_three u s
  rw [t1, t2, hx, hz]
  obtain ⟨δ, hδ, e1, e2⟩ := cdbl3_scale γ _ _ hγ
  rw [e1, e2, proj_out _ _ _ hδ]

theorem cdbl_snd_zero {X Z : F} (h : X * Z = 0) : (cdbl X Z).2 = 0 := by
  simp only [cdbl]; grind

theorem cdbl3_snd_zero {X Z : F} (h : X * Z = 0) : (cdbl3 X Z).2 = 0 := by
  have h0 : ∀ X : F, X * 0 = 0 := by intro X; grind
  have z1 : (cdbl X Z).2 = 0 := cdbl_snd_zero h
  have z2 : (cdbl (cdbl X Z).1 (cdbl X Z).2).2 = 0 := cdbl_snd_zero (by rw [z1]; exact h0 _)
  exact cdbl_snd_zero (by rw [z2]; exact h0 _)

theorem rel0_final (c : CSt) (s : St) (h : Rel0 c s) :
    selX (step 0 false (step 0 false (step 0 false s))) *
        selZ (step 0 false (step 0 false (step 0 false s))) ^ (pp - 2) =
      (cdbl3 (if c.prev then c.xm else c.xn) (if c.prev then c.zm else c.zn)).1 *
        (cdbl3 (if c.prev then c.xm else c.xn) (if c.prev then c.zm else c.zn)).2 ^ (pp - 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨t1, t2⟩ := sel_three 0 s
  rw [t1, t2]
  have hz0 : selZ s = 0 := by simp only [selZ]; cases s.swap <;> simp [h1, h2]
  have h0 : ∀ X : F, X * 0 = 0 := by intro X; grind
  have hp : (cdbl3 (selX s) (selZ s)).2 = 0 := by
    rw [hz0]; exact cdbl3_snd_zero (h0 _)
  have hc : (if c.prev then c.xm else c.xn) * (if c.prev then c.zm else c.zn) = 0 := by
    cases c.prev <;> simp only [Bool.false_eq_true, ite_true, ite_false, h3, h4] <;> grind
  have hq : (cdbl3 (if c.prev then c.xm else c.xn) (if c.prev then c.zm else c.zn)).2 = 0 := by
    generalize (if c.prev then c.xm else c.xn) = X at hc ⊢
    generalize (if c.prev then c.zm else c.zn) = Z at hc ⊢
    exact cdbl3_snd_zero hc
  rw [hp, hq, F.zero_pow _ (by decide)]; grind

theorem fold_rel0 (k : Nat) : ∀ n, n ≤ 251 → ∀ c s, Rel0 c s →
    Rel0 (X25519.foldNat (251 - n) n c (fun i c => cstep 0 (k.testBit (253 - i)) c))
      (X25519.foldNat (252 - n) n s (fun i s => step 0 (k.testBit (254 - i)) s))
  | 0, _, c, s, h => h
  | n + 1, hn, c, s, h => by
    rw [X25519.foldNat_succ, X25519.foldNat_succ]
    have e1 : 251 - (n + 1) + 1 = 251 - n := by omega
    have e2 : 252 - (n + 1) + 1 = 252 - n := by omega
    have e3 : 254 - (252 - (n + 1)) = 253 - (251 - (n + 1)) := by omega
    rw [e1, e2, e3]
    exact fold_rel0 k n (by omega) _ _ (rel0_step _ h)

/-- **The production ladder computes RFC 7748's ladder** (over F_p, for every clamped scalar
and every u, including u = 0). -/
theorem cfinal_eq_ladder (k : Nat) (u : F) (h254 : k.testBit 254 = true)
    (h0 : k.testBit 0 = false) (h1 : k.testBit 1 = false) (h2 : k.testBit 2 = false) :
    cfinal k u = ladder k u := by
  have e255 : ladderSt k u 255 =
      step u false (step u false (step u false (ladderSt k u 252))) := by
    show ladderSt k u (252 + 1 + 1 + 1) = _
    rw [ladderSt, ladderSt, ladderSt]
    rw [show 254 - 252 = 2 from rfl, show 254 - (252 + 1) = 1 from rfl,
      show 254 - (252 + 1 + 1) = 0 from rfl, h0, h1, h2]
  have e252 := ladderSt_add k u 1 251
  simp only [ladder, cfinal]
  show _ = selX (ladderSt k u 255) * selZ (ladderSt k u 255) ^ (pp - 2)
  rw [e255, show (252 : Nat) = 1 + 251 from rfl, e252]
  by_cases hu : u = 0
  · subst hu
    have := fold_rel0 k 251 (Nat.le_refl _) _ _ (rel0_init k h254)
    rw [rel0_final _ _ this]; rfl
  · have := fold_rel k u 251 (Nat.le_refl _) _ _ (rel_init k u hu h254)
    rw [rel_final _ _ _ this]; rfl

end X25519Spec

namespace X25519
namespace C25519
open C25519Prime X25519Spec
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Bytes, bits and loops of the model -/

theorem bytesNat_testBit : ∀ (l : List UInt8) (t : Nat),
    (bytesNat l).testBit t = if h : t / 8 < l.length then (l[t / 8]).toNat.testBit (t % 8) else false
  | [], t => by simp [bytesNat]
  | x :: l, t => by
    rw [bytesNat, Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ x.toNat_lt]
    by_cases ht : t < 8
    · simp only [ht, ite_true]
      have : t / 8 = 0 := by omega
      simp [this, Nat.mod_eq_of_lt ht]
    · simp only [ht, ite_false]
      rw [bytesNat_testBit l (t - 8)]
      have e1 : (t - 8) / 8 = t / 8 - 1 := by omega
      have e2 : (t - 8) % 8 = t % 8 := by omega
      have e3 : t / 8 = t / 8 - 1 + 1 := by omega
      simp only [e1, e2, List.length_cons]
      by_cases h : t / 8 - 1 < l.length
      · rw [dif_pos h, dif_pos (by omega)]
        conv => rhs; rw [List.getElem_cons, dif_neg (by omega)]
      · rw [dif_neg h, dif_neg (by omega)]

theorem loopNat_ok {β : Type} (i n : Nat) (b : β) (G : Nat → β → β) :
    loopNat (m := Except Trap) i n b (fun j s => Except.ok (ForInStep.yield (G j s))) =
      Except.ok (foldNat i n b G) := by
  induction n generalizing i b with
  | zero => rfl
  | succ n ih => exact ih (i + 1) (G i b)

theorem or_mul (x y k : Nat) (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  rw [← Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]; omega

theorem loadLe64_toNat (a : Array UInt8) (off : Nat) : (loadLe64 a off).toNat =
    (a.getD off 0).toNat + 2^8 * (a.getD (off+1) 0).toNat + 2^16 * (a.getD (off+2) 0).toNat +
    2^24 * (a.getD (off+3) 0).toNat + 2^32 * (a.getD (off+4) 0).toNat + 2^40 * (a.getD (off+5) 0).toNat +
    2^48 * (a.getD (off+6) 0).toNat + 2^56 * (a.getD (off+7) 0).toNat := by
  simp only [loadLe64, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.add_zero,
    UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  generalize hb0 : (a.getD off 0).toNat = b0
  have lb0 : b0 < 256 := hb0 ▸ UInt8.toNat_lt _
  generalize hb1 : (a.getD (off + 1) 0).toNat = b1
  have lb1 : b1 < 256 := hb1 ▸ UInt8.toNat_lt _
  generalize hb2 : (a.getD (off + 2) 0).toNat = b2
  have lb2 : b2 < 256 := hb2 ▸ UInt8.toNat_lt _
  generalize hb3 : (a.getD (off + 3) 0).toNat = b3
  have lb3 : b3 < 256 := hb3 ▸ UInt8.toNat_lt _
  generalize hb4 : (a.getD (off + 4) 0).toNat = b4
  have lb4 : b4 < 256 := hb4 ▸ UInt8.toNat_lt _
  generalize hb5 : (a.getD (off + 5) 0).toNat = b5
  have lb5 : b5 < 256 := hb5 ▸ UInt8.toNat_lt _
  generalize hb6 : (a.getD (off + 6) 0).toNat = b6
  have lb6 : b6 < 256 := hb6 ▸ UInt8.toNat_lt _
  generalize hb7 : (a.getD (off + 7) 0).toNat = b7
  have lb7 : b7 < 256 := hb7 ▸ UInt8.toNat_lt _
  simp (disch := omega) only [Nat.mod_eq_of_lt, Nat.pow_zero, Nat.mul_one]
  rw [or_mul (b0) b1 8 (by omega)]
  rw [or_mul (b0 + b1 * 2 ^ 8) b2 16 (by omega)]
  rw [or_mul (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16) b3 24 (by omega)]
  rw [or_mul (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24) b4 32 (by omega)]
  rw [or_mul (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32) b5 40 (by omega)]
  rw [or_mul (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + b5 * 2 ^ 40) b6 48 (by omega)]
  rw [or_mul (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + b5 * 2 ^ 40 + b6 * 2 ^ 48) b7 56 (by omega)]
  omega

theorem bytesNat_sum : ∀ (l : List UInt8) (n : Nat), l.length ≤ n →
    bytesNat l = C25519Prime.sumR (fun i => 256 ^ i * (l.getD i 0).toNat) n
  | [], n, _ => by
    simp only [bytesNat, List.getD_nil]
    induction n with
    | zero => rfl
    | succ n ih => simp only [C25519Prime.sumR]; rw [← ih (Nat.zero_le _)]; rfl
  | x :: l, n + 1, h => by
    rw [C25519Prime.sumR_shift, bytesNat, bytesNat_sum l n (by simp at h; omega)]
    simp only [Nat.pow_zero, Nat.one_mul, List.getD_cons_zero, List.getD_cons_succ, Nat.pow_succ]
    rw [← C25519Prime.sumR_mul]
    congr 1; apply C25519Prime.sumR_congr; intro k _; grind

theorem toArray_getD (u : Vector UInt8 32) (i : Nat) : u.toArray.getD i 0 = u.toList.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem bytesToNat_eq (u : Vector UInt8 32) : bytesToNat u = (u.toArray.getD 0 0).toNat + 2^8 * (u.toArray.getD 1 0).toNat + 2^16 * (u.toArray.getD 2 0).toNat + 2^24 * (u.toArray.getD 3 0).toNat + 2^32 * (u.toArray.getD 4 0).toNat + 2^40 * (u.toArray.getD 5 0).toNat + 2^48 * (u.toArray.getD 6 0).toNat + 2^56 * (u.toArray.getD 7 0).toNat + 2^64 * (u.toArray.getD 8 0).toNat + 2^72 * (u.toArray.getD 9 0).toNat + 2^80 * (u.toArray.getD 10 0).toNat + 2^88 * (u.toArray.getD 11 0).toNat + 2^96 * (u.toArray.getD 12 0).toNat + 2^104 * (u.toArray.getD 13 0).toNat + 2^112 * (u.toArray.getD 14 0).toNat + 2^120 * (u.toArray.getD 15 0).toNat + 2^128 * (u.toArray.getD 16 0).toNat + 2^136 * (u.toArray.getD 17 0).toNat + 2^144 * (u.toArray.getD 18 0).toNat + 2^152 * (u.toArray.getD 19 0).toNat + 2^160 * (u.toArray.getD 20 0).toNat + 2^168 * (u.toArray.getD 21 0).toNat + 2^176 * (u.toArray.getD 22 0).toNat + 2^184 * (u.toArray.getD 23 0).toNat + 2^192 * (u.toArray.getD 24 0).toNat + 2^200 * (u.toArray.getD 25 0).toNat + 2^208 * (u.toArray.getD 26 0).toNat + 2^216 * (u.toArray.getD 27 0).toNat + 2^224 * (u.toArray.getD 28 0).toNat + 2^232 * (u.toArray.getD 29 0).toNat + 2^240 * (u.toArray.getD 30 0).toNat + 2^248 * (u.toArray.getD 31 0).toNat := by
  rw [bytesToNat, bytesNat_sum _ 32 (by simp)]
  simp only [C25519Prime.sumR, toArray_getD]
  omega

theorem fe_feFromBytes (u : Vector UInt8 32) : fe (feFromBytes u) = decodeU u := by
  simp only [fe, decodeU, feFromBytes, val4, idxU, Nat.reduceLT, dite_true, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, and_mask63, loadLe64_toNat,
    bytesToNat_eq, Nat.reduceAdd]
  congr 1
  have := (u.toArray.getD 0 0).toNat_lt
  have := (u.toArray.getD 1 0).toNat_lt
  have := (u.toArray.getD 2 0).toNat_lt
  have := (u.toArray.getD 3 0).toNat_lt
  have := (u.toArray.getD 4 0).toNat_lt
  have := (u.toArray.getD 5 0).toNat_lt
  have := (u.toArray.getD 6 0).toNat_lt
  have := (u.toArray.getD 7 0).toNat_lt
  have := (u.toArray.getD 8 0).toNat_lt
  have := (u.toArray.getD 9 0).toNat_lt
  have := (u.toArray.getD 10 0).toNat_lt
  have := (u.toArray.getD 11 0).toNat_lt
  have := (u.toArray.getD 12 0).toNat_lt
  have := (u.toArray.getD 13 0).toNat_lt
  have := (u.toArray.getD 14 0).toNat_lt
  have := (u.toArray.getD 15 0).toNat_lt
  have := (u.toArray.getD 16 0).toNat_lt
  have := (u.toArray.getD 17 0).toNat_lt
  have := (u.toArray.getD 18 0).toNat_lt
  have := (u.toArray.getD 19 0).toNat_lt
  have := (u.toArray.getD 20 0).toNat_lt
  have := (u.toArray.getD 21 0).toNat_lt
  have := (u.toArray.getD 22 0).toNat_lt
  have := (u.toArray.getD 23 0).toNat_lt
  have := (u.toArray.getD 24 0).toNat_lt
  have := (u.toArray.getD 25 0).toNat_lt
  have := (u.toArray.getD 26 0).toNat_lt
  have := (u.toArray.getD 27 0).toNat_lt
  have := (u.toArray.getD 28 0).toNat_lt
  have := (u.toArray.getD 29 0).toNat_lt
  have := (u.toArray.getD 30 0).toNat_lt
  have := (u.toArray.getD 31 0).toNat_lt
  omega

theorem code_bit (k : Vector UInt8 32) (i : Nat) (hi : i < 251) :
    ((idxU k ((253 - UInt32.ofNat i) >>> 3).toNat >>> (253 - UInt32.ofNat i &&& 7).toUInt8 &&& 1) == 1) =
      (bytesToNat k).testBit (253 - i) := by
  have ht : (253 - UInt32.ofNat i).toNat = 253 - i := by
    have hc : (UInt32.ofNat i).toNat = i := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_sub, hc]; simp only [UInt32.reduceToNat]; omega
  have h3 : ((253 - UInt32.ofNat i) >>> 3).toNat = (253 - i) / 8 := by
    rw [UInt32.toNat_shiftRight, ht]; simp [Nat.shiftRight_eq_div_pow]
  have h7 : ((253 - UInt32.ofNat i &&& 7).toUInt8).toNat = (253 - i) % 8 := by
    rw [UInt32.toNat_toUInt8, UInt32.toNat_and, ht]
    simp only [UInt32.reduceToNat]
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [bytesToNat, bytesNat_testBit, h3]
  simp only [Vector.length_toList, show (253 - i) / 8 < 32 by omega, dite_true, idxU]
  rw [Vector.getElem_toList]
  generalize k[(253 - i) / 8] = b
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have e : (b >>> (253 - UInt32.ofNat i &&& 7).toUInt8 &&& 1 == 1) =
      decide ((b >>> (253 - UInt32.ofNat i &&& 7).toUInt8 &&& 1).toNat = 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt8.toNat_inj]; rfl
  rw [e, UInt8.toNat_and, UInt8.toNat_shiftRight, h7]
  simp only [UInt8.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  congr 2; rw [Nat.mod_eq_of_lt (a := (253 - i) % 8) (by omega)]

theorem id_pure' {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem getD_setIfInBounds (a : Array UInt8) (i j : Nat) (v : UInt8) :
    (a.setIfInBounds i v).getD j 0 = if i = j ∧ j < a.size then v else a.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

theorem shr_toUInt8 (x : UInt64) (s : Nat) (hs : s < 64) :
    ((x >>> (UInt64.ofNat s)).toUInt8).toNat = x.toNat / 2 ^ s % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat']
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := s) (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs]

theorem storeLe64_getD (a : Array UInt8) (off j : Nat) (x : UInt64) :
    ((storeLe64 a off x).getD j 0).toNat =
      if off ≤ j ∧ j < off + 8 ∧ j < a.size then x.toNat / 2 ^ (8 * (j - off)) % 256
      else (a.getD j 0).toNat := by
  simp only [storeLe64, getD_setIfInBounds, Array.size_setIfInBounds]
  have e : ∀ s : Nat, s < 64 → ((x >>> (UInt64.ofNat s)).toUInt8).toNat = x.toNat / 2 ^ s % 256 :=
    fun s hs => shr_toUInt8 x s hs
  by_cases hj : off ≤ j ∧ j < off + 8 ∧ j < a.size
  · rw [if_pos hj]
    obtain ⟨h1, h2, h3⟩ := hj
    obtain ⟨d, rfl⟩ : ∃ d, j = off + d := ⟨j - off, by omega⟩
    have hd : d < 8 := by omega
    rw [show off + d - off = d by omega]
    match d, hd with
    | 0, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 0 (by decide)
    | 1, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 8 (by decide)
    | 2, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 16 (by decide)
    | 3, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 24 (by decide)
    | 4, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 32 (by decide)
    | 5, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 40 (by decide)
    | 6, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 48 (by decide)
    | 7, _ => simp (disch := omega) only [if_pos, if_neg, true_and, h3, ite_true]; exact e 56 (by decide)
  · rw [if_neg hj]
    simp (disch := omega) only [if_neg]

theorem toVec_get (arr : Array UInt8) (j : Nat) (hj : j < 32) : (toVec 32 arr)[j] = arr.getD j 0 := by
  simp [toVec, Vector.getElem_ofFn]; rfl

theorem toVec_toArray_getD (arr : Array UInt8) (j : Nat) :
    (toVec 32 arr).toArray.getD j 0 = if j < 32 then arr.getD j 0 else 0 := by
  simp only [toVec, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> simp_all [Array.getD_eq_getD_getElem?] <;> rfl

theorem toVec_size (arr : Array UInt8) : (toVec 32 arr).toArray.size = 32 := by simp [toVec]

theorem toNat_ite (c : Prop) [Decidable c] (x y : UInt8) :
    (if c then x else y).toNat = if c then x.toNat else y.toNat := by split <;> rfl

theorem feToBytes_get (out : Vector UInt8 32) (a : Vector UInt64 4) (j : Nat) (hj : j < 32) :
    ((feToBytes out a)[j]).toNat = val4 (feCanon a) / 256 ^ j % 256 := by
  simp only [feToBytes, Id.run, id_pure', toVec_get _ _ hj, storeLe64_getD, toVec_toArray_getD,
    toVec_size, Vector.size_toArray, idxU, Nat.reduceLT, dite_true, val4, toNat_ite, UInt8.toNat_zero]
  have := (feCanon a)[0].toNat_lt; have := (feCanon a)[1].toNat_lt
  have := (feCanon a)[2].toNat_lt; have := (feCanon a)[3].toNat_lt
  have := fun i => (out.toArray.getD i 0).toNat_lt
  match j, hj with
  | 0, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 1, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 2, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 3, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 4, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 5, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 6, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 7, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 8, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 9, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 10, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 11, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 12, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 13, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 14, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 15, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 16, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 17, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 18, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 19, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 20, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 21, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 22, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 23, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 24, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 25, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 26, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 27, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 28, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 29, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 30, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | 31, _ => simp (disch := omega) only [if_pos, if_neg, true_and, and_true, ite_true, ite_false]; omega
  | n + 32, h => exact absurd h (by omega)

theorem feToBytes_spec (out : Vector UInt8 32) (a : Vector UInt64 4) :
    feToBytes out a = encodeU (fe a) := by
  apply Vector.ext; intro j hj
  apply UInt8.toNat_inj.mp
  rw [feToBytes_get out a j hj, (feCanon_spec a).2, ← fe_val]
  simp only [encodeU, Vector.getElem_ofFn, UInt8.toNat_ofNat]
  rfl

theorem clamp_testBit (K t : Nat) (h3 : 3 ≤ t) (h253 : t ≤ 253) :
    (clamp K).testBit t = K.testBit t := by
  have e : clamp K = 2 ^ 254 * 1 + (K % 2 ^ 254 / 2 ^ 3) * 2 ^ 3 := by unfold clamp; omega
  rw [e, Nat.testBit_two_pow_mul_add _ (by omega), if_pos (by omega), Nat.testBit_mul_two_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 3 + (t - 3) = t by omega,
    Nat.testBit_mod_two_pow]
  simp [show t < 254 by omega, h3]

end C25519
end X25519
