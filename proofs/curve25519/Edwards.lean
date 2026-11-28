import Ed25519Field

/-!
# Layer C: the twisted Edwards group law of `lib/crypto/ed25519.clvr`

Ed25519's curve is −x² + y² = 1 + d x² y² over F_p, d = −121665/121666. A point in extended
coordinates is (X : Y : Z : T) with x = X/Z, y = Y/Z and XY = ZT.

* `ED_D_eq`, `ED_2D_eq`: the constants of the source are d and 2d (d · 121666 = −121665).
* `edAddCompleteSecret_fe`: the production complete addition computes, over F_p, the unified
  formulas of Hisil–Wong–Carter–Dawson (A = (Y1−X1)(Y2−X2), …, X3 = EF, Y3 = GH, Z3 = FG,
  T3 = EH), for every input whose limbs are below 2^52 (all its outputs are again such inputs).
* `hwcd_xyzt`: the result satisfies X3·Y3 = Z3·T3;
  `hwcd_affine`: x3 = (x1 y2 + y1 x2)/(1 + d x1 x2 y1 y2), y3 = (y1 y2 + x1 x2)/(1 − d x1 x2 y1 y2)
  — the affine Edwards addition law — whenever the inputs are valid extended points and the
  denominators do not vanish; `d_nonsquare` and `complete` show they never vanish on the curve.
-/

namespace Ed25519
namespace E25519
open C25519Prime

set_option maxRecDepth 100000

/-- d = −121665/121666. -/
def dE : F := fe5 ED_D

theorem ED_D_eq : dE * F.ofNat 121666 = -F.ofNat 121665 := by
  apply F.ext; decide

theorem ED_2D_eq : fe5 ED_2D = dE + dE := by
  apply F.ext; decide

theorem ED_2D_lim : Lim 52 ED_2D := by simp only [Lim, ED_2D]; decide

/-- A point in extended coordinates over F_p. -/
structure EP where
  X : F
  Y : F
  Z : F
  T : F

/-- The unified addition of Hisil–Wong–Carter–Dawson for a = −1 with k = 2d. -/
def hwcd (k : F) (P Q : EP) : EP :=
  let A := (P.Y - P.X) * (Q.Y - Q.X)
  let B := (P.Y + P.X) * (Q.Y + Q.X)
  let C := P.T * k * Q.T
  let D := (P.Z + P.Z) * Q.Z
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  ⟨E * F, G * H, F * G, E * H⟩

def toEP (p : P3Secret) : EP := ⟨fe5 p.x, fe5 p.y, fe5 p.z, fe5 p.t⟩

def LimP (p : P3Secret) : Prop := Lim 52 p.x ∧ Lim 52 p.y ∧ Lim 52 p.z ∧ Lim 52 p.t

theorem mulL {a b : Vector UInt64 5} (ha : Lim 54 a) (hb : Lim 54 b) :
    fe5 (feMul a b) = fe5 a * fe5 b ∧ Lim 52 (feMul a b) :=
  ⟨fe5_feMul ha hb, (feMul_spec a b ha hb).2⟩

theorem subL {a b : Vector UInt64 5} (ha : Lim 52 a) (hb : Lim 52 b) :
    fe5 (feSub a b) = fe5 a - fe5 b ∧ Lim 52 (feSub a b) :=
  ⟨fe5_feSub (ha.mono (by decide)) (hb.mono (by decide)),
    (feSub_spec a b (ha.mono (by decide)) (hb.mono (by decide))).2⟩

theorem addL {a b : Vector UInt64 5} (ha : Lim 52 a) (hb : Lim 52 b) :
    fe5 (feAdd a b) = fe5 a + fe5 b ∧ Lim 53 (feAdd a b) :=
  ⟨fe5_feAdd (by decide) ha hb, (feAdd_spec 52 (by decide) a b ha hb).2⟩

/-- **The production complete addition is HWCD over F_p** (and keeps limbs below 2^52). -/
theorem edAddCompleteSecret_fe (p q : P3Secret) (hp : LimP p) (hq : LimP q) :
    toEP (edAddCompleteSecret p q) = hwcd (fe5 ED_2D) (toEP p) (toEP q) ∧
      LimP (edAddCompleteSecret p q) := by
  obtain ⟨px, py, pz, pt⟩ := hp
  obtain ⟨qx, qy, qz, qt⟩ := hq
  simp only [edAddCompleteSecret, feMulSecret_eq, feSubSecret_eq, feAddSecret_eq]
  have s1 := subL py px
  have s2 := subL qy qx
  have hA := mulL (s1.2.mono (by decide)) (s2.2.mono (by decide))
  have a1 := addL py px
  have a2 := addL qy qx
  have hB := mulL (a1.2.mono (by decide)) (a2.2.mono (by decide))
  have c1 := mulL (pt.mono (by decide)) (ED_2D_lim.mono (by decide))
  have hC := mulL (c1.2.mono (by decide)) (qt.mono (by decide))
  have d1 := addL pz pz
  have hD := mulL (d1.2.mono (by decide)) (qz.mono (by decide))
  have hE := subL hB.2 hA.2
  have hF := subL hD.2 hC.2
  have hG := addL hD.2 hC.2
  have hH := addL hB.2 hA.2
  have o1 := mulL (hE.2.mono (by decide)) (hF.2.mono (by decide))
  have o2 := mulL (hG.2.mono (by decide)) (hH.2.mono (by decide))
  have o3 := mulL (hF.2.mono (by decide)) (hG.2.mono (by decide))
  have o4 := mulL (hE.2.mono (by decide)) (hH.2.mono (by decide))
  refine ⟨?_, o1.2, o2.2, o3.2, o4.2⟩
  simp only [toEP, hwcd, o1.1, o2.1, o3.1, o4.1, hE.1, hF.1, hG.1, hH.1, hA.1, hB.1, hC.1, hD.1,
    s1.1, s2.1, a1.1, a2.1, c1.1, d1.1]

/-! ## The group law, algebraically -/

theorem hwcd_xyzt (k : F) (P Q : EP) : (hwcd k P Q).X * (hwcd k P Q).Y = (hwcd k P Q).Z * (hwcd k P Q).T := by
  simp only [hwcd]; grind

theorem div_mul_cancel5 {a b : F} (h : b ≠ 0) : a / b * b = a := by
  have := Lean.Grind.Field.mul_inv_cancel h
  rw [Lean.Grind.Field.div_eq_mul_inv]; grind

theorem cancel_left5 {a b c : F} (h : c * a = c * b) (hc : c ≠ 0) : a = b := by
  have := Lean.Grind.Field.mul_inv_cancel hc
  have : c⁻¹ * (c * a) = c⁻¹ * (c * b) := by rw [h]
  grind

/-- A valid extended point: Z ≠ 0 and XY = ZT; its affine coordinates are X/Z, Y/Z. -/
theorem ext_affine (P : EP) (hZ : P.Z ≠ 0) (hT : P.X * P.Y = P.Z * P.T) :
    P.X = P.X / P.Z * P.Z ∧ P.Y = P.Y / P.Z * P.Z ∧ P.T = P.X / P.Z * (P.Y / P.Z) * P.Z := by
  have h1 := div_mul_cancel5 (a := P.X) hZ
  have h2 := div_mul_cancel5 (a := P.Y) hZ
  refine ⟨h1.symm, h2.symm, ?_⟩
  apply cancel_left5 _ hZ
  rw [← hT]
  generalize P.X / P.Z = x at h1
  generalize P.Y / P.Z = y at h2
  rw [← h1, ← h2]; grind

/-- **HWCD is the affine Edwards addition law.** For valid extended points (Z ≠ 0, XY = ZT) with
affine coordinates (x1, y1), (x2, y2), the result R satisfies
  R.X · (1 + d x1 x2 y1 y2) = R.Z · (x1 y2 + y1 x2),
  R.Y · (1 − d x1 x2 y1 y2) = R.Z · (y1 y2 + x1 x2),
  R.Z = 4 (Z1 Z2)^2 (1 + d x1 x2 y1 y2)(1 − d x1 x2 y1 y2),
so when the denominators are nonzero (`complete`), R is valid and R.X/R.Z, R.Y/R.Z are
(x1 y2 + y1 x2)/(1 + d x1x2y1y2) and (y1 y2 + x1 x2)/(1 − d x1x2y1y2). -/
theorem hwcd_affine (P Q : EP) (hZ1 : P.Z ≠ 0) (hZ2 : Q.Z ≠ 0) (hT1 : P.X * P.Y = P.Z * P.T)
    (hT2 : Q.X * Q.Y = Q.Z * Q.T) :
    let x1 := P.X / P.Z
    let y1 := P.Y / P.Z
    let x2 := Q.X / Q.Z
    let y2 := Q.Y / Q.Z
    let R := hwcd (dE + dE) P Q
    R.X * (1 + dE * x1 * x2 * y1 * y2) = R.Z * (x1 * y2 + y1 * x2) ∧
    R.Y * (1 - dE * x1 * x2 * y1 * y2) = R.Z * (y1 * y2 + x1 * x2) ∧
    R.Z = 4 * (P.Z * Q.Z) ^ 2 * (1 + dE * x1 * x2 * y1 * y2) * (1 - dE * x1 * x2 * y1 * y2) := by
  intro x1 y1 x2 y2 R
  obtain ⟨e1, e2, e3⟩ := ext_affine P hZ1 hT1
  obtain ⟨f1, f2, f3⟩ := ext_affine Q hZ2 hT2
  simp only [R, hwcd]
  rcases P with ⟨X1, Y1, Z1, T1⟩
  rcases Q with ⟨X2, Y2, Z2, T2⟩
  simp only [] at *
  generalize X1 / Z1 = a1 at *
  generalize Y1 / Z1 = b1 at *
  generalize X2 / Z2 = a2 at *
  generalize Y2 / Z2 = b2 at *
  subst e1 e2 e3 f1 f2 f3
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## Completeness: d is not a square, so the denominators never vanish -/

/-- √−1 (the source's `SQRT_M1`). -/
def iE : F := fe5 SQRT_M1

theorem iE_sq : iE * iE = -1 := by apply F.ext; decide

theorem dE_ne_zero : dE ≠ 0 := by intro h; have := congrArg F.val h; revert this; decide

/-- Euler's criterion for d: d^((p-1)/2) = −1, by kernel evaluation of `powMod`. -/
theorem dE_euler : dE ^ ((pp - 1) / 2) = -1 := by
  apply F.ext
  rw [F.pow_val, ← powMod_eq]
  decide +kernel

/-- **d is not a square in F_p.** -/
theorem d_nonsquare (s : F) : s * s ≠ dE := by
  intro h
  have hs : s ≠ 0 := by intro h0; subst h0; apply dE_ne_zero; rw [← h]; grind
  have h1 := F.pow_pred s hs
  have : dE ^ ((pp - 1) / 2) = s ^ (pp - 1) := by
    rw [← h, ← F_pow_two, ← F.pow_mul]; congr 1
  rw [dE_euler, h1] at this
  have := congrArg F.val this; revert this; decide

/-- The key identity of Bernstein–Birkner–Joye–Lange–Peters: if ε = d x1 x2 y1 y2 has ε² = 1, then
(j x1 + y1)² = d (x1 y1 (j x2 + ε y2))² for both square roots j of −1. -/
theorem bbjlp (x1 y1 x2 y2 j ε : F) (h1 : -x1^2 + y1^2 = 1 + dE*x1^2*y1^2)
    (h2 : -x2^2 + y2^2 = 1 + dE*x2^2*y2^2) (hε : ε = dE * x1 * x2 * y1 * y2) (hε2 : ε * ε = 1)
    (hj : j * j = -1) :
    (j * x1 + y1) * (j * x1 + y1) = dE * ((x1 * y1 * (j * x2 + ε * y2)) * (x1 * y1 * (j * x2 + ε * y2))) := by
  subst hε; grind

theorem sq_div {a w : F} (hw : w ≠ 0) (h : a * a = dE * (w * w)) : (a / w) * (a / w) = dE := by
  have := Lean.Grind.Field.mul_inv_cancel hw
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have : a * w⁻¹ * (a * w⁻¹) = a * a * (w⁻¹ * w⁻¹) := by grind
  rw [this, h]; grind

/-- **Completeness.** For any two points on −x² + y² = 1 + d x² y², 1 ± d x1 x2 y1 y2 ≠ 0. -/
theorem complete (x1 y1 x2 y2 : F) (h1 : -x1^2 + y1^2 = 1 + dE*x1^2*y1^2)
    (h2 : -x2^2 + y2^2 = 1 + dE*x2^2*y2^2) :
    1 + dE * x1 * x2 * y1 * y2 ≠ 0 ∧ 1 - dE * x1 * x2 * y1 * y2 ≠ 0 := by
  have main : ∀ ε : F, ε = dE * x1 * x2 * y1 * y2 → ε * ε = 1 → False := by
    intro ε hε hε2
    have hx1 : x1 * y1 ≠ 0 := by intro h; subst hε; grind
    have hy2 : y2 ≠ 0 := by intro h; subst hε; grind
    have hεz : ε ≠ 0 := by intro h; subst h; grind
    have k1 := bbjlp x1 y1 x2 y2 iE ε h1 h2 hε hε2 iE_sq
    have k2 := bbjlp x1 y1 x2 y2 (-iE) ε h1 h2 hε hε2 (by have := iE_sq; clear k1 h1 h2 hε hε2 hx1 hy2 hεz; grind)
    have w1 : x1 * y1 * (iE * x2 + ε * y2) = 0 := by
      by_cases hw : x1 * y1 * (iE * x2 + ε * y2) = 0
      · exact hw
      · exact absurd (sq_div hw k1) (d_nonsquare _)
    have w2 : x1 * y1 * (-iE * x2 + ε * y2) = 0 := by
      by_cases hw : x1 * y1 * (-iE * x2 + ε * y2) = 0
      · exact hw
      · exact absurd (sq_div hw k2) (d_nonsquare _)
    have := Lean.Grind.Field.mul_inv_cancel hx1
    have := Lean.Grind.Field.mul_inv_cancel hεz
    have : (2 : F) ≠ 0 := by intro h; have := congrArg F.val h; revert this; decide
    have := Lean.Grind.Field.mul_inv_cancel this
    apply hy2
    grind
  constructor
  · intro h; exact main (dE * x1 * x2 * y1 * y2) rfl (by grind)
  · intro h; exact main (dE * x1 * x2 * y1 * y2) rfl (by grind)

/-- The polynomial form of closure. -/
theorem closure_poly (x1 y1 x2 y2 : F) (h1 : -x1^2 + y1^2 = 1 + dE*x1^2*y1^2)
    (h2 : -x2^2 + y2^2 = 1 + dE*x2^2*y2^2) :
    let e := dE * x1 * x2 * y1 * y2
    let N1 := x1 * y2 + y1 * x2
    let N2 := y1 * y2 + x1 * x2
    N2^2 * (1 + e)^2 = (1 + e)^2 * (1 - e)^2 + dE * N1^2 * N2^2 + N1^2 * (1 - e)^2 := by
  intro e N1 N2
  simp only [e, N1, N2]
  grind

/-- On the curve −x² + y² = 1 + d x² y². -/
def OnCurveE (x y : F) : Prop := -x^2 + y^2 = 1 + dE * x^2 * y^2

/-- A valid extended point on the curve. -/
def ValidE (P : EP) : Prop := P.Z ≠ 0 ∧ P.X * P.Y = P.Z * P.T ∧ OnCurveE (P.X / P.Z) (P.Y / P.Z)

/-- The affine Edwards addition law. -/
def eadd (x1 y1 x2 y2 : F) : F × F :=
  ((x1 * y2 + y1 * x2) / (1 + dE * x1 * x2 * y1 * y2), (y1 * y2 + x1 * x2) / (1 - dE * x1 * x2 * y1 * y2))

theorem div_of_mul {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = b * c) : a / b = c / d := by
  have h1 := Lean.Grind.Field.mul_inv_cancel hb
  have h2 := Lean.Grind.Field.mul_inv_cancel hd
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  have : a * b⁻¹ = a * d * (b⁻¹ * d⁻¹) := by grind
  rw [this, h]; grind

theorem mul_ne_zero5 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 := Lean.Grind.Field.mul_inv_cancel ha
  have h2 := Lean.Grind.Field.mul_inv_cancel hb
  have : a * b * (a⁻¹ * b⁻¹) = 1 := by grind
  rw [h] at this; grind

/-- **Closure**: the Edwards sum of two curve points is on the curve. -/
theorem eadd_on_curve (x1 y1 x2 y2 : F) (h1 : OnCurveE x1 y1) (h2 : OnCurveE x2 y2) :
    OnCurveE (eadd x1 y1 x2 y2).1 (eadd x1 y1 x2 y2).2 := by
  obtain ⟨d1, d2⟩ := complete x1 y1 x2 y2 h1 h2
  have cp := closure_poly x1 y1 x2 y2 h1 h2
  simp only [OnCurveE, eadd] at *
  generalize dE * x1 * x2 * y1 * y2 = e at *
  generalize x1 * y2 + y1 * x2 = N1 at *
  generalize y1 * y2 + x1 * x2 = N2 at *
  have i1 := Lean.Grind.Field.mul_inv_cancel d1
  have i2 := Lean.Grind.Field.mul_inv_cancel d2
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  clear h1 h2
  grind

/-- **The production complete addition implements the Edwards group law.** For inputs that are
valid extended points on the curve with limbs below 2^52, `edAddCompleteSecret p q` again has
limbs below 2^52, is a valid extended point on the curve, and its affine point is the Edwards sum
of the inputs' affine points. -/
theorem edAddCompleteSecret_group_law (p q : P3Secret) (hp : LimP p) (hq : LimP q)
    (vp : ValidE (toEP p)) (vq : ValidE (toEP q)) :
    let r := edAddCompleteSecret p q
    LimP r ∧ ValidE (toEP r) ∧
      ((toEP r).X / (toEP r).Z, (toEP r).Y / (toEP r).Z) =
        eadd ((toEP p).X / (toEP p).Z) ((toEP p).Y / (toEP p).Z)
          ((toEP q).X / (toEP q).Z) ((toEP q).Y / (toEP q).Z) := by
  intro r
  obtain ⟨he, hl⟩ := edAddCompleteSecret_fe p q hp hq
  refine ⟨hl, ?_⟩
  simp only [r, he, ED_2D_eq]
  generalize toEP p = P at *
  generalize toEP q = Q at *
  obtain ⟨hZ1, hT1, hc1⟩ := vp
  obtain ⟨hZ2, hT2, hc2⟩ := vq
  obtain ⟨d1, d2⟩ := complete _ _ _ _ hc1 hc2
  obtain ⟨a1, a2, a3⟩ := hwcd_affine P Q hZ1 hZ2 hT1 hT2
  have h4 : (4 : F) ≠ 0 := by intro h; have := congrArg F.val h; revert this; decide
  have hZ : (hwcd (dE + dE) P Q).Z ≠ 0 := by
    rw [a3]
    exact mul_ne_zero5 (mul_ne_zero5 (mul_ne_zero5 h4 (by
      rw [F_pow_two]; exact mul_ne_zero5 (mul_ne_zero5 hZ1 hZ2) (mul_ne_zero5 hZ1 hZ2))) d1) d2
  have ex : (hwcd (dE + dE) P Q).X / (hwcd (dE + dE) P Q).Z =
      (eadd (P.X / P.Z) (P.Y / P.Z) (Q.X / Q.Z) (Q.Y / Q.Z)).1 := div_of_mul hZ d1 a1
  have ey : (hwcd (dE + dE) P Q).Y / (hwcd (dE + dE) P Q).Z =
      (eadd (P.X / P.Z) (P.Y / P.Z) (Q.X / Q.Z) (Q.Y / Q.Z)).2 := div_of_mul hZ d2 a2
  refine ⟨⟨hZ, hwcd_xyzt _ P Q, ?_⟩, ?_⟩
  · rw [ex, ey]; exact eadd_on_curve _ _ _ _ hc1 hc2
  · rw [ex, ey]

end E25519
end Ed25519
