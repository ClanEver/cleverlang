import X25519Ladder

/-!
# Curve25519's x-only arithmetic (Layer B, algebra)

The Montgomery curve E : v^2 = u^3 + A u^2 + u, A = 486662, over F_p. With the chord-and-tangent
x-coordinate formulas `addX` and `dblX`:

* `diffadd`: x(P + Q) · x(P − Q) · (x_P − x_Q)^2 = (x_P x_Q − 1)^2 (differential addition);
* `dbl_x`: x(2P) · 4 (x^3 + A x^2 + x) = (x^2 − 1)^2;
* `ladder_add_x`, `ladder_dbl_x`: one RFC 7748 ladder step (`X25519Spec.step`) maps projective
  representatives of x(P2), x(P3) with x(P3 − P2) = x1 to representatives of x(P2 + P3) and
  x(2 P2) — i.e. the ladder step computes (2P, P + Q) on the x-line.
-/

namespace Montgomery
open C25519Prime

def A : F := F.ofNat 486662

def OnCurve (x y : F) : Prop := y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- x(P + Q) for points with distinct x-coordinates (chord). -/
def addX (x1 y1 x2 y2 : F) : F := ((y2 - y1) / (x2 - x1)) ^ 2 - A - x1 - x2

/-- x(2P) for a point with y ≠ 0 (tangent). -/
def dblX (x y : F) : F := ((3 * x ^ 2 + 2 * A * x + 1) / (2 * y)) ^ 2 - A - 2 * x

theorem cancel_right {a b c : F} (h : a * c = b * c) (hc : c ≠ 0) : a = b := by
  have := Lean.Grind.Field.mul_inv_cancel hc
  have : a * c * c⁻¹ = b * c * c⁻¹ := by rw [h]
  grind

theorem div_mul_cancel' {a b : F} (h : b ≠ 0) : a / b * b = a := by
  have := Lean.Grind.Field.mul_inv_cancel h
  rw [Lean.Grind.Field.div_eq_mul_inv]; grind

/-- **Differential addition.** -/
theorem diffadd (x1 y1 x2 y2 : F) (h1 : OnCurve x1 y1) (h2 : OnCurve x2 y2) (hne : x2 - x1 ≠ 0) :
    addX x1 y1 x2 y2 * addX x1 y1 x2 (-y2) * (x1 - x2) ^ 2 = (x1 * x2 - 1) ^ 2 := by
  unfold addX OnCurve at *
  have hl := div_mul_cancel' (a := y2 - y1) hne
  have hm := div_mul_cancel' (a := -y2 - y1) hne
  generalize (y2 - y1) / (x2 - x1) = l at *
  generalize (-y2 - y1) / (x2 - x1) = m at *
  have hL : (l ^ 2 - A - x1 - x2) * (x2 - x1) ^ 2 = (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2 := by
    rw [← hl]; grind
  have hM : (m ^ 2 - A - x1 - x2) * (x2 - x1) ^ 2 = (-y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2 := by
    rw [← hm]; grind
  have poly : ((y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) *
      ((-y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) = (x1 * x2 - 1) ^ 2 * (x2 - x1) ^ 2 := by
    clear hl hm hL hM hne; grind
  have key : (l ^ 2 - A - x1 - x2) * (m ^ 2 - A - x1 - x2) * (x1 - x2) ^ 2 * (x2 - x1) ^ 2 =
      (x1 * x2 - 1) ^ 2 * (x2 - x1) ^ 2 := by
    rw [← poly, ← hL, ← hM]; clear hl hm hL hM poly h1 h2; grind
  have hD : (x2 - x1) ^ 2 ≠ 0 := by
    intro h; apply hne; have := Lean.Grind.Field.mul_inv_cancel hne; clear hl hm hL hM poly key; grind
  exact cancel_right key hD

/-- **Doubling.** -/
theorem dbl_x (x y : F) (h : OnCurve x y) (hy : 2 * y ≠ 0) :
    dblX x y * (4 * (x ^ 3 + A * x ^ 2 + x)) = (x ^ 2 - 1) ^ 2 := by
  unfold dblX OnCurve at *
  have hl := div_mul_cancel' (a := 3 * x ^ 2 + 2 * A * x + 1) hy
  generalize (3 * x ^ 2 + 2 * A * x + 1) / (2 * y) = l at *
  rw [← h]
  have : (l ^ 2 - A - 2 * x) * (4 * y ^ 2) = (l * (2 * y)) ^ 2 - (A + 2 * x) * (4 * y ^ 2) := by
    clear hl h hy; grind
  rw [this, hl, h]; clear hl h hy this; grind

open X25519Spec in
/-- **The ladder step adds on the x-line.** If `(X2 : Z2)` and `(X3 : Z3)` represent the
x-coordinates of points P2, P3 on E (distinct x) and `x1 = x(P2 − P3)`, the RFC 7748 step (with
no pending swap) returns a representative `(x_3 : z_3)` of x(P2 + P3). -/
theorem ladder_add_x (x2 y2 x3 y3 Z2 Z3 : F) (h2 : OnCurve x2 y2) (h3 : OnCurve x3 y3)
    (hne : x3 - x2 ≠ 0) (kt : Bool) (s : St) (hsw : (s.swap ^^ kt) = false)
    (hx2 : s.x2 = x2 * Z2) (hz2 : s.z2 = Z2) (hx3 : s.x3 = x3 * Z3) (hz3 : s.z3 = Z3) :
    (step (addX x2 y2 x3 (-y3)) kt s).x3 =
      addX x2 y2 x3 y3 * (step (addX x2 y2 x3 (-y3)) kt s).z3 := by
  have hd := diffadd x2 y2 x3 y3 h2 h3 hne
  simp only [step, hsw, Bool.false_eq_true, ite_false, hx2, hz2, hx3, hz3]
  generalize addX x2 y2 x3 y3 = a at *
  generalize addX x2 y2 x3 (-y3) = b at *
  clear h2 h3 hne hsw hx2 hz2 hx3 hz3
  grind

open X25519Spec in
/-- **The ladder step doubles on the x-line.** If `(X2 : Z2)` represents x(P2), P2 = (x2, y2) on E
with y2 ≠ 0, the RFC 7748 step (no pending swap) returns a representative `(x_2 : z_2)` of x(2 P2). -/
theorem ladder_dbl_x (x2 y2 Z2 : F) (h2 : OnCurve x2 y2) (hy : 2 * y2 ≠ 0) (x1 : F) (kt : Bool)
    (s : St) (hsw : (s.swap ^^ kt) = false) (hx2 : s.x2 = x2 * Z2) (hz2 : s.z2 = Z2) :
    (step x1 kt s).x2 = dblX x2 y2 * (step x1 kt s).z2 := by
  have hd := dbl_x x2 y2 h2 hy
  have e : A = 4 * A24 + 2 := by
    apply F.ext; simp only [A, A24, F.val_add, F.val_mul, F.val_ofNat]; decide
  simp only [step, hsw, Bool.false_eq_true, ite_false, hx2, hz2]
  generalize dblX x2 y2 = d at *
  rw [e] at hd
  clear h2 hy hsw hx2 hz2 e
  grind

end Montgomery
