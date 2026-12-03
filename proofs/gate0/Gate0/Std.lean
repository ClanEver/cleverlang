/-
Gate 0, part 2: the "define" step of define / accelerate / represent (docs/VISION.md).

Machine words and byte strings are *defined* in the logic of `Gate0.Core`, from `natRec` and
`listRec` alone; no kernel type is added:

* `nat.add`, `nat.mul`: unary recursion;
* `u64.add`, `u64.mul`: the nat result reduced mod 2^64 (a U64 is a nat below 2^64; its
  operations wrap), the reduction itself a `natRec` loop;
* `bytes.append`, `bytes.length`: list recursion over a `List Nat` whose elements are bytes.

Each definition comes with its closed form (`den_*Body`), proved once here. The accelerated
evaluator (`Gate0.Accel`) must agree with these definitions, and the agreement proofs go
through the closed forms.

This file also defines `Bin`, binary naturals (least significant bit first), with addition and
multiplication proved correct against `Nat`: the "Nat in binary" of the accelerated evaluator.
-/
import Gate0.Core

namespace Gate0

/-! ## Binary naturals -/

/-- A binary natural, least significant bit first. -/
abbrev Bin := List Bool

namespace Bin

def val : Bin → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs

/-- Binary digits of `n`, with fuel `f` (structural, so the kernel can run it). -/
def ofNatAux : Nat → Nat → Bin
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 2 == 1) :: ofNatAux f (n / 2)

def ofNat (n : Nat) : Bin := ofNatAux n n

def inc : Bin → Bin
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: inc bs

/-- Ripple-carry addition. -/
def adc : Bool → Bin → Bin → Bin
  | false, [], y => y
  | true, [], y => inc y
  | false, x, [] => x
  | true, x, [] => inc x
  | c, a :: as, b :: bs =>
    (Bool.xor c (Bool.xor a b)) :: adc ((a && b) || (c && Bool.xor a b)) as bs

def add (x y : Bin) : Bin := adc false x y

/-- Shift-and-add multiplication. -/
def mul : Bin → Bin → Bin
  | [], _ => []
  | a :: as, y => let r := false :: mul as y; if a then add y r else r

def isZero (x : Bin) : Bool := x.all (· == false)

@[simp] theorem val_nil : val [] = 0 := rfl
@[simp] theorem val_cons (b : Bool) (bs : Bin) : val (b :: bs) = b.toNat + 2 * val bs := rfl

theorem val_ofNatAux : ∀ f n, n ≤ f → val (ofNatAux f n) = n
  | 0, n, h => by simp [ofNatAux]; omega
  | f + 1, n, h => by
    simp only [ofNatAux]
    split
    · simp_all
    · simp only [val_cons, val_ofNatAux f (n / 2) (by omega)]
      have : (n % 2 == 1).toNat = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
      omega

theorem val_ofNat (n : Nat) : val (ofNat n) = n := val_ofNatAux n n (Nat.le_refl n)

theorem val_inc (x : Bin) : val (inc x) = val x + 1 := by
  induction x with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [inc, ih] <;> omega

theorem val_adc (c : Bool) (x y : Bin) : val (adc c x y) = c.toNat + val x + val y := by
  induction x generalizing c y with
  | nil => cases c <;> simp [adc, val_inc] <;> omega
  | cons a as ih =>
    cases y with
    | nil => cases c <;> simp [adc, val_inc] <;> omega
    | cons b bs =>
      simp only [adc, val_cons, ih]
      cases c <;> cases a <;> cases b <;> simp <;> omega

theorem val_add (x y : Bin) : val (add x y) = val x + val y := by
  simp [add, val_adc]

theorem val_mul (x y : Bin) : val (mul x y) = val x * val y := by
  induction x with
  | nil => simp [mul]
  | cons a as ih =>
    simp only [mul, val_cons]
    cases a <;> simp [val_add, ih, Nat.add_mul, Nat.mul_assoc]

theorem isZero_iff (x : Bin) : isZero x = true ↔ val x = 0 := by
  induction x with
  | nil => simp [isZero]
  | cons b bs ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, val_cons] at *
    rw [ih]; cases b <;> simp <;> omega

end Bin

/-! ## Term macros (definitions in the logic, built from natRec / listRec) -/

namespace Tm

/-- `x - 1`, truncated. -/
def pred (x : Tm) : Tm := natRec x (lit 0) (var 1)
/-- `a - b`, truncated: `pred` iterated `b` times on `a`. -/
def sub (a b : Tm) : Tm := natRec b a (pred (var 0))
def isZero (x : Tm) : Tm := natRec x tt ff
/-- `a + b`: `succ` iterated `a` times on `b`. -/
def add (a b : Tm) : Tm := natRec a b (succ (var 0))
/-- `a * b`: `+ b` iterated `a` times on `0`. -/
def mul (a b : Tm) : Tm := natRec a (lit 0) (add (var 0) (b.ren (· + 2)))
/-- `x mod M` (for `M > 0`): count `x` steps, wrapping at `M`. -/
def modM (M : Nat) (x : Tm) : Tm :=
  natRec x (lit 0) (ite (isZero (sub (lit M) (succ (var 0)))) (lit 0) (succ (var 0)))
/-- The canonical nat of `x` (a nat stays itself; anything else becomes `0`). -/
def canon (x : Tm) : Tm := natRec x (lit 0) (succ (var 0))

end Tm

section lemmas
variable (F : Fns)

theorem den_pred (x : Tm) (ρ) : den F (Tm.pred x) ρ = .nat ((den F x ρ).toNat - 1) := by
  simp only [Tm.pred, den]
  generalize (den F x ρ).toNat = n
  cases n <;> simp

theorem toNat_den_sub (a b : Tm) (ρ) :
    (den F (Tm.sub a b) ρ).toNat = (den F a ρ).toNat - (den F b ρ).toNat := by
  simp only [Tm.sub, den, den_pred, scons_zero]
  generalize (den F b ρ).toNat = n
  induction n with
  | zero => simp
  | succ n ih => simp only [natIter_succ, Val.toNat_nat, ih]; omega

theorem den_isZero (x : Tm) (ρ) : den F (Tm.isZero x) ρ = .bool ((den F x ρ).toNat == 0) := by
  simp only [Tm.isZero, den]
  generalize (den F x ρ).toNat = n
  cases n <;> simp

theorem toNat_den_add (a b : Tm) (ρ) :
    (den F (Tm.add a b) ρ).toNat = (den F a ρ).toNat + (den F b ρ).toNat := by
  simp only [Tm.add, den, scons_zero]
  generalize (den F a ρ).toNat = n
  induction n with
  | zero => simp
  | succ n ih => simp only [natIter_succ, Val.toNat_nat, ih]; omega

theorem toNat_den_mul (a b : Tm) (ρ) :
    (den F (Tm.mul a b) ρ).toNat = (den F a ρ).toNat * (den F b ρ).toNat := by
  simp only [Tm.mul, den]
  generalize (den F a ρ).toNat = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [natIter_succ, toNat_den_add, den, scons_zero, den_ren]
    simp only [scons_succ, ih, Nat.succ_mul]

theorem den_canon (x : Tm) (ρ) : den F (Tm.canon x) ρ = .nat (den F x ρ).toNat := by
  simp only [Tm.canon, den, scons_zero]
  generalize (den F x ρ).toNat = n
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem mod_step (n M : Nat) (hM : 0 < M) :
    (if M - (n % M + 1) = 0 then 0 else n % M + 1) = (n + 1) % M := by
  have hr := Nat.mod_lt n hM
  have hd := Nat.div_add_mod n M
  generalize n % M = r at hr hd ⊢
  generalize n / M = q at hd
  subst hd
  split
  · have e : r + 1 = M := by omega
    have : M * q + r + 1 = M * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]
  · have : M * q + r + 1 = M * q + (r + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem den_modM (M : Nat) (hM : 0 < M) (x : Tm) (ρ) :
    den F (Tm.modM M x) ρ = .nat ((den F x ρ).toNat % M) := by
  simp only [Tm.modM, den, den_isZero, toNat_den_sub, scons_zero, Val.toNat_nat,
    Val.toBool_bool]
  generalize (den F x ρ).toNat = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [natIter_succ, ih, Val.toNat_nat]
    rw [← mod_step n M hM]
    split <;> simp_all

end lemmas

/-! ## The standard definitions -/

/-- 2^64: U64 values are the nats below it. -/
def W : Nat := 18446744073709551616

theorem W_pos : 0 < W := by decide

-- In a body, `var 1` is the first argument and `var 0` the second (see `env2`).
def natAddBody : Tm := Tm.canon (Tm.add (.var 1) (.var 0))
def natMulBody : Tm := Tm.canon (Tm.mul (.var 1) (.var 0))
def u64AddBody : Tm := Tm.modM W (Tm.add (.var 1) (.var 0))
def u64MulBody : Tm := Tm.modM W (Tm.mul (.var 1) (.var 0))
/-- `a ++ b`, copying `b` too, so the result is always a list. -/
def bytesAppendBody : Tm :=
  .listRec (.var 1) (.listRec (.var 0) (.nil .nat) (.cons (.var 2) (.var 0)))
    (.cons (.var 2) (.var 0))
def bytesLengthBody : Tm := .listRec (.var 1) (.lit 0) (.succ (.var 0))

section closed_forms
variable (F : Fns) (a b : Val)

theorem den_natAddBody : den F natAddBody (env2 a b) = .nat (a.toNat + b.toNat) := by
  simp [natAddBody, den_canon, toNat_den_add, den, env2]

theorem den_natMulBody : den F natMulBody (env2 a b) = .nat (a.toNat * b.toNat) := by
  simp [natMulBody, den_canon, toNat_den_mul, den, env2]

theorem den_u64AddBody : den F u64AddBody (env2 a b) = .nat ((a.toNat + b.toNat) % W) := by
  simp [u64AddBody, den_modM F W W_pos, toNat_den_add, den, env2]

theorem den_u64MulBody : den F u64MulBody (env2 a b) = .nat ((a.toNat * b.toNat) % W) := by
  simp [u64MulBody, den_modM F W W_pos, toNat_den_mul, den, env2]

theorem listIter_cons_copy (z : Val) (l : List Val) :
    listIter z (fun h _ r => Val.list (h :: r.toList)) l =
      if l = [] then z else .list (l ++ z.toList) := by
  induction l with
  | nil => simp
  | cons h t ih => simp [ih]; split <;> simp_all

theorem den_bytesAppendBody :
    den F bytesAppendBody (env2 a b) = .list (a.toList ++ b.toList) := by
  simp only [bytesAppendBody, den, env2, scons_zero, scons_succ]
  rw [listIter_cons_copy, listIter_cons_copy]
  by_cases ha : a.toList = [] <;> by_cases hb : b.toList = [] <;> simp [ha, hb]

theorem den_bytesLengthBody : den F bytesLengthBody (env2 a b) = .nat a.toList.length := by
  simp only [bytesLengthBody, den, env2, scons_zero, scons_succ]
  generalize a.toList = l
  induction l with
  | nil => rfl
  | cons h t ih => simp [ih]

end closed_forms

end Gate0
