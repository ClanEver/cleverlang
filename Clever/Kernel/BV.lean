import Clever.Kernel.Term

/-!
# Clever.Kernel.BV — the `bv` rule: certificate-checked bit-blasting (SPEC-v3 §9.3 K2)

A law `∀ x̄. claim` over machine words is proved by refuting its negation. The kernel
translates the claim into a formula of Lean's verified bit-blaster (`BVLogicalExpr`):

    goal(claim) = ¬ (ok(claim) ∧ val(claim))

where `ok` says "evaluation does not trap" and `val` is the Boolean value (`Term.lean`). An
untrusted SAT solver (`Clever/Proof/Tactic/BV.lean`) refutes the CNF of `goal(claim)` and
returns an LRAT certificate; the kernel checks it with `Reflect.verifyBVExpr`, which bit-blasts
the formula again and runs Lean's verified LRAT checker. `checkBV_sound` proves that an
accepted certificate makes the law valid. Its proof uses only:

* Lean's own soundness theorem for bit-blasting plus LRAT checking
  (`Std.Tactic.BVDecide.Reflect.unsat_of_verifyBVExpr_eq_true`), and
* `tr_correct` / `okT_correct` below: the translation means what the term means.

The translation is in continuation-passing style so that a word-valued `if` (which the
bit-blaster's word expressions cannot express) is lifted to the Boolean level around the
smallest enclosing predicate: `tr (ite c a b) k = ite (tr c) (tr a k) (tr b k)`. That
duplicates the context `k`, which the bit-blaster's cache and the AIG's structural hashing
share again.
-/

namespace Clever.Kernel

open Std.Tactic.BVDecide

/-- What a term translates to: a formula for a Boolean, and for a word a function from the
continuation (what the context does with the word) to a formula. -/
abbrev Res : Ty → Type
  | .bool => BVLogicalExpr
  | .bv w => (BVExpr w → BVLogicalExpr) → BVLogicalExpr

def BOp.expr : BOp → BVExpr w → BVExpr w → BVExpr w
  | .and, a, b => .bin a .and b
  | .or, a, b => .bin a .or b
  | .xor, a, b => .bin a .xor b
  | .add, a, b => .bin a .add b
  | .sub, a, b => .bin a .add (.bin (.un .not b) .add (.const 1#w))
  | .mul, a, b => .bin a .mul b
  | .udiv, a, b => .bin a .udiv b
  | .urem, a, b => .bin a .umod b
  | .shl, a, b => .shiftLeft a b
  | .lshr, a, b => .shiftRight a b

def COp.expr : COp → BVExpr w → BVExpr w → BVLogicalExpr
  | .eq, a, b => .literal (.bin a .eq b)
  | .ult, a, b => .literal (.bin a .ult b)
  | .ule, a, b => .not (.literal (.bin b .ult a))

def castExpr (v : Nat) (e : BVExpr w) : BVExpr v :=
  if h : w ≤ v then .append (.const (0#(v - w))) e (by omega) else .extract 0 v e

def iteRes : {t : Ty} → BVLogicalExpr → Res t → Res t → Res t
  | .bool, c, a, b => .ite c a b
  | .bv _, c, a, b => fun k => .ite c (a k) (b k)

/-- The value half of the translation. -/
def tr : Tm t → Res t
  | .var i _ => fun k => k (.var i)
  | .lit w n => fun k => k (.const (BitVec.ofNat w n))
  | .blit b => .const b
  | .bin op a b => fun k => tr a (fun x => tr b (fun y => k (op.expr x y)))
  | .not a => fun k => tr a (fun x => k (.un .not x))
  | .cast v a => fun k => tr a (fun x => k (castExpr v x))
  | .extract lo len a => fun k => tr a (fun x => k (.extract lo len x))
  | .cmp op a b => tr a (fun x => tr b (fun y => op.expr x y))
  | .bnot a => .not (tr a)
  | .band a b => .gate .and (tr a) (tr b)
  | .bor a b => .gate .or (tr a) (tr b)
  | .beq a b => .gate .beq (tr a) (tr b)
  | .ite c a b => iteRes (tr c) (tr a) (tr b)
  | .assert _ a => tr a
  | .seq _ b => tr b

def andE (a b : BVLogicalExpr) : BVLogicalExpr := .gate .and a b

/-- The trap half: true iff evaluation does not trap. -/
def okT : Tm t → BVLogicalExpr
  | .var .. | .lit .. | .blit _ => .const true
  | .bin _ a b => andE (okT a) (okT b)
  | .not a => okT a
  | .cast _ a => okT a
  | .extract _ _ a => okT a
  | .cmp _ a b => andE (okT a) (okT b)
  | .bnot a => okT a
  | .band a b => andE (okT a) (.gate .or (.not (tr a)) (okT b))
  | .bor a b => andE (okT a) (.gate .or (tr a) (okT b))
  | .beq a b => andE (okT a) (okT b)
  | .ite c a b => andE (okT c) (.ite (tr c) (okT a) (okT b))
  | .assert c a => andE (okT c) (andE (tr c) (okT a))
  | .seq a b => andE (okT a) (okT b)

/-! ## Correctness of the translation -/

section
variable (A : Env)

/-- A continuation that only looks at the value of the word it is given. -/
def Ext (k : BVExpr w → BVLogicalExpr) : Prop :=
  ∀ e, (k e).eval A = (k (.const (e.eval A))).eval A

/-- What `tr` must satisfy, by the type of the term. -/
def Good : {t : Ty} → Tm t → Prop
  | .bool, x => BVLogicalExpr.eval A (tr x) = val A x
  | .bv _, x => ∀ k, Ext A k → BVLogicalExpr.eval A (tr x k) = (k (.const (val A x))).eval A

theorem BOp.expr_eval (op : BOp) (x y : BVExpr w) :
    (op.expr x y).eval A = op.eval (x.eval A) (y.eval A) := by
  cases op <;> simp [BOp.expr, BOp.eval, BVBinOp.eval, BVUnOp.eval, BitVec.sub_eq_add_neg,
    BitVec.neg_eq_not_add]

theorem COp.expr_eval (op : COp) (x y : BVExpr w) :
    (op.expr x y).eval A = op.eval (x.eval A) (y.eval A) := by
  cases op <;> simp [COp.expr, COp.eval, BVPred.eval, BVBinPred.eval, BitVec.ule_eq_not_ult]

private theorem toNat_rec {a b : Nat} (h : a = b) (x : BitVec b) :
    (h ▸ x : BitVec a).toNat = x.toNat := by subst h; rfl

theorem castExpr_eval (v : Nat) (e : BVExpr w) :
    (castExpr v e).eval A = (e.eval A).setWidth v := by
  unfold castExpr
  split
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    simp only [BVExpr.eval]
    rw [toNat_rec, BitVec.toNat_append, BitVec.toNat_setWidth]
    have hx := (e.eval A).isLt
    have : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i h
    simp only [BVExpr.eval_extract]
    rw [BitVec.setWidth_eq_extractLsb' (by omega)]

theorem ext_comp {k : BVExpr v → BVLogicalExpr} (hk : Ext A k) (f : BVExpr w → BVExpr v)
    (hf : ∀ e, (f e).eval A = (f (.const (e.eval A))).eval A) : Ext A (fun e => k (f e)) := by
  intro e
  simp only
  rw [hk (f e), hk (f (.const _)), hf e]

theorem good : ∀ {t : Ty} (x : Tm t), Good A x := by
  intro t x
  induction x with
  | var i w =>
    intro k hk
    simp only [tr]
    rw [hk]
    simp [val]
  | lit w n => intro k hk; simp [tr, val]
  | blit b => simp [Good, tr, val]
  | bin op a b iha ihb =>
    intro k hk
    simp only [tr]
    have hb : ∀ x, Ext A (fun y => k (op.expr x y)) := fun x =>
      ext_comp A hk _ (fun e => by simp [BOp.expr_eval])
    have h1 : Ext A (fun x => tr b (fun y => k (op.expr x y))) := by
      intro e
      simp only
      rw [ihb _ (hb e), ihb _ (hb _), hk, hk (op.expr (.const _) _)]
      simp [BOp.expr_eval]
    rw [iha _ h1, ihb _ (hb _), hk]
    simp [BOp.expr_eval, val]
  | not a ih =>
    intro k hk
    simp only [tr]
    rw [ih _ (ext_comp A hk _ (fun e => by simp [BVUnOp.eval])), hk]
    simp [val, BVUnOp.eval]
  | cast v a ih =>
    intro k hk
    simp only [tr]
    rw [ih _ (ext_comp A hk _ (fun e => by simp [castExpr_eval])), hk]
    simp [val, castExpr_eval]
  | extract lo len a ih =>
    intro k hk
    simp only [tr]
    rw [ih _ (ext_comp A hk _ (fun e => by simp)), hk]
    simp [val]
  | cmp op a b iha ihb =>
    rename_i w
    show BVLogicalExpr.eval A (tr a (fun x => tr b (fun y => op.expr x y))) = _
    have hb : ∀ x : BVExpr w, Ext A (fun y => op.expr x y) := fun x e => by simp [COp.expr_eval]
    have h1 : Ext A (fun x : BVExpr w => tr b (fun y => op.expr x y)) := by
      intro e
      simp only
      rw [ihb _ (hb e), ihb _ (hb _)]
      simp [COp.expr_eval]
    rw [iha _ h1, ihb _ (hb _)]
    simp [COp.expr_eval, val]
  | bnot a ih =>
    show BVLogicalExpr.eval A (.not (tr a)) = _
    simp only [BVLogicalExpr.eval_not]
    rw [show BVLogicalExpr.eval A (tr a) = val A a from ih]
    rfl
  | band a b iha ihb =>
    show BVLogicalExpr.eval A (.gate .and (tr a) (tr b)) = _
    simp only [BVLogicalExpr.eval_gate]
    rw [show BVLogicalExpr.eval A (tr a) = val A a from iha,
      show BVLogicalExpr.eval A (tr b) = val A b from ihb]
    rfl
  | bor a b iha ihb =>
    show BVLogicalExpr.eval A (.gate .or (tr a) (tr b)) = _
    simp only [BVLogicalExpr.eval_gate]
    rw [show BVLogicalExpr.eval A (tr a) = val A a from iha,
      show BVLogicalExpr.eval A (tr b) = val A b from ihb]
    rfl
  | beq a b iha ihb =>
    show BVLogicalExpr.eval A (.gate .beq (tr a) (tr b)) = _
    simp only [BVLogicalExpr.eval_gate]
    rw [show BVLogicalExpr.eval A (tr a) = val A a from iha,
      show BVLogicalExpr.eval A (tr b) = val A b from ihb]
    rfl
  | ite c a b ihc iha ihb =>
    rename_i ty
    have hc : BVLogicalExpr.eval A (tr c) = val A c := ihc
    cases ty with
    | bool =>
      show BVLogicalExpr.eval A (.ite (tr c) (tr a) (tr b)) = _
      have ha : BVLogicalExpr.eval A (tr a) = val A a := iha
      have hb : BVLogicalExpr.eval A (tr b) = val A b := ihb
      simp only [BVLogicalExpr.eval_ite, hc, ha, hb, val]
      cases val A c <;> rfl
    | bv w =>
      intro k hk
      show BVLogicalExpr.eval A (.ite (tr c) (tr a k) (tr b k)) = _
      simp only [BVLogicalExpr.eval_ite, hc, iha k hk, ihb k hk, val]
      cases val A c <;> rfl
  | assert c a _ iha =>
    rename_i ty _
    cases ty with
    | bool => exact iha
    | bv w => exact iha
  | seq a b _ ihb =>
    rename_i _ ty _
    cases ty with
    | bool => exact ihb
    | bv w => exact ihb

theorem tr_correct (x : Tm .bool) : BVLogicalExpr.eval A (tr x) = val A x := good A x

theorem okT_correct : ∀ {t : Ty} (x : Tm t), (okT x).eval A = ok A x := by
  intro t x
  induction x with
  | var | lit | blit => rfl
  | bin _ a b iha ihb => simp [okT, andE, ok, iha, ihb, Gate.eval]
  | not a ih => simpa [okT, ok] using ih
  | cast _ a ih => simpa [okT, ok] using ih
  | extract _ _ a ih => simpa [okT, ok] using ih
  | cmp _ a b iha ihb => simp [okT, andE, ok, iha, ihb, Gate.eval]
  | bnot a ih => simpa [okT, ok] using ih
  | band a b iha ihb => simp [okT, andE, ok, iha, ihb, Gate.eval, tr_correct]
  | bor a b iha ihb => simp [okT, andE, ok, iha, ihb, Gate.eval, tr_correct]
  | beq a b iha ihb => simp [okT, andE, ok, iha, ihb, Gate.eval]
  | ite c a b ihc iha ihb =>
    simp only [okT, andE, ok, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_ite, ihc, iha, ihb,
      tr_correct, Gate.eval]
    cases val A c <;> rfl
  | assert c a ihc iha =>
    simp only [okT, andE, ok, BVLogicalExpr.eval_gate, ihc, iha, tr_correct, Gate.eval]
    cases ok A c <;> cases val A c <;> rfl
  | seq a b iha ihb => simp [okT, andE, ok, iha, ihb, Gate.eval]

end

/-! ## Normalization: operands of commutative operators in a fixed order

SAT solvers cannot see that `a * b` and `b * a` are the same circuit (multiplier
commutativity is a classic hard instance). Before bit-blasting, the kernel orders the
operands of `& | ^ +% *%` by their rendering, so both become one AIG node. `norm_val` and
`norm_ok` prove this changes neither the value nor whether the term traps. -/

def BOp.comm : BOp → Bool
  | .and | .or | .xor | .add | .mul => true
  | _ => false

def norm : Tm t → Tm t
  | .bin op a b =>
    let a' := norm a
    let b' := norm b
    if op.comm && decide (b'.render < a'.render) then .bin op b' a' else .bin op a' b'
  | .var i w => .var i w
  | .lit w n => .lit w n
  | .blit b => .blit b
  | .not a => .not (norm a)
  | .cast v a => .cast v (norm a)
  | .extract lo len a => .extract lo len (norm a)
  | .cmp op a b => .cmp op (norm a) (norm b)
  | .bnot a => .bnot (norm a)
  | .band a b => .band (norm a) (norm b)
  | .bor a b => .bor (norm a) (norm b)
  | .beq a b => .beq (norm a) (norm b)
  | .ite c a b => .ite (norm c) (norm a) (norm b)
  | .assert c a => .assert (norm c) (norm a)
  | .seq a b => .seq (norm a) (norm b)

theorem BOp.eval_comm (op : BOp) (h : op.comm = true) (x y : BitVec w) :
    op.eval x y = op.eval y x := by
  cases op <;> simp [BOp.comm] at h <;> simp only [BOp.eval]
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y
  · exact BitVec.add_comm x y
  · exact BitVec.mul_comm x y

theorem norm_val_ok (A : Env) : ∀ {t : Ty} (x : Tm t),
    val A (norm x) = val A x ∧ ok A (norm x) = ok A x := by
  intro t x
  induction x with
  | var | lit | blit => exact ⟨rfl, rfl⟩
  | bin op a b iha ihb =>
    simp only [norm]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, ?_⟩
      · simp only [val, iha.1, ihb.1]; exact BOp.eval_comm op h.1 _ _
      · simp only [ok, iha.2, ihb.2]; exact Bool.and_comm _ _
    · exact ⟨by simp only [val, iha.1, ihb.1], by simp only [ok, iha.2, ihb.2]⟩
  | not a ih => exact ⟨by simp only [norm, val, ih.1], by simp only [norm, ok, ih.2]⟩
  | cast v a ih => exact ⟨by simp only [norm, val, ih.1], by simp only [norm, ok, ih.2]⟩
  | extract lo len a ih => exact ⟨by simp only [norm, val, ih.1], by simp only [norm, ok, ih.2]⟩
  | cmp op a b iha ihb =>
    exact ⟨by simp only [norm, val, iha.1, ihb.1], by simp only [norm, ok, iha.2, ihb.2]⟩
  | bnot a ih => exact ⟨by simp only [norm, val, ih.1], by simp only [norm, ok, ih.2]⟩
  | band a b iha ihb =>
    exact ⟨by simp only [norm, val, iha.1, ihb.1], by simp only [norm, ok, iha.1, iha.2, ihb.2]⟩
  | bor a b iha ihb =>
    exact ⟨by simp only [norm, val, iha.1, ihb.1], by simp only [norm, ok, iha.1, iha.2, ihb.2]⟩
  | beq a b iha ihb =>
    exact ⟨by simp only [norm, val, iha.1, ihb.1], by simp only [norm, ok, iha.2, ihb.2]⟩
  | ite c a b ihc iha ihb =>
    exact ⟨by simp only [norm, val, ihc.1, iha.1, ihb.1],
      by simp only [norm, ok, ihc.1, ihc.2, iha.2, ihb.2]⟩
  | assert c a ihc iha =>
    exact ⟨by simp only [norm, val, iha.1], by simp only [norm, ok, ihc.1, ihc.2, iha.2]⟩
  | seq a b iha ihb =>
    exact ⟨by simp only [norm, val, ihb.1], by simp only [norm, ok, iha.2, ihb.2]⟩

/-! ## The rule -/

/-- The formula whose unsatisfiability proves `claim` valid. -/
def goal (claim : Tm .bool) : BVLogicalExpr :=
  let c := norm claim
  .not (andE (okT c) (tr c))

/-- The kernel's check of a `bv` proof: the certificate refutes `goal claim`. -/
def checkBV (claim : Tm .bool) (cert : String) : Bool :=
  Reflect.verifyBVExpr (goal claim) cert

theorem checkBV_sound (claim : Tm .bool) (cert : String) (h : checkBV claim cert = true) :
    Valid claim := by
  have hu := Reflect.unsat_of_verifyBVExpr_eq_true _ _ h
  rw [valid_iff]
  intro A
  have := hu A
  simp only [goal, andE, BVLogicalExpr.eval_not, BVLogicalExpr.eval_gate, Gate.eval,
    okT_correct, tr_correct, (norm_val_ok A claim).1, (norm_val_ok A claim).2] at this
  simpa using this

end Clever.Kernel
