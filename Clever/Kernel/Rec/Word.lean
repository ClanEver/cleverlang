import Clever.Kernel.Rec.Sem
import Clever.Kernel.BV
import Clever.Kernel.Rules

/-!
# Clever.Kernel.Rec.Word — the bridge to the word kernel

A claim over words and Booleans alone (no data, no calls) is a term of the word kernel
(`Clever/Kernel/Term.lean`), and the word kernel's `bv` rule decides it by certificate-checked
bit-blasting (`Clever/Kernel/BV.lean`). `toWord` is the translation; `toWord_correct` proves
that the translated term means the same (a value, or a trap) under an assignment that agrees
with the data kernel's, so a `bv` certificate for the translation proves the claim
(`Clever/Kernel/Rec/Sound.lean`, `valid_bv`).

A `Bool` variable is, as in the word kernel, a 1-bit word compared with 1. `if c then a else
trap` is the word kernel's `assert c a`.
-/

namespace Clever.Kernel.Rec

open Std.Tactic.BVDecide

/-- A word-kernel term of some type. -/
abbrev WTm := Σ t : Clever.Kernel.Ty, Clever.Kernel.Tm t

/-- The word-kernel term of a term over words and Booleans; `none` outside that fragment. -/
def toWord (Γ : List Ty) : Tm → Option WTm
  | .var i =>
    match Γ[i]? with
    | some (.bv w) => some ⟨.bv w, .var i w⟩
    | some .bool => some ⟨.bool, .cmp .eq (.var i 1) (.lit 1 1)⟩
    | _ => none
  | .lit v =>
    match v with
    | .bool b => some ⟨.bool, .blit b⟩
    | .bv w x => some ⟨.bv w, .lit w x.toNat⟩
    | _ => none
  | .trap _ => none
  | .op1 o a =>
    match o, toWord Γ a with
    | .not, some ⟨.bv w, t⟩ => some ⟨.bv w, .not t⟩
    | .bnot, some ⟨.bool, t⟩ => some ⟨.bool, .bnot t⟩
    | .cast v, some ⟨.bv _, t⟩ => some ⟨.bv v, .cast v t⟩
    | .extract lo len, some ⟨.bv _, t⟩ => some ⟨.bv len, .extract lo len t⟩
    | _, _ => none
  | .op2 o a b =>
    match o, toWord Γ a, toWord Γ b with
    | .bin op, some ⟨.bv w, x⟩, some ⟨.bv w', y⟩ =>
      if h : w' = w then some ⟨.bv w, .bin op x (h ▸ y)⟩ else none
    | .cmp op, some ⟨.bv w, x⟩, some ⟨.bv w', y⟩ =>
      if h : w' = w then some ⟨.bool, .cmp op x (h ▸ y)⟩ else none
    | .eq, some ⟨.bv w, x⟩, some ⟨.bv w', y⟩ =>
      if h : w' = w then some ⟨.bool, .cmp .eq x (h ▸ y)⟩ else none
    | .eq, some ⟨.bool, x⟩, some ⟨.bool, y⟩ => some ⟨.bool, .beq x y⟩
    | _, _, _ => none
  | .ite c a b =>
    match toWord Γ c, toWord Γ a with
    | some ⟨.bool, c'⟩, some ⟨t, a'⟩ =>
      match b with
      | .trap _ => some ⟨t, .assert c' a'⟩
      | _ =>
        match toWord Γ b with
        | some ⟨t', b'⟩ => if h : t' = t then some ⟨t, .ite c' a' (h ▸ b')⟩ else none
        | none => none
    | _, _ => none
  | .call .. => none

/-- A word-kernel result as a result of this kernel. -/
def embed : (t : Clever.Kernel.Ty) → Option t.den → Res
  | _, none => .trap
  | .bool, some b => .ok (.bool b)
  | .bv w, some x => .ok (.bv w x)

/-- The two assignments give the variables of `Γ` the same words and Booleans. -/
def Agree (Γ : List Ty) (A : Env) (Aw : Clever.Kernel.Env) : Prop :=
  ∀ i, (∀ w, Γ[i]? = some (.bv w) → ∃ x, A i = .bv w x ∧ Clever.Kernel.read Aw i w = x) ∧
    (Γ[i]? = some .bool → ∃ b, A i = .bool b ∧ Clever.Kernel.read Aw i 1 = BitVec.ofBool b)

theorem ofBool_eq_one (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl

theorem bv_beq (w : Nat) (a b : BitVec w) : (Val.bv w a == Val.bv w b) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp

theorem bool_beq (a b : Bool) : (Val.bool a == Val.bool b) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp

theorem toWord_correct (Γ : List Ty) (c : Nat → Val → Res) (A : Env) (Aw : Clever.Kernel.Env)
    (hA : Agree Γ A Aw) : ∀ (t : Tm) (ty : Clever.Kernel.Ty) (t' : Clever.Kernel.Tm ty),
    toWord Γ t = some ⟨ty, t'⟩ → denWith c A t = embed ty (Clever.Kernel.den Aw t') := by
  intro t
  induction t with
  | var i =>
    intro ty t' h
    simp only [toWord] at h
    split at h
    · rename_i w hw
      cases h
      obtain ⟨x, hx, hr⟩ := (hA i).1 w hw
      simp only [denWith, hx, Clever.Kernel.den, embed]
      simp only [Clever.Kernel.read] at hr
      rw [hr]
    · rename_i hb
      cases h
      obtain ⟨b, hb', hr⟩ := (hA i).2 hb
      simp only [Clever.Kernel.read] at hr
      simp [denWith, hb', Clever.Kernel.den, embed, hr, Clever.Kernel.COp.eval, ofBool_eq_one]
    · cases h
  | lit v =>
    intro ty t' h
    simp only [toWord] at h
    split at h
    · cases h; simp [denWith, Clever.Kernel.den, embed]
    · cases h; simp [denWith, Clever.Kernel.den, embed]
    · cases h
  | trap T => intro ty t' h; simp [toWord] at h
  | op1 o a ih =>
    intro ty t' h
    simp only [toWord] at h
    split at h
    · rename_i w t ha
      cases h
      have := ih _ _ ha
      simp only [denWith, this, Clever.Kernel.den]
      cases Clever.Kernel.den Aw t <;> simp [embed, Res.bind, Op1.eval, Res.ofOption]
    · rename_i t ha
      cases h
      have := ih _ _ ha
      simp only [denWith, this, Clever.Kernel.den]
      cases Clever.Kernel.den Aw t <;> simp [embed, Res.bind, Op1.eval, Res.ofOption]
    · rename_i v w t ha
      cases h
      have := ih _ _ ha
      simp only [denWith, this, Clever.Kernel.den]
      cases Clever.Kernel.den Aw t <;> simp [embed, Res.bind, Op1.eval, Res.ofOption]
    · rename_i lo len w t ha
      cases h
      have := ih _ _ ha
      simp only [denWith, this, Clever.Kernel.den]
      cases Clever.Kernel.den Aw t <;> simp [embed, Res.bind, Op1.eval, Res.ofOption]
    · cases h
  | op2 o a b iha ihb =>
    intro ty t' h
    simp only [toWord] at h
    split at h
    · rename_i op w x w' y ha hb
      split at h
      · rename_i hw
        subst hw
        cases h
        have h1 := iha _ _ ha
        have h2 := ihb _ _ hb
        simp only [denWith, h1, h2, Clever.Kernel.den]
        cases Clever.Kernel.den Aw x <;> cases Clever.Kernel.den Aw y <;>
          simp [embed, Res.bind, Op2.eval, Res.ofOption]
      · cases h
    · rename_i op w x w' y ha hb
      split at h
      · rename_i hw
        subst hw
        cases h
        have h1 := iha _ _ ha
        have h2 := ihb _ _ hb
        simp only [denWith, h1, h2, Clever.Kernel.den]
        cases Clever.Kernel.den Aw x <;> cases Clever.Kernel.den Aw y <;>
          simp [embed, Res.bind, Op2.eval, Res.ofOption]
      · cases h
    · rename_i w x w' y ha hb
      split at h
      · rename_i hw
        subst hw
        cases h
        have h1 := iha _ _ ha
        have h2 := ihb _ _ hb
        simp only [denWith, h1, h2, Clever.Kernel.den]
        cases Clever.Kernel.den Aw x <;> cases Clever.Kernel.den Aw y <;>
          simp [embed, Res.bind, Op2.eval, Res.ofOption, Clever.Kernel.COp.eval, bv_beq]
      · cases h
    · rename_i x y ha hb
      cases h
      have h1 := iha _ _ ha
      have h2 := ihb _ _ hb
      simp only [denWith, h1, h2, Clever.Kernel.den]
      cases Clever.Kernel.den Aw x <;> cases Clever.Kernel.den Aw y <;>
        simp [embed, Res.bind, Op2.eval, Res.ofOption, bool_beq]
    · cases h
  | ite cnd a b ihc iha ihb =>
    intro ty t' h
    simp only [toWord] at h
    split at h
    · rename_i c' t a' hc ha
      have h1 := ihc _ _ hc
      have h2 := iha _ _ ha
      split at h
      · cases h
        simp only [denWith, h1, h2, Clever.Kernel.den]
        cases hd : Clever.Kernel.den Aw c' with
        | none => simp [embed, Res.bind]
        | some x => cases x <;> simp [embed, Res.bind, Res.sel]
      · split at h
        · rename_i t'' b' hb
          split at h
          · rename_i ht
            subst ht
            cases h
            have h3 := ihb _ _ hb
            simp only [denWith, h1, h2, h3, Clever.Kernel.den]
            cases hd : Clever.Kernel.den Aw c' with
            | none => simp [embed, Res.bind]
            | some x => cases x <;> simp [embed, Res.bind, Res.sel]
          · cases h
        · cases h
    · cases h
  | call f a _ => intro ty t' h; simp [toWord] at h

end Clever.Kernel.Rec
