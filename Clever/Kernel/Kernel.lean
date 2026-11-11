import Clever.Kernel.Calculus
import Clever.Kernel.BV

/-!
# Clever.Kernel.Kernel — Clever's kernel as a `LawfulCalculus` (SPEC-v3 §9.2, §9.6)

Terms of the calculus are laws (`KTerm.law claim`: "for every assignment, `claim` evaluates
to `true` without trapping") and proofs (`KTerm.proof claim p`). The declarative rules are
`Derives`; the executable kernel is `infer`. Both are small:

* rule `bv`: a certificate `cert` with `checkBV claim cert = true` (Lean's verified
  bit-blaster and LRAT checker refute the negated claim, `Clever/Kernel/BV.lean`) derives the
  law `claim`.

Consistency is the semantic argument of Gate 0 (`docs/GATE0.md`, "Consistency"): every rule
is valid in the set model (`derives_valid`), and the false law does not hold in it. The
kernel admits **no axioms** (`Axioms Γ := Γ = []`): function extensionality and the
`extern.*` axioms of §4.7 are not needed by a first-order logic of words and are not
admitted. `#print axioms` of `sound` and `consistent` lists only `propext`,
`Classical.choice` and `Quot.sound` (checked by `tests/kernel/run.sh`).
-/

namespace Clever.Kernel

/-- Proof objects. -/
inductive Proof where
  /-- An LRAT refutation of `goal claim` (the negated claim, bit-blasted). -/
  | bv (cert : String)
  deriving Repr, Inhabited

/-- Terms of the calculus. -/
inductive KTerm where
  | law (claim : Tm .bool)
  | proof (claim : Tm .bool) (p : Proof)
  deriving Repr

/-- The declarative rules. -/
inductive Derives : List (Tm .bool) → KTerm → KTerm → Prop where
  | bv (Γ : List (Tm .bool)) (claim : Tm .bool) (cert : String) :
      checkBV claim cert = true → Derives Γ (.proof claim (.bv cert)) (.law claim)

/-- The kernel. -/
def infer (_Γ : List (Tm .bool)) : KTerm → Except KErr KTerm
  | .law _ => .error ⟨"a law is a statement, not a proof"⟩
  | .proof claim (.bv cert) =>
    if checkBV claim cert then .ok (.law claim)
    else .error ⟨"the bv certificate does not refute the negated claim"⟩

def KTerm.render : KTerm → String
  | .law c => "law " ++ c.render
  | .proof c (.bv _) => "bv proof of " ++ c.render

theorem infer_sound (Γ : List (Tm .bool)) (t T : KTerm) (h : infer Γ t = .ok T) :
    Derives Γ t T := by
  cases t with
  | law c => simp [infer] at h
  | proof c p =>
    cases p with
    | bv cert =>
      simp only [infer] at h
      split at h
      · cases h; exact Derives.bv Γ c cert (by assumption)
      · cases h

/-- Every derived law holds in the model. -/
theorem derives_valid {Γ : List (Tm .bool)} {t : KTerm} {c : Tm .bool}
    (h : Derives Γ t (.law c)) : Valid c := by
  cases h with
  | bv _ cert hc => exact checkBV_sound c cert hc

/-- An assignment exists (so a valid law is true somewhere). -/
def someEnv : Env := .leaf ⟨0#0⟩

theorem consistent_kernel (Γ : List (Tm .bool)) :
    ¬ ∃ t, Derives Γ t (.law (.blit false)) := by
  intro ⟨t, h⟩
  have := derives_valid h someEnv
  simp [den] at this

/-- Clever's kernel. -/
instance kernel : LawfulCalculus where
  Term := KTerm
  Ctx := List (Tm .bool)
  empty := []
  falseTy := .law (.blit false)
  Axioms Γ := Γ = []
  Typing := Derives
  infer := infer
  defEq _ a b := a.render == b.render
  sound := infer_sound
  consistent Γ _ := consistent_kernel Γ

/-- Check a law's proof with the kernel: `true` iff `infer` derives exactly that law. -/
def checkLaw (claim : Tm .bool) (p : Proof) : Except String Unit :=
  match infer [] (.proof claim p) with
  | .ok (.law c) => if c.render == claim.render then .ok () else .error "kernel derived another law"
  | .ok _ => .error "kernel returned a proof"
  | .error e => .error e.msg

/-- What `checkLaw` accepting means: the law is valid. -/
theorem checkLaw_sound (claim : Tm .bool) (p : Proof) (h : checkLaw claim p = .ok ()) :
    Valid claim := by
  unfold checkLaw at h
  split at h
  · rename_i c hi
    split at h
    · cases p with
      | bv cert =>
        simp only [infer] at hi
        split at hi
        · cases hi; exact checkBV_sound claim cert (by assumption)
        · cases hi
    · cases h
  · cases h
  · cases h

end Clever.Kernel
