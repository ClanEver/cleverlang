import Clever.Kernel.Calculus

/-!
# Clever.Kernel.LeanRoute — K0: the Lean export route as a `Calculus` (SPEC-v3 §9.2, §9.3)

Today's route checks a law by emitting the Lean model, compiling it with Lean (whose kernel
checks the proof) and auditing the axioms with `tools/proof_audit.lean`
(`Clever/Proof/Prove.lean`). That happens outside this process, so as a calculus it can only
read the verdicts: the context is the audit's list of `(law, status)` and `infer` accepts a
proof of a law the audit reported `proven`. It is a `Calculus` and not a `LawfulCalculus`:
neither soundness nor consistency can be proved here about a checker that runs elsewhere, and
its status in the trust report stays `trusted (Lean kernel)`.
-/

namespace Clever.Kernel

/-- A law of the Lean model: its Clever name and the Lean statement (`def L.stmt`). -/
structure LeanLaw where
  name : String
  stmt : String
  deriving BEq, Repr

inductive LTerm where
  | stmt (l : LeanLaw)
  | proof (l : LeanLaw)
  deriving BEq, Repr

instance leanRoute : Calculus where
  Term := LTerm
  Ctx := List (String × String)
  empty := []
  falseTy := .stmt ⟨"False", "False"⟩
  Axioms _ := True
  Typing Γ t T := ∃ l, t = .proof l ∧ T = .stmt l ∧ (l.name, "proven") ∈ Γ
  infer Γ t := match t with
    | .proof l => if Γ.contains (l.name, "proven") then .ok (.stmt l)
      else .error ⟨s!"Lean did not prove {l.name}"⟩
    | .stmt _ => .error ⟨"a statement is not a proof"⟩
  defEq _ a b := a == b

end Clever.Kernel
