/-!
# Clever.Kernel.Script — the text after `proof by` (SPEC-v3 §9.3 K2)

A `proof by` text is a **Clever proof** unless it starts with `lean:`, which keeps the
export route (the rest is Lean tactic text, checked against the Lean model).

The Clever proof language has one tactic so far:

* `bv` — certificate-checked bit-blasting: an external SAT solver refutes the negated claim
  and Clever's kernel checks its LRAT certificate (`Clever/Kernel/BV.lean`). `bv(timeout = N)`
  gives the solver `N` seconds (default 60).

`intro`, `exact`, `cases`, `induction`, `rewrite`, `simp` and `decide` (SPEC-v3 §9.3) are not
built; a law that needs them keeps its Lean proof.
-/

namespace Clever.Kernel

inductive Tactic where
  | bv (timeout : Nat)
  deriving Repr, BEq, Inhabited

def Tactic.render : Tactic → String
  | .bv 60 => "bv"
  | .bv t => s!"bv(timeout = {t})"

/-- `some text` (without the prefix) for a Lean proof. -/
def leanProofText? (txt : String) : Option String :=
  let t := txt.trimAsciiStart.toString
  if t.startsWith "lean:" then some (t.drop 5).toString else none

/-- Parse a Clever proof text. -/
def parseTactic (txt : String) : Except String Tactic := do
  let t := String.ofList (txt.toList.filter (!·.isWhitespace))
  if t == "bv" then return .bv 60
  if t.startsWith "bv(timeout=" && t.endsWith ")" then
    match ((t.drop 11).dropEnd 1).toString.toNat? with
    | some n => if n > 0 then return .bv n
    | none => pure ()
  throw s!"unknown Clever proof `{txt.trimAscii}`: the Clever kernel knows `bv` and `bv(timeout = N)`; a Lean proof starts with `lean:`"

/-- How a law is proven: `none` (no proof), a Lean text, or a Clever tactic. -/
inductive ProofRoute where
  | none
  | lean (text : String)
  | clever (t : Tactic)

def route (proof : Option String) : Except String ProofRoute :=
  match proof with
  | none => pure .none
  | some txt =>
    if txt.toList.all (·.isWhitespace) then pure .none
    else match leanProofText? txt with
      | some l => pure (.lean l)
      | none => .clever <$> parseTactic txt

end Clever.Kernel
