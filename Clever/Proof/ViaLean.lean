import Clever.Proof.Prove

/-!
# Clever.Proof.ViaLean — `clever prove --via lean` (SPEC-v3 §9.3 K4, §9.6)

The cross-check of the Clever kernel against Lean. A law the kernel proved
(`proven (clever kernel)`: a `bv` law, a script, a law of the data kernel) was proved about
its translation by `fromCore` (`Clever/Kernel/FromCore.lean`, `Clever/Kernel/Rec/FromCore.lean`).
Lean proves laws about another translation of the same Core, the generated model
(`Clever/Backend/LeanModel.lean`). This module states each kernel law in the model as an
ordinary theorem (instead of the axiom `kernel.L`) with a proof text generated here, runs Lean
and the audit, and reports both verdicts:

* **both ways**: the audit accepts Lean's theorem (no `sorry`; `bv_decide` makes it
  `proven-native`: it trusts Lean's compiler, which is acceptable for a test and is why the
  verdict of `clever prove` stays the kernel's);
* **disagree**: Lean's bit-blaster found a counterexample to a statement the kernel proved.
  One of the two translations (or a checker) is wrong; `clever prove --via lean` exits 4;
* **not proven by Lean**: the generated proof did not go through (an induction the generic
  text cannot do, a timeout); no verdict either way, reported with Lean's first error.

The generated proof unfolds the statement, every function and constant it reaches
(`LawPart.unfold`) and the `Except` plumbing (`XCheck` lemmas, added to the model's prelude
for this run only), then calls `bv_decide`; a law proved by `induction x` in Clever is proved
by the same induction in Lean first. Nothing here changes a verdict of `clever prove` or the
manifest: the run is a test of the translations.
-/

namespace Clever.Proof.ViaLean

open Clever.Backend.LeanModel (ModelParts LawPart modelParts)

/-- Lemmas the generated proofs rewrite with: `bind` over an `if` and over the constructors of
`Except`, and an equation with an `if` as two implications (so that `bv_decide` sees
propositional structure over words). -/
def prelude : String := "
namespace XCheck
theorem bind_ite {ε α β : Type} (c : Prop) [Decidable c] (x y : Except ε α) (f : α → Except ε β) :
    (bind (if c then x else y) f) = (if c then bind x f else bind y f) := by split <;> rfl
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (bind (Except.ok a) f) = f a := rfl
theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (bind (Except.error e : Except ε α) f) = Except.error e := rfl
theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = Except.ok a := rfl
theorem ite_eq {α : Type} (c : Prop) [Decidable c] (x y z : α) :
    ((if c then x else y) = z) = ((c → x = z) ∧ (¬c → y = z)) := by
  by_cases h : c <;> simp [h]
theorem eq_ite {α : Type} (c : Prop) [Decidable c] (x y z : α) :
    (z = (if c then x else y)) = ((c → z = x) ∧ (¬c → z = y)) := by
  by_cases h : c <;> simp [h]
end XCheck
"

def xlemmas : List String :=
  ["XCheck.bind_ite", "XCheck.ok_bind", "XCheck.error_bind", "XCheck.pure_ok", "XCheck.ite_eq",
   "XCheck.eq_ite", "Except.ok.injEq", "reduceCtorEq", "imp_false", "Id.run", "bind_assoc",
   "pure_bind", "bind_pure", "ite_true", "ite_false", "not_true_eq_false", "not_false_eq_true",
   "true_implies", "false_implies", "implies_true", "and_true", "true_and"]

/-- The `@[simp]` definitions and lemmas of the model's prelude (`U64.addC`, `except_ite_bind`,
..), with their namespaces: the generated proofs unfold them with `simp only`. -/
def preludeSimps (prelude : String) : List String := Id.run do
  let mut ns : List String := []
  let mut out : List String := []
  for l in prelude.splitOn "\n" do
    match (l.splitOn " ").filter (· != "") with
    | ["namespace", n] => ns := ns ++ [n]
    | ["end", n] => if ns.getLast? == some n then ns := ns.dropLast
    | "@[simp]" :: kw :: n :: _ =>
      if kw == "def" || kw == "theorem" then
        out := out ++ [".".intercalate (ns ++ [n])]
    | _ => pure ()
  return out

/-- The `induction x [generalizing y, ..]` of a Clever script, if any (`x` and the `y`s). -/
def inductionOf (ts : List Kernel.Tactic) : Option (String × List String) :=
  ts.findSome? fun
    | .induction x =>
      match x.splitOn " generalizing " with
      | [x, gs] => some (x, (gs.splitOn ",").map (·.trimAscii.toString))
      | _ => some (x, [])
    | _ => none

/-- The proof text of law `l` (after `unfold l.stmt`). -/
def proofText (l : LawPart) (script : List Kernel.Tactic) (paramOf : String → Option String)
    (isData : String → Bool) (pre : List String) : List String :=
  -- definitions are unfolded by `dsimp` (also inside `Decidable` instances, which `simp`
  -- would leave mentioning the folded constant), then the plumbing is rewritten by `simp`
  let defs := ", ".intercalate (l.unfold ++ pre)
  let lemmas := ", ".intercalate (pre ++ xlemmas)
  let unfold := [s!"all_goals (try dsimp only [{defs}] at *)", s!"all_goals (try simp only [{lemmas}] at *)"]
  -- a law (no hypotheses) that simplifies to `False` is refuted by Lean
  let refute := if l.kind == "law" then
      ["all_goals (first | fail_if_success (guard_target =ₛ False) | fail \"refuted: the statement simplifies to False\")"]
    else []
  let plain := ["intros"] ++ unfold ++ refute ++ ["all_goals bv_decide"]
  match inductionOf script with
  | some (x, gs) =>
    if !isData x then plain else
    let lx := (paramOf x).getD x
    let lgs := gs.filterMap paramOf
    let gen := if lgs.isEmpty then "" else " generalizing " ++ " ".intercalate lgs
    let intro := if l.params.isEmpty then [] else ["intro " ++ " ".intercalate l.params]
    intro ++ [s!"induction {lx}{gen}"] ++ unfold ++
      [s!"all_goals (try simp_all [{lemmas}])", "all_goals bv_decide"]
  | none => plain

/-- One cross-checked law. -/
structure Row where
  name    : String
  /-- `both`, `disagree`, `lean-unproven`. -/
  verdict : String
  detail  : String

def Row.render (r : Row) : String :=
  match r.verdict with
  | "both" => s!"both ways      {r.name}  (kernel: proven; lean: {r.detail})"
  | "disagree" => s!"DISAGREE       {r.name}  the kernel proved it; Lean: {r.detail}"
  | _ => s!"lean: no proof {r.name}  (kernel: proven; Lean's generated proof failed: {r.detail})"

/-- Cross-check the laws of `entries` the kernel proved (`clever prove --via lean`). -/
def crossCheck (core : Core.Program) (entries : List Entry) : IO (List Row) := do
  let parts ← match modelParts core modelName with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let targets := entries.filter (·.status == kernelStatus) |>.map (·.name)
  if targets.isEmpty then return []
  let _ ← leanVersion
  -- the kernel laws become theorems with generated proofs; every other law is `sorry` (only
  -- the kernel laws are checked here, and no proof may use an axiom `kernel.L` that is gone)
  let pre := preludeSimps parts.prelude
  let laws := parts.laws.map fun (l : LawPart) =>
    if l.early then l
    else if targets.contains l.name then
      let e : Entry := { name := l.name, kind := l.kind, function := l.function, key := "", status := "" }
      let script := match Kernel.route (proofTextOf core e) with
        | .ok (.clever ts) => ts
        | _ => []
      let ps : List Core.Param := match l.kind with
        | "law" => ((core.findLaw? l.name).map (·.params)).getD []
        | _ => ((l.function.bind core.findFunc?).map (·.params)).getD []
      let names := ps.map (·.name)
      let tys : List (String × Core.Ty) := ps.map fun q => (q.name, q.ty)
      let paramOf (n : String) : Option String :=
        (names.zip l.params).lookup n
      let isData (n : String) : Bool := match tys.lookup n with
        | some (.adt _ _) => true
        | some (.record r) => (core.findData? r).any (·.isEnum)
        | _ => false
      { l with kernel := false, unproved := false, proof := proofText l script paramOf isData pre }
    else { l with kernel := false, unproved := true }
  let parts' : ModelParts := { parts with prelude := parts.prelude ++ prelude, laws }
  let ls := laws.filter (fun l => targets.contains l.name)
  let (failed, alines, extras) ← runModel parts' (ls.map fun l => (l.name, l.lean))
  -- `simp only [f]` makes Lean generate `f`'s equation lemmas and those of the matchers it
  -- splits (reserved names, no content of ours); anything else a generated proof declared
  -- would be a bug here
  let isEqn (c : String) : Bool :=
    let parts := c.splitOn "."
    match parts.getLast? with
    | some last => last == "eq_def" || last == "eq_unfold" || last == "else_eq" ||
        (last.startsWith "eq_" && ((last.drop 3).toString.toNat?).isSome) ||
        -- auxiliary matchers Lean generates while simplifying a `match` (`f._sparseCasesOn_4`)
        (parts.dropLast.any (·.startsWith "_") && (last.startsWith "eq_" || last == "else_eq"))
    | none => false
  let extras := extras.filter (!isEqn ·)
  -- the other auxiliaries come from Lean's tactics (`bv_decide` declares `E.enumToBitVec` for
  -- an enum it meets); the proof text is ours and declares nothing, so they are listed only
  unless extras.isEmpty do
    IO.println s!"-- note: Lean's tactics declared {extras.length} auxiliaries ({", ".intercalate (extras.take 3)}{if extras.length > 3 then ", .." else ""})"
  let mut rows : List Row := []
  for l in ls do
    match failed.lookup l.name with
    | some msg =>
      -- a refutation counts only for a statement Lean took as a whole: after an induction the
      -- goals are weaker than the law, and a counterexample over abstracted terms (a call left
      -- folded) is reported by `bv_decide` as "potentially spurious"
      let whole := (l.proof.all fun t => !t.startsWith "induction")
      let has (sub : String) := (msg.splitOn sub).length > 1
      if whole && ((has "counterexample" && !has "spurious") || has "refuted:") then
        rows := rows ++ [{ name := l.name, verdict := "disagree", detail := msg }]
      else rows := rows ++ [{ name := l.name, verdict := "lean-unproven", detail := msg }]
    | none =>
      let pfx := s!"LAW {modelName}.{l.lean} "
      match alines.find? (·.startsWith pfx) with
      | some line =>
        let rest := (line.drop pfx.length).toString
        if rest.startsWith "ok" then
          let axioms := ((rest.drop 2).toString.splitOn " ").filter (· != "")
          -- `bv_decide` checks its certificate by evaluation: one auxiliary axiom per call
          let native := axioms.filter fun a => (a.splitOn "._native.bv_decide.").length > 1
          let others := axioms.filter fun a => (a.splitOn "._native.bv_decide.").length == 1
          let st := if native.isEmpty then statusOf axioms
            else if statusOf others == "proven" then "proven-native (bv_decide)" else "failed"
          if st.startsWith "proven" then
            rows := rows ++ [{ name := l.name, verdict := "both", detail := st }]
          else
            let d := s!"axioms {" ".intercalate axioms}"
            rows := rows ++ [{ name := l.name, verdict := "lean-unproven", detail := d }]
        else rows := rows ++ [{ name := l.name, verdict := "lean-unproven", detail := rest }]
      | none =>
        let d := "not reported by the audit"
        rows := rows ++ [{ name := l.name, verdict := "lean-unproven", detail := d }]
  pure rows

/-- Print the cross-check; `false` when Lean disagrees with the kernel on some law. -/
def report (core : Core.Program) (entries : List Entry) : IO Bool := do
  let rows ← crossCheck core entries
  IO.println "-- cross-check: the laws the Clever kernel proved, proved again by Lean against the model (--via lean)"
  for r in rows do IO.println r.render
  let n (v : String) := (rows.filter (·.verdict == v)).length
  IO.println s!"{rows.length} kernel laws: {n "both"} proven both ways, {n "lean-unproven"} not proven by Lean, {n "disagree"} disagree"
  pure (n "disagree" == 0)

end Clever.Proof.ViaLean
