import Lean
/-!
# tools/proof_audit.lean — the verdict of `clever prove` (SPEC-v1 §11.4)

    lean --run tools/proof_audit.lean REAL_DIR SKELETON_DIR LAW...

`REAL_DIR/Model.olean` is the compiled model with the user's proof text;
`SKELETON_DIR/Model.olean` is the same model with every proof replaced by `sorry`, i.e.
exactly the declarations the compiler emits. `LAW` are the Lean names of the theorems.

This script imports only `Lean`, never the model, so no syntax or attribute from proof
text can reach it. It loads both environments and prints, per law,

    LAW <name> ok <axiom> <axiom> ...     the theorem exists, its type is the constant
                                          `<name>.stmt`, and these are its axioms
    LAW <name> bad <reason>               anything else

and `EXTRA <constant>` for every constant of the real model that is neither in the
skeleton nor an auxiliary of a law (a name that extends a law's name, e.g. `L.proof_1`,
or a private `_private.Model...` helper of one). Proof text must not add declarations:
the caller fails the run on any `EXTRA` line.
-/
open Lean

def loadModel (dir : String) : IO Environment := do
  initSearchPath (← findSysroot) [dir]
  importModules #[{ module := `Model }] {} (trustLevel := 0)

/-- Constants declared by module `Model` itself. -/
def modelConsts (env : Environment) : Array Name :=
  match env.getModuleIdx? `Model with
  | none => #[]
  | some idx => env.header.moduleData[idx.toNat]!.constNames

/-- Is `c` an auxiliary of law `l`: `l.something`, or the private form of such a name? -/
def auxOf (laws : List Name) (c : Name) : Bool :=
  let c := (privateToUserName? c).getD c
  laws.any fun l => l != c && l.isPrefixOf c && !(l ++ `stmt).isPrefixOf c

unsafe def main (args : List String) : IO UInt32 := do
  let real :: skel :: lawArgs := args
    | IO.eprintln "usage: proof_audit REAL_DIR SKELETON_DIR LAW..."; return 2
  let laws := lawArgs.map String.toName
  let env ← loadModel real
  let skelEnv ← loadModel skel
  let known : Std.HashSet Name := (modelConsts skelEnv).foldl (·.insert ·) {}
  for c in modelConsts env do
    unless known.contains c || auxOf laws c do
      IO.println s!"EXTRA {c}"
  for l in laws do
    match env.find? l with
    | some (.thmInfo info) =>
      if info.type != mkConst (l ++ `stmt) then
        IO.println s!"LAW {l} bad its type is not the constant {l}.stmt"
      else
        let (axs, _) ← (collectAxioms l : CoreM (Array Name)).toIO
          { fileName := "<audit>", fileMap := default } { env }
        let axs := axs.toList.map toString
        IO.println s!"LAW {l} ok {" ".intercalate axs}"
    | some _ => IO.println s!"LAW {l} bad it is not a theorem"
    | none => IO.println s!"LAW {l} bad it is not declared"
  return 0
