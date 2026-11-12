import Lean
import Clever.Model.Map
/-!
Axiom audit of `Clever/Model/Map.lean`, the `Map`/`Set` model of SPEC-v3 §2.9 (run by
`proofs/check.sh`):

    lake env lean --run proofs/map_model_audit.lean

Prints every theorem of the namespace `Clever.Model` with its axioms and exits nonzero if
one depends on anything but `propext`, `Classical.choice`, `Quot.sound` (so: no `sorryAx`),
or if one of the map laws SPEC-v3 §2.10 lists is missing.
-/
open Lean

def required : List Name := [
  `Map.get_set_self, `Map.get_set_ne, `Map.get_remove_self, `Map.get_remove_ne,
  `Map.get_update_self, `Map.get_update_ne, `Map.toList_sorted, `Map.len_set_new,
  `Map.len_set_old, `Map.len_remove, `AList.sorted_set, `AList.sorted_remove,
  `AList.sorted_update]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Model.Map }] {} (trustLevel := 0)
  let ns := `Clever.Model
  let some idx := env.getModuleIdx? `Clever.Model.Map
    | IO.eprintln "module not found"; return 1
  let mut bad := false
  let mut n := 0
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some (.thmInfo _) := env.find? c | continue
    unless ns.isPrefixOf c && !c.isInternal do continue
    if (c.getString!).startsWith "eq_" then continue  -- equation lemmas of the definitions
    let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
      { fileName := "<audit>", fileMap := default } { env }
    let axs : List Name := axs.toList
    let extra : List Name := axs.filter (!allowed.contains ·)
    n := n + 1
    if extra.isEmpty then
      IO.println s!"  {c.replacePrefix ns .anonymous}: {axs}"
    else
      IO.println s!"  {c.replacePrefix ns .anonymous}: EXTRA AXIOMS {extra}"
      bad := true
  for r in required do
    match env.find? (ns ++ r) with
    | some (.thmInfo _) => pure ()
    | _ => IO.println s!"  MISSING theorem {r}"; bad := true
  IO.println s!"{n} theorems"
  return if bad then 1 else 0
