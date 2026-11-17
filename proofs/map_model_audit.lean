import Lean
import Clever.Model.Map
import Clever.Model.MapTree
/-!
Axiom audit of `Clever/Model/Map.lean`, the `Map`/`Set` model of SPEC-v3 §2.9, and of
`Clever/Model/MapTree.lean`, the facts the B+tree code relies on (SPEC-v3 §17.1; run by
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
  `AList.sorted_update,
  -- SPEC-v3 §17.1: the padded scan, the pad kept, the rebuild's fill
  `MapTree.scan_lt, `MapTree.scan_le, `MapTree.slots_erase, `MapTree.slots_insert,
  `MapTree.slots_take, `MapTree.leafShare_le, `MapTree.leafShare_ge, `MapTree.leafShare_sum,
  `MapTree.level_shrinks, `MapTree.childShare_le, `MapTree.childShare_ge,
  -- the prefix word of byte-string keys
  `MapTree.be_lt_iff, `MapTree.pad_ne_lt, `MapTree.pad_eq_short, `MapTree.word_lt]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Model.Map }, { module := `Clever.Model.MapTree }] {}
    (trustLevel := 0)
  let ns := `Clever.Model
  let mut bad := false
  let mut n := 0
  for m in [`Clever.Model.Map, `Clever.Model.MapTree] do
    let some idx := env.getModuleIdx? m
      | IO.eprintln s!"module {m} not found"; return 1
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
