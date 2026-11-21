import Lean
import Clever.Flow.SchedProofs
/-!
Axiom audit of the proof that the scheduler's validator is sound (`Clever/Flow/SchedProofs.lean`
and `Clever/Flow/SchedProofs/`, SPEC-v2 §6.2):

    lake env lean proofs/sched_audit.lean         # fails at elaboration time
    lake env lean --run proofs/sched_audit.lean   # the same audit from `main`, exit code 1

Prints every theorem below with its axioms, and fails if one is missing, is not a theorem, or
depends on anything but `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no
`Lean.ofReduceBool` from `native_decide`/`bv_decide`). It also checks that the validator's
functions (`checkFunc` .. `matchItems`, `info`, `depends`, `mayOverlap`, ...) and the
semantics (`Sem.exec`, ...) are ordinary (total) definitions, not opaque `partial` ones, so
the theorems are about the code the compiler runs. (`envOf`, the root and stability analysis,
is deliberately not on the list: `checkFunc_sound` holds for every `Env`.)
-/
open Lean Elab Command

def required : List Name := [
  -- the result
  `Clever.Flow.Sched.checkFunc_sound,
  `Clever.Flow.Sched.Sem.checkFunc_sound,
  `Clever.Flow.Sched.Sem.checkList_sound,
  -- regions: the validator's matching, reorderings that respect the table
  `Clever.Flow.Sched.Sem.matchItems_respects,
  `Clever.Flow.Sched.Sem.matchItems_cons,
  `Clever.Flow.Sched.Sem.run_respects,
  `Clever.Flow.Sched.Sem.bubble,
  -- two independent items commute
  `Clever.Flow.Sched.Sem.commute,
  `Clever.Flow.Sched.Sem.indep_of_depends,
  `Clever.Flow.Sched.Sem.log_disjoint,
  `Clever.Flow.Sched.Sem.acc_disjoint,
  `Clever.Flow.Sched.Sem.pure_item,
  `Clever.Flow.Sched.Sem.pure_ne_err,
  `Clever.Flow.Sched.Sem.item_out,
  `Clever.Flow.Sched.Sem.inst_br,
  `Clever.Flow.Sched.Sem.list_br,
  `Clever.Flow.Sched.Sem.exec_trap,
  `Clever.Flow.Sched.Sem.mem_indep,
  `Clever.Flow.Sched.Sem.infoOk,
  -- what one run touches, and that it depends on nothing else
  `Clever.Flow.Sched.Sem.frame,
  `Clever.Flow.Sched.Sem.frameL,
  `Clever.Flow.Sched.Sem.stable,
  `Clever.Flow.Sched.Sem.stableL,
  -- the interpreter's memory
  `Clever.Flow.Sched.Sem.mem_ext,
  `Clever.Flow.Sched.Sem.read_congr,
  `Clever.Flow.Sched.Sem.write_spec,
  `Clever.Flow.Sched.Sem.write_isSome,
  `Clever.Flow.Sched.Sem.touches_flat_disj,
  -- bodies: blocks, loops, `ite`
  `Clever.Flow.Sched.Sem.loopIter_out,
  `Clever.Flow.Sched.Sem.refines_block,
  `Clever.Flow.Sched.Sem.refines_loop,
  `Clever.Flow.Sched.Sem.refines_ite,
  -- the validator's instruction comparison
  `Clever.Flow.Sched.eqb_sound,
  `Clever.Flow.Sched.eqbList_sound,
  -- the first, pure-scalar version (kept)
  `Clever.Flow.Sched.Proofs.run_respects]

/-- Definitions the theorems are about; each must be an ordinary definition (`partial` ones
are opaque constants, about which nothing can be proven). -/
def requiredDefs : List Name := [
  `Clever.Flow.Sched.checkFunc, `Clever.Flow.Sched.checkList, `Clever.Flow.Sched.checkOther,
  `Clever.Flow.Sched.checkRegion, `Clever.Flow.Sched.matchItems, `Clever.Flow.Sched.sameItem,
  `Clever.Flow.Sched.allBelow, `Clever.Flow.Sched.splitItems, `Clever.Flow.Sched.isItem,
  `Clever.Flow.Sched.isUnit, `Clever.Flow.Sched.unitOk, `Clever.Flow.Sched.instOk,
  `Clever.Flow.Sched.info, `Clever.Flow.Sched.infoList, `Clever.Flow.Sched.depends,
  `Clever.Flow.Sched.Env.mayOverlap, `Clever.Flow.Sched.Env.splitAddr,
  `Clever.Flow.Sched.Inst.eqb, `Clever.Flow.Sched.Inst.eqbList,
  `Clever.Flow.Sched.Sem.exec, `Clever.Flow.Sched.Sem.execL, `Clever.Flow.Sched.Sem.step,
  `Clever.Flow.Sched.Sem.loopIter,
  `Clever.Flow.Interp.Mem.read, `Clever.Flow.Interp.Mem.write,
  `Clever.Flow.Interp.Heap.read, `Clever.Flow.Interp.Heap.write]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The audit: one line per constant, and the list of problems (empty when it passes). -/
def audit (env : Environment) (axiomsOf : Name → IO (Array Name)) :
    IO (List String × List String) := do
  let mut lines : List String := []
  let mut bad : List String := []
  for c in required do
    let some (.thmInfo _) := env.find? c
      | bad := bad ++ [s!"MISSING theorem {c}"]; continue
    let axs ← axiomsOf c
    let extra := axs.toList.filter (!allowed.contains ·)
    if extra.isEmpty then lines := lines ++ [s!"  {c}: {axs.toList}"]
    else bad := bad ++ [s!"{c}: EXTRA AXIOMS {extra}"]
  for c in requiredDefs do
    let some (.defnInfo _) := env.find? c
      | bad := bad ++ [s!"{c} is not an ordinary definition (partial or missing)"]; continue
    let axs ← axiomsOf c
    let extra := axs.toList.filter (!allowed.contains ·)
    if extra.isEmpty then lines := lines ++ [s!"  {c} (def): {axs.toList}"]
    else bad := bad ++ [s!"{c}: EXTRA AXIOMS {extra}"]
  return (lines, bad)

def axiomsIn (env : Environment) (c : Name) : IO (Array Name) := do
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
    { fileName := "<audit>", fileMap := default } { env }
  return axs

def summary : String := s!"{required.length} theorems, {requiredDefs.length} definitions"

-- elaboration-time audit: `lake env lean proofs/sched_audit.lean` fails if it does
run_cmd do
  let env ← getEnv
  let (lines, bad) ← audit env (axiomsIn env)
  logInfo m!"{String.intercalate "\n" lines}\n{summary}"
  unless bad.isEmpty do
    throwError m!"sched audit failed:\n{String.intercalate "\n" bad}"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.SchedProofs }] {} (trustLevel := 0)
  let (lines, bad) ← audit env (axiomsIn env)
  for l in lines do IO.println l
  for b in bad do IO.println s!"  {b}"
  IO.println summary
  return if bad.isEmpty then 0 else 1
