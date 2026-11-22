import Lean
import Clever.Flow.LowerSound
/-!
Axiom audit of the Core → Flow lowering proofs (`Clever/Flow/LowerSound.lean`).

Checked twice: when the file is elaborated (`lake env lean proofs/lower_audit.lean` fails if
a required theorem is missing, or if any theorem of the module depends on an axiom other
than `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no `Lean.ofReduceBool`), and
by `main`:

    lake env lean --run proofs/lower_audit.lean

which prints every theorem of the module with its axioms and exits nonzero on the same
conditions.
-/
open Lean

/-- The theorems the claims of `LowerSound.lean` rest on (every theorem of the module is
audited; these must also exist). -/
def required : List Name := [
  -- running the lowering monad
  `Clever.Flow.LowerSound.run_bind, `Clever.Flow.LowerSound.bin_run,
  `Clever.Flow.LowerSound.trapIf_run, `Clever.Flow.LowerSound.collect_run,
  -- running Flow code (CallSem), one instruction at a time
  `Clever.Flow.LowerSound.reach_bin, `Clever.Flow.LowerSound.reach_ite,
  `Clever.Flow.LowerSound.reach_check_pass, `Clever.Flow.LowerSound.reach_check_fire,
  -- the checks of `Lower.lean` (*Checks*), against `CoreSem.evalBin`
  `Clever.Flow.LowerSound.one_val, `Clever.Flow.LowerSound.one_noTrap,
  `Clever.Flow.LowerSound.addChecked_ok, `Clever.Flow.LowerSound.addChecked_trap,
  `Clever.Flow.LowerSound.subChecked_ok, `Clever.Flow.LowerSound.subChecked_trap,
  `Clever.Flow.LowerSound.mulChecked_ok, `Clever.Flow.LowerSound.mulChecked_trap,
  `Clever.Flow.LowerSound.mul128_ok, `Clever.Flow.LowerSound.mul128_trap,
  `Clever.Flow.LowerSound.mul_div_check, `Clever.Flow.LowerSound.check_op_ok,
  `Clever.Flow.LowerSound.check_op_trap,
  -- the schemes `Lower.lean` runs
  `Clever.Flow.LowerSound.binScheme_sound, `Clever.Flow.LowerSound.unaryScheme_sound,
  `Clever.Flow.LowerSound.castScheme_sound,
  -- the values of the operators have their types
  `Clever.Flow.LowerSound.evalBin_vrel, `Clever.Flow.LowerSound.evalCast_vrel,
  `Clever.Flow.LowerSound.evalUnary_vrel,
  -- the reference lowering of pure expressions, against CoreSem.eval
  `Clever.Flow.LowerSound.stabilize_spec, `Clever.Flow.LowerSound.arm_spec,
  `Clever.Flow.LowerSound.uarm_spec, `Clever.Flow.LowerSound.ite_value,
  `Clever.Flow.LowerSound.ite_unit, `Clever.Flow.LowerSound.lowerE_pure,
  -- statements and blocks (the statement fragment)
  `Clever.Flow.LowerSound.exprOk_of_pure, `Clever.Flow.LowerSound.stmt_expr,
  `Clever.Flow.LowerSound.stmt_let, `Clever.Flow.LowerSound.stmt_assign,
  `Clever.Flow.LowerSound.stmts_nil, `Clever.Flow.LowerSound.stmts_cons,
  `Clever.Flow.LowerSound.expr_block, `Clever.Flow.LowerSound.expr_ite,
  `Clever.Flow.LowerSound.Inv.cons, `Clever.Flow.LowerSound.Bound.cons,
  `Clever.Flow.LowerSound.Inv.restore, `Clever.Flow.LowerSound.stabilize_notSlot,
  -- `for` loops: Flow `block`/`loop`, the labels, the loop against `CoreSem.loop`
  `Clever.Flow.LowerSound.reach_block, `Clever.Flow.LowerSound.reach_loop_again,
  `Clever.Flow.LowerSound.reach_loop_stop, `Clever.Flow.LowerSound.for_labels_ne,
  `Clever.Flow.LowerSound.frag1_pure, `Clever.Flow.LowerSound.stmt_for,
  -- direct calls with pure by-value arguments; the whole statement fragment by fuel
  `Clever.Flow.LowerSound.reach_call, `Clever.Flow.LowerSound.reach_call_trap,
  `Clever.Flow.LowerSound.args_spec, `Clever.Flow.LowerSound.expr_call,
  `Clever.Flow.LowerSound.frag1_fragE, `Clever.Flow.LowerSound.expr_ite_lit,
  `Clever.Flow.LowerSound.lower_ok]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `c`, or `none` if `c` is not a theorem of `env`. -/
def axiomsOf (env : Environment) (c : Name) : IO (Option (List Name)) := do
  let some (.thmInfo _) := env.find? c | return none
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
    { fileName := "<audit>", fileMap := default } { env }
  return some axs.toList

/-- Every theorem of the module and every required one; the report lines and whether all
passed. -/
def audit (env : Environment) : IO (List String × Bool) := do
  let mut lines : List String := []
  let mut ok := true
  let some idx := env.getModuleIdx? `Clever.Flow.LowerSound
    | return (["module Clever.Flow.LowerSound not found"], false)
  let mut n := 0
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some (.thmInfo _) := env.find? c | continue
    if c.isInternal then continue
    if (c.getString!).startsWith "eq_" then continue
    let some axs ← axiomsOf env c | continue
    n := n + 1
    let extra := axs.filter (!allowed.contains ·)
    if extra.isEmpty then lines := lines ++ [s!"  {c}: {axs}"]
    else
      lines := lines ++ [s!"  {c}: EXTRA AXIOMS {extra}"]
      ok := false
  for c in required do
    if (← axiomsOf env c).isNone then
      lines := lines ++ [s!"  MISSING theorem {c}"]
      ok := false
  return (lines ++ [s!"{n} theorems"], ok)

-- at elaboration: fail if a theorem is missing or uses another axiom
open Elab Command in
run_cmd do
  let (lines, ok) ← audit (← getEnv)
  logInfo (String.intercalate "\n" lines)
  unless ok do throwError "lower_audit: a theorem is missing or uses a non-standard axiom"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.LowerSound }] {} (trustLevel := 0)
  let (lines, ok) ← audit env
  for l in lines do IO.println l
  return if ok then 0 else 1
