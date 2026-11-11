import Clever.Kernel.Kernel

/-!
# Clever.Proof.Tactic.BV — the untrusted half of `bv` (SPEC-v3 §9.3 K2, K3)

The fast, unproven side of a `bv` proof: bit-blast `goal claim` (the same function the
kernel runs), write the CNF in DIMACS, run CaDiCaL (the solver Lean ships for `bv_decide`)
asking for a textual LRAT refutation, and hand the certificate to the kernel
(`Kernel.checkLaw`), which bit-blasts again and checks every step with Lean's verified LRAT
checker. Nothing here is trusted: a wrong CNF, a solver bug or a corrupt certificate makes the
kernel refuse, never accept.
-/

namespace Clever.Proof.Tactic

open Clever.Kernel Std.Tactic.BVDecide Std.Sat

/-- The solver: `CLEVER_CADICAL`, else the `cadical` beside the Lean toolchain, else `cadical`
on the `PATH`. -/
def cadical : IO String := do
  if let some p ← IO.getEnv "CLEVER_CADICAL" then return p
  try
    let lean := (← IO.getEnv "CLEVER_LEAN").getD "lean"
    let pre := (← IO.Process.output { cmd := lean, args := #["--print-prefix"] }).stdout.trimAscii.toString
    let p : System.FilePath := pre ++ "/bin/cadical"
    if !pre.isEmpty && (← p.pathExists) then return p.toString
  catch _ => pure ()
  return "cadical"

/-- The CNF the kernel will rebuild, in DIMACS. -/
def dimacsOf (claim : Tm .bool) : String :=
  CNF.dimacs (AIG.toCNF (goal claim).bitblast.relabelNat)

/-- Outcome of the solver. -/
inductive SolverResult where
  | cert (lrat : String)
  /-- The negated claim is satisfiable: the law is false (for some inputs). -/
  | sat
  | timeout
  | error (msg : String)

/-- Run the solver with a time limit (seconds). -/
def solve (claim : Tm .bool) (timeout : Nat) : IO SolverResult := do
  let dir ← IO.FS.createTempDir
  let cnf := dir / "goal.cnf"
  let lrat := dir / "goal.lrat"
  IO.FS.writeFile cnf (dimacsOf claim)
  let child ← IO.Process.spawn {
    cmd := ← cadical,
    args := #[cnf.toString, lrat.toString, "--lrat", "--binary=false", "--quiet", "--shrink=0",
      "--unsat"],
    stdin := .null, stdout := .piped, stderr := .piped }
  let start ← IO.monoMsNow
  let mut code : Option UInt32 := none
  while code.isNone do
    match ← child.tryWait with
    | some c => code := some c
    | none =>
      if (← IO.monoMsNow) - start > timeout * 1000 then
        child.kill
        let _ ← child.wait
        IO.FS.removeDirAll dir
        return .timeout
      IO.sleep 5
  let out ← child.stdout.readToEnd
  let res ←
    if out.startsWith "s UNSATISFIABLE" then pure (SolverResult.cert (← IO.FS.readFile lrat))
    else if out.startsWith "s SATISFIABLE" then pure .sat
    else pure (.error s!"the SAT solver failed (exit {code.getD 0}): {(← child.stderr.readToEnd).take 300}")
  IO.FS.removeDirAll dir
  return res

/-- Prove `claim` by `bv` and have the kernel check it. Returns the status message and the
time spent in the solver and in the kernel (ms). -/
def proveBV (claim : Tm .bool) (timeout : Nat) : IO (Except String Unit × Nat × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← solve claim timeout
  let t1 ← IO.monoMsNow
  match r with
  | .timeout => return (.error s!"the SAT solver timed out after {timeout} s (the kernel was not asked)", t1 - t0, 0)
  | .sat => return (.error "false: the SAT solver found inputs for which the claim is false or traps", t1 - t0, 0)
  | .error m => return (.error m, t1 - t0, 0)
  | .cert c =>
    let res := checkLaw claim (.bv c)
    -- force the check before reading the clock
    let ok := match res with | .ok () => true | .error _ => false
    let t2 ← IO.monoMsNow
    return (if ok then res else res.mapError ("the kernel rejected the certificate: " ++ ·), t1 - t0, t2 - t1)

end Clever.Proof.Tactic
