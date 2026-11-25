import Clever.Kernel.Kernel
import Clever.Kernel.FromCore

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

/-! ## A size bound before bit-blasting

The kernel's translation (`Kernel/BV.lean`) is linear in the term and shares equal subterms,
but a circuit can still be too large for the host: a 128-bit division alone is hundreds of
thousands of gates. So the tactic first translates the claim, adds up the gates of the
distinct expressions, and refuses the law past a bound. Refusing is always sound: the law is
reported not proven, nothing is assumed. -/

/-- The most gates a `bv` proof may bit-blast (`gates`). Measured 2026-11-26: the bit-blaster and
the CNF take about 370 bytes per gate of this estimate (a 128-bit division: 327,680 gates,
120 MB), so this bound allows about 3.5 GB. The largest `bv` goals of the repository are below
2 million. -/
def bvMaxGates : Nat := 10000000

/-- The largest term (as a tree) the translation walks; `fromCore` refuses far smaller ones
(`FromCore.maxSize`), the claims of the data kernel come here unbounded. -/
def bvMaxNodes : Nat := 4000000

/-- An upper estimate of the and-gates the bit-blaster makes for one expression. -/
def gates {w : Nat} : BVExpr w → Nat
  | .bin _ .mul _ => 14 * w * w
  | .bin _ .udiv _ | .bin _ .umod _ => 20 * w * w
  | .bin _ .add _ => 14 * w
  | .bin .. => 3 * w
  | .shiftLeft .. | .shiftRight .. | .arithShiftRight .. => 3 * w * (w.log2 + 1)
  | .un .clz _ | .un .cpop _ => 14 * w * w
  | _ => 1

/-- The gates of `goal claim`, or `none` when the term itself has more than `bvMaxNodes` nodes. -/
def goalGates? (claim : Tm .bool) : Option Nat :=
  if Tm.sizeUpTo bvMaxNodes claim > bvMaxNodes then none
  else some ((Blast.claimBit claim {}).2.fold (fun n k => n + gates k.expr) 0)

/-- The refusal of a claim too large for `bv`, or `none`. -/
def tooLarge? (claim : Tm .bool) : Option String :=
  match goalGates? claim with
  | none => some s!"too large for `bv`: a term of more than {bvMaxNodes} nodes; split the law into lemmas over smaller functions"
  | some n =>
    if n ≤ bvMaxGates then none
    else some s!"too large for `bv`: a circuit of about {n} gates (at most {bvMaxGates}); split the law into lemmas over smaller functions"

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

/-- Turn Lean's panic messages off or on (`lean_set_panic_messages`, lean.h). -/
@[extern c inline "(lean_set_panic_messages(#1), lean_io_result_mk_ok(lean_box(0)))"]
opaque setPanicMessages (on : Bool) : IO Unit

/-- Have the kernel check a certificate; returns the verdict and the kernel time (ms).

A certificate written for another formula (a cache entry of another law, a corrupt file)
names clauses the formula does not have. Lean's LRAT checker reads them with `get!`, whose
out-of-range default its soundness proof covers, so the verdict is still a rejection, but
every such read prints a panic message with a symbolized backtrace: 60,000 of them took 190 s
on a 13-node law. Panic messages are off for the duration of the check. -/
def recheck (claim : Tm .bool) (cert : String) : IO (Except String Unit × Nat) := do
  setPanicMessages false
  let t0 ← IO.monoMsNow
  let res := checkLaw [] claim (.bv claim cert)
  -- force the check before reading the clock
  let ok := match res with | .ok () => true | .error _ => false
  let t1 ← IO.monoMsNow
  setPanicMessages true
  return (if ok then res else res.mapError ("the kernel rejected the certificate: " ++ ·), t1 - t0)

/-- Prove `claim` by `bv` and have the kernel check it. Returns the status message, the
time spent in the solver and in the kernel (ms), and the certificate the kernel accepted.

With `cached := some c` (a certificate an earlier run wrote) the kernel checks `c` first
and the solver runs only if the kernel rejects it: the cache holds untrusted certificates,
never verdicts, so a stale or corrupt entry costs a solver run and nothing else. -/
def proveBV (claim : Tm .bool) (timeout : Nat) (cached : Option String := none) :
    IO (Except String Unit × Nat × Nat × Option String) := do
  if let some m := tooLarge? claim then return (.error m, 0, 0, none)
  if let some c := cached then
    let (r, tk) ← recheck claim c
    if r.isOk then return (r, 0, tk, some c)
  let t0 ← IO.monoMsNow
  let r ← solve claim timeout
  let t1 ← IO.monoMsNow
  match r with
  | .timeout => return (.error s!"the SAT solver timed out after {timeout} s (the kernel was not asked)", t1 - t0, 0, none)
  | .sat => return (.error "false: the SAT solver found inputs for which the claim is false or traps", t1 - t0, 0, none)
  | .error m => return (.error m, t1 - t0, 0, none)
  | .cert c =>
    let (res, tk) ← recheck claim c
    return (res, t1 - t0, tk, if res.isOk then some c else none)

end Clever.Proof.Tactic

namespace Clever.Proof.Tactic

open Clever.Kernel Std.Tactic.BVDecide Std.Sat

/-- An assignment of the variables `0 .. n-1` (widths `ws`) to the given values. -/
def envOf (vals : List ((w : Nat) × BitVec w)) : Env :=
  match vals with
  | [] => .leaf ⟨0#0⟩
  | v :: vs =>
    let arr := (v :: vs).toArray.map fun ⟨w, x⟩ => (⟨x⟩ : BVExpr.PackedBitVec)
    Lean.RArray.ofArray arr (by simp [arr])

/-- Search inputs that make `goal claim` true, i.e. the claim false or trapping (SPEC-v3
§7.7, the `bv_decide` half of `clever laws`): CaDiCaL on the same CNF, its witness read back
through the bit-blaster's labelling of input bits, and **checked by evaluating the claim with
`den`** at those inputs. `widths` are the widths of variables `0 ..`. Returns
`.cert` (no such input: the certificate refutes it), `.sat` with the inputs, `.timeout`, or
`.error`. -/
inductive Search where
  | none (cert : String)
  | found (vals : List ((w : Nat) × BitVec w))
  | timeout
  | error (msg : String)

def searchCex (claim : Tm .bool) (widths : List Nat) (timeout : Nat) : IO Search := do
  if let some m := tooLarge? claim then return .error m
  let (entry, labels) := (goal claim).bitblast.relabelNat'
  let dir ← IO.FS.createTempDir
  let cnf := dir / "goal.cnf"
  IO.FS.writeFile cnf (CNF.dimacs (AIG.toCNF entry))
  -- a failed exec would otherwise write our unflushed output into the child's pipe
  (← IO.getStdout).flush
  let solver ← cadical
  let child ← IO.Process.spawn {
    cmd := solver, args := #[cnf.toString, "--quiet"],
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
  IO.FS.removeDirAll dir
  if out.startsWith "s UNSATISFIABLE" then
    -- the kernel-checked route gives the certificate
    match ← solve claim timeout with
    | .cert c => return .none c
    | .sat => return .error "the solver disagrees with itself"
    | .timeout => return .timeout
    | .error m => return .error m
  unless out.startsWith "s SATISFIABLE" do
    return .error s!"the SAT solver `{solver}` failed (exit {code.getD 0}; set CLEVER_CADICAL or put Lean's bin on PATH)"
  -- the witness: literals of the `v` lines
  let lits := (out.splitOn "\n").filter (·.startsWith "v ") |>.flatMap fun l =>
    ((l.drop 2).toString.splitOn " ").filterMap String.toInt?
  let pos : Std.HashSet Nat := lits.foldl (fun s l => if l > 0 then s.insert l.toNat else s) {}
  -- CNF variable of each atom: the index of its node, plus one (DIMACS)
  let mut node : Std.HashMap Nat Nat := {}
  for h : j in [0:entry.aig.decls.size] do
    match entry.aig.decls[j] with
    | .atom a => node := node.insert a (j + 1)
    | _ => pure ()
  let vals : List ((w : Nat) × BitVec w) := (widths.zip (List.range widths.length)).map fun (w, i) =>
    let bits := (List.range w).map fun b =>
      if hb : b < w then
        match labels.get? ({ var := i, w := w, idx := ⟨b, hb⟩ } : BVBit) with
        | some lab => match node.get? lab with
          | some v => if pos.contains v then 2 ^ b else 0
          | none => 0
        | none => 0
      else 0
    ⟨w, BitVec.ofNat w (bits.foldl (· + ·) 0)⟩
  if den (envOf vals) claim != some true then return .found vals
  return .error "the solver's witness does not falsify the claim (labelling not understood)"

end Clever.Proof.Tactic
