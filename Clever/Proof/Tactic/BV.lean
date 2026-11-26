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

/-! ## A size bound before bit-blasting

`goal` (the kernel's translation, `Kernel/BV.lean`) builds a tree: a word-valued `if` copies
its continuation, a call is unfolded by substitution, and `norm` renders operands to compare
them. A claim whose term is a small DAG (a value used twice, a loop unrolled over a
reassigned variable, a composition of functions) can expand to a tree far larger than the
host's memory before the solver starts. So the tactic first bounds the size of what `goal`
would build, visiting at most `bvMaxVisits` nodes of the term, and refuses the law past it.
Refusing is always sound: the law is reported not proven, nothing is assumed. -/

/-- The most nodes of the expanded formula a `bv` proof may build. Measured 2026-11-23: the
largest `bv` goal in the repository, lib/std/log.clv's `log_crc_register_decomposition`
(two eight-round CRC loops compared), estimates at 28 million nodes and proves in 34 s with
a 0.93 GB peak, so this bound allows about 7 GB. A `clz`-based bit length estimates past
10^15 after under 2 000 visits; it grew by about 1 GB per second before being refused.
The bound counts formula nodes, not their bit-blasting cost: a word expression with several
variable shifts (a six-step binary-search bit length estimates at 33 million nodes) still
grows past 3 GB in the bit-blaster. -/
def bvMaxNodes : Nat := 200000000

/-- The most nodes of the term (unshared) the estimate walks. -/
def bvMaxVisits : Nat := 4000000

/-- Saturating arithmetic at `bvMaxNodes + 1` (anything past the bound is "too large"). -/
private def capN (n : Nat) : Nat := min n (bvMaxNodes + 1)
private def addC (a b : Nat) : Nat := capN (a + b)
private def mulC (a b : Nat) : Nat := capN (a * b)

/-- What `tr` makes of a word term: the number of paths through its word-valued `if`s
(the continuation is copied once per path), the largest word expression on one path, and
the size of the conditions it lifts to the Boolean level. -/
structure WordCost where
  paths : Nat
  leaf : Nat
  conds : Nat

/-- The sizes of `tr t` and `okT t` for a Boolean term. -/
structure BoolCost where
  val : Nat
  ok : Nat

/-- Visits so far; the walk stops at `bvMaxVisits` (the tree of the term itself is too large). -/
abbrev CostM := StateT Nat (Except Unit)

private def visit : CostM Unit := do
  let n ← get
  if n ≥ bvMaxVisits then throw ()
  set (n + 1)

mutual
/-- `WordCost` of a word term and the size of its `okT`. -/
private partial def wordCost : Tm (.bv w) → CostM (WordCost × Nat)
  | .var .. | .lit .. => do visit; pure (⟨1, 1, 0⟩, 1)
  | .bin _ a b => do
    visit
    let (x, ox) ← wordCost a
    let (y, oy) ← wordCost b
    pure (⟨mulC x.paths y.paths, addC (addC x.leaf y.leaf) 1, addC x.conds (mulC x.paths y.conds)⟩,
      addC (addC ox oy) 1)
  | .not a | .cast _ a | .extract _ _ a => do
    visit
    let (x, ox) ← wordCost a
    pure (⟨x.paths, addC x.leaf 1, x.conds⟩, ox)
  | .ite c a b => do
    visit
    let cc ← boolCost c
    let (x, ox) ← wordCost a
    let (y, oy) ← wordCost b
    pure (⟨addC x.paths y.paths, max x.leaf y.leaf, addC (addC cc.val (addC x.conds y.conds)) 1⟩,
      addC (addC cc.ok cc.val) (addC (addC ox oy) 2))
  | .assert c a => do
    visit
    let cc ← boolCost c
    let (x, ox) ← wordCost a
    pure (x, addC (addC cc.ok cc.val) (addC ox 2))
  | .seq a b => do
    visit
    let oa ← anyOk a
    let (x, ox) ← wordCost b
    pure (x, addC (addC oa ox) 1)

/-- `BoolCost` of a Boolean term. -/
private partial def boolCost : Tm .bool → CostM BoolCost
  | .blit _ => do visit; pure ⟨1, 1⟩
  | .cmp _ a b => do
    visit
    let (x, ox) ← wordCost a
    let (y, oy) ← wordCost b
    let leaves := mulC (mulC x.paths y.paths) (addC (addC x.leaf y.leaf) 1)
    pure ⟨addC leaves (addC x.conds (mulC x.paths y.conds)), addC (addC ox oy) 1⟩
  | .bnot a => do visit; let x ← boolCost a; pure ⟨addC x.val 1, x.ok⟩
  | .band a b | .bor a b => do
    visit
    let x ← boolCost a
    let y ← boolCost b
    pure ⟨addC (addC x.val y.val) 1, addC (addC x.ok x.val) (addC y.ok 2)⟩
  | .beq a b => do
    visit
    let x ← boolCost a
    let y ← boolCost b
    pure ⟨addC (addC x.val y.val) 1, addC (addC x.ok y.ok) 1⟩
  | .ite c a b => do
    visit
    let cc ← boolCost c
    let x ← boolCost a
    let y ← boolCost b
    pure ⟨addC (addC cc.val (addC x.val y.val)) 1,
      addC (addC cc.ok cc.val) (addC (addC x.ok y.ok) 2)⟩
  | .assert c a => do
    visit
    let cc ← boolCost c
    let x ← boolCost a
    pure ⟨x.val, addC (addC cc.ok cc.val) (addC x.ok 2)⟩
  | .seq a b => do
    visit
    let oa ← anyOk a
    let x ← boolCost b
    pure ⟨x.val, addC (addC oa x.ok) 1⟩

private partial def anyOk : {t : Kernel.Ty} → Tm t → CostM Nat
  | .bool, t => do pure (← boolCost t).ok
  | .bv _, t => do pure (← wordCost t).2
end

/-- An upper estimate of the number of nodes `goal claim` builds, or `none` past
`bvMaxNodes` (also when the term itself, unshared, has more than `bvMaxVisits` nodes). -/
def goalSize? (claim : Tm .bool) : Option Nat :=
  match (boolCost claim).run 0 with
  | .ok (c, _) => let n := addC c.val c.ok; if n > bvMaxNodes then none else some n
  | .error _ => none

/-- The refusal of a claim too large for `bv`, or `none`. -/
def tooLarge? (claim : Tm .bool) : Option String :=
  match goalSize? claim with
  | some _ => none
  | none => some s!"too large for `bv`: bit-blasting would expand the claim past {bvMaxNodes} nodes (a value used several times, a word-valued `if` or an unrolled loop is copied for every use); split the law into lemmas over smaller functions"

/-- A name for a claim, for its certificate in the proof cache: two 64-bit structural hashes, or
`none` past `bvMaxVisits` nodes. Not a key anything rests on: the kernel checks a certificate
against the claim itself, so one found under a colliding name is refused. -/
def claimHash (claim : Tm .bool) : Option String :=
  match (go claim).run 0 with
  | .ok ((a, b), _) => some ("bv" ++ hex a ++ hex b)
  | .error _ => none
where
  mix (tag : UInt64) (xs : List (UInt64 × UInt64)) : UInt64 × UInt64 :=
    xs.foldl (fun (a, b) (x, y) => (mixHash a x, mixHash (b * 0x9e3779b97f4a7c15 + 1) (y ^^^ (b >>> 29))))
      (mixHash 11 tag, mixHash 0x5851f42d4c957f2d (tag * 0x2545f4914f6cdd1d + 7))
  num (n : Nat) : UInt64 × UInt64 := (hash n, hash (n * 2862933555777941757 + 5))
  go : {t : Kernel.Ty} → Tm t → CostM (UInt64 × UInt64)
    | _, .var i w => do visit; pure (mix 1 [num i, num w])
    | _, .lit w n => do visit; pure (mix 2 [num w, num n])
    | _, .blit b => do visit; pure (mix 3 [num (if b then 1 else 0)])
    | _, .bin (w := w) op a b => do
      visit; pure (mix 4 [num w, (hash op, hash op * 0x9e3779b97f4a7c15 + 3), ← go a, ← go b])
    | _, .not (w := w) a => do visit; pure (mix 5 [num w, ← go a])
    | _, .cast (w := w) v a => do visit; pure (mix 6 [num w, num v, ← go a])
    | _, .extract (w := w) lo len a => do visit; pure (mix 7 [num w, num lo, num len, ← go a])
    | _, .cmp (w := w) op a b => do
      visit; pure (mix 8 [num w, (hash op, hash op * 0x9e3779b97f4a7c15 + 3), ← go a, ← go b])
    | _, .bnot a => do visit; pure (mix 9 [← go a])
    | _, .band a b => do visit; pure (mix 10 [← go a, ← go b])
    | _, .bor a b => do visit; pure (mix 11 [← go a, ← go b])
    | _, .beq a b => do visit; pure (mix 12 [← go a, ← go b])
    | _, .ite c a b => do visit; pure (mix 13 [← go c, ← go a, ← go b])
    | _, .assert c a => do visit; pure (mix 14 [← go c, ← go a])
    | _, .seq a b => do visit; pure (mix 15 [← go a, ← go b])
  hex (x : UInt64) : String :=
    let ds := Nat.toDigits 16 x.toNat
    String.ofList (List.replicate (16 - ds.length) '0' ++ ds)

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

/-- `checkLaw` with Lean's panic messages off (`recheck`), and the verdict forced. -/
def checkQuietly (lemmas : List (Tm .bool)) (claim : Tm .bool) (p : Clever.Kernel.Proof) :
    IO (Except String Unit) := do
  setPanicMessages false
  let res := checkLaw lemmas claim p
  let ok := match res with | .ok () => true | .error _ => false
  setPanicMessages true
  return if ok then .ok () else res

/-- The part of a textual LRAT refutation that its empty clause needs: the steps reached
backwards through hints, renumbered without gaps (the kernel's checker numbers clauses by
position), and no deletions. Checking a refutation costs about its length, every time it is taken
from the cache, and a solver learns far more clauses than it uses. `none` when the text is not a
plain RUP refutation (a RAT step, anything unexpected): the caller keeps the original, as it does
when the kernel does not accept the shorter one. -/
def trimLrat (text : String) : Option String := Id.run do
  let mut ids : Array Nat := #[]
  let mut lits : Array String := #[]
  let mut hints : Array (Array Nat) := #[]
  let mut done := false
  for line in text.splitOn "\n" do
    if done then break
    match line.splitOn " " with
    | id :: rest@(x :: _) =>
      if x == "d" then continue
      let some id := id.toNat? | return none
      -- `id lit .. 0 hint .. 0`
      let ls := rest.takeWhile (· != "0")
      let hs := ((rest.drop (ls.length + 1)).takeWhile (· != "0"))
      if rest.length != ls.length + hs.length + 2 then return none
      let mut h : Array Nat := #[]
      for x in hs do
        let some n := x.toNat? | return none
        h := h.push n
      ids := ids.push id
      lits := lits.push (" ".intercalate ls)
      hints := hints.push h
      if ls.isEmpty then done := true
    | _ => continue
  if !done then return none
  let first := ids[0]!
  let last := ids.back!
  if last + 1 < first || last > 100000000 then return none
  -- the index of each learned clause
  let mut pos : Array Nat := Array.replicate (last + 1 - first) ids.size
  for h : i in [0:ids.size] do
    let id := ids[i]
    if id < first || id > last then return none
    pos := pos.set! (id - first) i
  let mut need : Array Bool := (Array.replicate ids.size false).set! (ids.size - 1) true
  for k in [0:ids.size] do
    let i := ids.size - 1 - k
    if need[i]! then
      for h in hints[i]! do
        if h ≥ first then
          let j := (pos[h - first]?).getD ids.size
          if j ≥ i then return none
          need := need.set! j true
  let mut new : Array Nat := Array.replicate ids.size 0
  let mut next := first
  let mut out : Array String := #[]
  for i in [0:ids.size] do
    if need[i]! then
      new := new.set! i next
      let hs := hints[i]!.toList.map fun h => toString (if h ≥ first then new[pos[h - first]!]! else h)
      let l := lits[i]!
      out := out.push s!"{next} {if l.isEmpty then "" else l ++ " "}0 {String.join (hs.map (· ++ " "))}0"
      next := next + 1
  return some ("\n".intercalate out.toList ++ "\n")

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
    if let some s := trimLrat c then
      let (res, tk) ← recheck claim s
      if res.isOk then return (res, t1 - t0, tk, some s)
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
