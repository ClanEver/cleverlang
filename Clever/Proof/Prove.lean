import Clever.Driver
import Clever.Proof.Key
import Clever.Flow.NoAbort
import Clever.Kernel.FromCore
import Clever.Kernel.Script
import Clever.Proof.Tactic.BV
import Clever.Proof.Tactic.Script
import Clever.Proof.Tactic.Rec

/-!
# Clever.Proof.Prove — `clever prove` (SPEC-v1 §11.4, §11.5)

`prove` runs Lean on the model and writes the proof manifest. The verdict is not read from
Lean's output: `tools/proof_audit.lean`, which never imports the model, loads the compiled
model and reports per law whether it is a theorem of its own `L.stmt` and which axioms it
uses, and any declaration the proof text added.

The trust report (`clever trust`) moved to `Clever/Trust/Report.lean` (SPEC-v3 §6.1).
-/

namespace Clever.Proof

open Clever.Backend.LeanModel (ModelParts LawPart modelParts)

def kernelAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
def nativeAxioms : List String := ["Lean.ofReduceBool", "Lean.trustCompiler"]

private def stripQuotes (s : String) : String :=
  (s.replace "«" "").replace "»" ""

/-- The guarded axioms of `pure extern` contracts (SPEC-v3 §4.7): must start with the exact
prefix `<Model>.extern.` AND name an actual `pure extern` declared in `core` with an unproved
`ensures` clause at index `k`. -/
def isExternAxiom (core : Core.Program) (a : String) : Bool :=
  let pfx := s!"{modelName}.extern."
  if !a.startsWith pfx then false
  else
    let rest := (a.drop pfx.length).toString
    match rest.splitOn ".ensures_" with
    | [fnName, kStr] =>
      match kStr.toNat? with
      | some k =>
        if toString k != kStr then false
        else
          let cleanFn := stripQuotes fnName
          let direct := core.funcs.any fun f =>
            f.isExtern && f.isPure && f.existsProof.isNone && k < f.ensures.length &&
              (f.name == fnName || stripQuotes f.name == cleanFn)
          if direct then true
          else
            match Backend.LeanModel.buildEnv (Backend.LeanModel.modelProgram core) modelName with
            | .ok (env, _) =>
              core.funcs.any fun f =>
                f.isExtern && f.isPure && f.existsProof.isNone && k < f.ensures.length &&
                  stripQuotes (env.gname f.name) == cleanFn
            | .error _ => false
      | none => false
    | _ => false

/-- Status of a law from the audit's axiom list (§11.4). A law that rests on extern
contracts is `proven (assuming extern.f.ensures_k, ...)`, never plain `proven`. -/
def statusOfCore (axioms : List String) (core : Core.Program := {}) : String :=
  let ext := axioms.filter (isExternAxiom core)
  if !ext.isEmpty && !axioms.contains "sorryAx" &&
      (axioms.filter (!isExternAxiom core ·)).all kernelAxioms.contains then
    let pfx := s!"{modelName}.extern."
    let names := ext.map fun a => "extern." ++ (a.drop pfx.length).toString
    s!"proven (assuming {", ".intercalate names})"
  else if axioms.contains "sorryAx" then "failed"
  else if axioms.all kernelAxioms.contains then "proven"
  else if axioms.all (fun a => kernelAxioms.contains a || nativeAxioms.contains a) then "proven-native"
  else "failed"

def isKernelAxiom (a : String) : Bool := a.startsWith s!"{modelName}.kernel."

/-- The law a kernel axiom stands for (`Model.kernel.round.ensures_0` ↦ `round.ensures_0`). -/
def kernelAxiomLaw (a : String) : String := (a.drop (modelName.length + 8)).toString

/-- Status of a law from the audit's axiom list (§11.4). The axioms `kernel.L` of laws proven
by Clever's kernel (SPEC-v3 §9.3) are allowed here; `kernelDeps` then requires that the
kernel proved each of them in this run. -/
def statusOf (axioms : List String) (core : Core.Program := {}) : String :=
  statusOfCore (axioms.filter (!isKernelAxiom ·)) core

/-- The proof text of an entry (a law or an `ensures` clause). -/
def proofTextOf (core : Core.Program) (e : Entry) : Option String :=
  if e.kind == "law" then (core.findLaw? e.name).bind (·.proof)
  else match e.function with
    | some f => (core.findFunc? f).bind fun fn =>
        ((e.name.splitOn ".ensures.").getLast?.bind (·.toNat?)).bind fun k =>
          (fn.ensures[k]?).bind (·.proof)
    | none => none

/-- Post-audit cross-kernel verification and global DAG check over Lean and Clever kernel
dependencies:
1. Maps every `Model.kernel.<lean>` axiom to its Clever law name using `parts.laws` (the
   exact LeanModel name mapping, never string-replacing `.ensures.`).
2. Requires every `Model.kernel.*` axiom used by a Lean-proven law to correspond to a law
   that Clever's kernel actually proved in this run.
3. Enforces acyclicity (strict DAG) over the combined Lean + Clever kernel dependency graph
   so no circular proof across kernels can ever be accepted. -/
def kernelDeps (core : Core.Program) (parts : ModelParts) (entries : List Entry) : List Entry := Id.run do
  let leanToClever : List (String × String) :=
    parts.laws.map fun l => (stripQuotes l.lean, l.name)
  let resolveKernel (k : String) : Option String :=
    leanToClever.lookup (stripQuotes k)
  let invScriptDeps (e : Entry) : List String :=
    if e.kind != "invariant" then []
    else match e.function, (e.name.splitOn ".invariant.").getLast?.bind (·.toNat?) with
      | some f, some idx =>
        match (core.findFunc? f).bind (·.loopInvs[idx]?) with
        | some li =>
          ([li.start, li.step].filterMap id).flatMap fun t =>
            match Kernel.parseScript t with
            | .ok ts => Kernel.scriptLaws ts
            | .error _ => []
        | none => []
      | _, _ => []
  -- Step 1: validate Lean laws' `Model.kernel.*` axioms against exact LeanModel mapping
  let mut checked : List Entry := []
  for e in entries do
    let ks := (e.axioms.filter isKernelAxiom).map kernelAxiomLaw
    if ks.isEmpty || !e.status.startsWith "proven" || isKernelStatus e.status then
      checked := checked ++ [e]
    else
      let mut resolved : List String := []
      let mut bad : List String := []
      for k in ks do
        match resolveKernel k with
        | some cn =>
          if entries.any fun d => d.name == cn && isKernelStatus d.status then
            resolved := resolved ++ [cn]
          else bad := bad ++ [cn]
        | none => bad := bad ++ [k]
      if bad.isEmpty then
        checked := checked ++ [{ e with message := s!"uses {", ".intercalate resolved} (clever kernel)" }]
      else
        let msg := s!"uses {", ".intercalate bad}, which the Clever kernel did not prove"
        checked := checked ++ [{ e with status := "failed", message := msg }]
  -- Step 2: global DAG check over combined Lean (kernel.* axioms) + Clever kernel (script lemmas)
  let depsOf (e : Entry) : List String :=
    if isKernelStatus e.status then
      if e.kind == "invariant" then invScriptDeps e
      else match Kernel.route (proofTextOf core e) with
        | .ok (.clever ts) => Kernel.scriptLaws ts
        | _ => []
    else if e.status.startsWith "proven" then
      ((e.axioms.filter isKernelAxiom).map kernelAxiomLaw).filterMap resolveKernel
    else []
  let entryMap : Std.HashMap String Entry :=
    checked.foldl (fun m e => m.insert e.name e) {}
  let hasCycleOrBadDep (start : String) : Option String := Id.run do
    -- DFS tracking active path for cycle detection and checking all reachable deps are proven
    let mut visited : Std.HashSet String := {}
    let mut stack : List (String × List String) := [(start, [start])]
    while !stack.isEmpty do
      let (cur, path) := stack.head!
      stack := stack.tail
      let some ce := entryMap.get? cur | continue
      for d in depsOf ce do
        if path.contains d then
          return some s!"circular proof dependency: {" -> ".intercalate (path ++ [d])}"
        match entryMap.get? d with
        | some de =>
          if !de.status.startsWith "proven" then
            return some s!"depends on unproven or failed law {d}"
          if !visited.contains d then
            visited := visited.insert d
            stack := (d, path ++ [d]) :: stack
        | none => pure ()
    return none
  return checked.map fun e =>
    if !e.status.startsWith "proven" then e
    else match hasCycleOrBadDep e.name with
      | some why => { e with status := "failed", message := why }
      | none => e

def leanCmd : IO String := do pure ((← IO.getEnv "CLEVER_LEAN").getD "lean")

/-- `4.34.0` from `Lean (version 4.34.0, ...)`; `.error why` when Lean cannot be run. -/
def leanVersion? : IO (Except String String) := do
  let cmd ← leanCmd
  try
    let o ← IO.Process.output { cmd, args := #["--version"] }
    match o.stdout.splitOn "version " with
    | _ :: rest :: _ =>
      if o.exitCode == 0 then return .ok ((rest.splitOn ",").headD "unknown").trimAscii.toString
      else return .error s!"`{cmd} --version` exited with {o.exitCode}: {o.stderr.trimAscii}"
    | _ =>
      let said := (o.stdout ++ o.stderr).trimAscii.toString
      return Except.error (s!"`{cmd} --version` exited with {o.exitCode}" ++
        (if said.isEmpty then " and printed nothing" else s!": {said}"))
  catch e => return .error s!"`{cmd}` could not be started ({e})"

/-- The error when a law needs Lean and Lean cannot be run. -/
def leanNotFound (why : String) : String :=
  s!"lean not found: {why}. `clever prove` runs Lean {Lean.versionString} (the version this \
  clever was built with) on the laws it has no cached result for. Install it with elan \
  (`elan toolchain install leanprover/lean4:v{Lean.versionString}`) and put `lean` on PATH, \
  or set CLEVER_LEAN to a lean executable. Laws whose results are in the cache need no Lean."

/-- `leanVersion?`, or the error `leanNotFound`. -/
def leanVersion : IO String := do
  match ← leanVersion? with
  | .ok v => pure v
  | .error why => throw (IO.userError (leanNotFound why))

/-- `tools/proof_audit.lean`: `CLEVER_PROOF_AUDIT`, the working directory, or beside the
compiler's build tree. -/
def findAudit : IO String := do
  if let some p ← IO.getEnv "CLEVER_PROOF_AUDIT" then return p
  let here : System.FilePath := "tools" / "proof_audit.lean"
  if ← here.pathExists then return here.toString
  let app ← IO.appPath
  let cand := (app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)).map
    (· / "tools" / "proof_audit.lean")
  match cand with
  | some p => if ← p.pathExists then return p.toString
  | none => pure ()
  throw (IO.userError "tools/proof_audit.lean not found (set CLEVER_PROOF_AUDIT)")

/-- The Lean executable itself (not elan's proxy, which picks a toolchain by working
directory): `<lean --print-prefix>/bin/lean`, resolved where `clever` runs. -/
def leanBinary : IO String := do
  let cmd ← leanCmd
  let o ← IO.Process.output { cmd, args := #["--print-prefix"] }
  let pre := o.stdout.trimAscii.toString
  if o.exitCode == 0 && !pre.isEmpty then pure s!"{pre}/bin/lean" else pure cmd

/-- Compile `dir/Model.lean` to `dir/Model.olean`; returns Lean's diagnostics. Lean wants
the file inside its working directory, so it runs in `dir`. -/
def compileModel (dir : System.FilePath) : IO String := do
  let o ← IO.Process.output {
    cmd := ← leanBinary, args := #["-o", "Model.olean", "Model.lean"], cwd := some dir }
  pure (o.stdout ++ o.stderr)

/-- Lines `(line, message)` of the errors in Lean's output for `Model.lean`. -/
def errorLines (out : String) : List (Nat × String) :=
  (out.splitOn "\n").filterMap fun l =>
    match l.splitOn "Model.lean:" with
    | _ :: rest :: _ =>
      match rest.splitOn ": error" with
      | loc :: msg :: _ =>
        ((loc.splitOn ":").headD "").toNat?.map fun n =>
          (n, ((msg.splitOn ": ").drop 1 |> ": ".intercalate).trimAscii.toString)
      | _ => none
    | _ => none

/-- What Lean says about a model: the laws whose proofs failed (with the first error), the
audit's lines for the laws `laws` (Clever name, Lean name), and the declarations proof text
added (`EXTRA`). A law that fails is replaced by `sorry` so that the rest can be audited; an
error outside every proof is a compiler bug. -/
def runModel (parts : ModelParts) (laws : List (String × String)) :
    IO (List (String × String) × List String × List String) := do
  let tmp ← IO.FS.createTempDir
  let real := tmp / "real"
  let skel := tmp / "skel"
  IO.FS.createDirAll real
  IO.FS.createDirAll skel
  let text := parts.render
  IO.FS.writeFile (real / "Model.lean") text
  if let some keep ← IO.getEnv "CLEVER_KEEP_MODEL" then IO.FS.writeFile keep text
  let out ← compileModel real
  -- attribute errors to laws by position: a theorem's text runs to the next theorem
  let lines := text.splitOn "\n"
  let starts := laws.filterMap fun (n, lean) =>
    (lines.findIdx? (·.startsWith s!"theorem {lean} :")).map fun i => (i + 1, n)
  let lawAt (n : Nat) : Option String :=
    (starts.filter (·.1 ≤ n)).getLast?.map (·.2)
  let errs := errorLines out
  let mut failed : List (String × String) := []
  for (n, msg) in errs do
    match lawAt n with
    | some l => unless failed.any (·.1 == l) do failed := failed ++ [(l, s!"line {n}: {msg}")]
    | none =>
      IO.FS.removeDirAll tmp
      throw (IO.userError s!"the Lean model does not check outside any proof (line {n}: {msg}); this is a compiler bug")
  -- laws that failed are replaced by `sorry`, so that the rest can be audited
  unless failed.isEmpty do
    let bad := failed.map (·.1)
    let laws2 := parts.laws.map fun (l : LawPart) =>
      if bad.contains l.name then { l with unproved := true } else l
    IO.FS.writeFile (real / "Model.lean") ({ parts with laws := laws2 } : ModelParts).render
    let out2 ← compileModel real
    unless (errorLines out2).isEmpty do
      IO.FS.removeDirAll tmp
      throw (IO.userError s!"the Lean model still fails after removing the failing proofs:\n{out2}")
  IO.FS.writeFile (skel / "Model.lean") (parts.render true)
  let outS ← compileModel skel
  unless (errorLines outS).isEmpty do
    IO.FS.removeDirAll tmp
    throw (IO.userError s!"the Lean model does not check (compiler bug):\n{outS}")
  let audit ← IO.Process.output {
    cmd := ← leanCmd
    args := #["--run", ← findAudit, real.toString, skel.toString] ++
      (laws.map fun (_, lean) => s!"{modelName}.{lean}").toArray }
  IO.FS.removeDirAll tmp
  let alines := audit.stdout.splitOn "\n"
  let extras := alines.filterMap fun l =>
    if l.startsWith "EXTRA " then some (l.drop 6).toString else none
  if audit.exitCode != 0 then
    throw (IO.userError s!"proof audit failed: {audit.stderr}")
  pure (failed, alines, extras)

/-- Serialize a single cached Lean proof verdict as valid JSON. -/
private def cacheEntryJson (e : Entry) : String :=
  Lean.Json.compress (.mkObj [
    ("name", .str e.name),
    ("kind", .str e.kind),
    ("function", match e.function with | some f => .str f | none => .null),
    ("key", .str e.key),
    ("status", .str e.status),
    ("axioms", .arr (e.axioms.map .str).toArray),
    ("message", .str e.message)
  ]) ++ "\n"

/-- Parse a single cached Lean proof verdict from JSON. -/
private def parseCacheEntry (text : String) : Option Entry :=
  match Lean.Json.parse text with
  | .ok j => entryOfJson j
  | .error _ => none

/-- Check every law of `core` with Lean and the audit. Returns the Lean version, manifest
entries, whether Lean was started, and the emitted `ModelParts`. -/
def checkLawsWithParts (core : Core.Program) (cacheDir : System.FilePath) (verify : Bool) :
    IO (String × List Entry × Bool × ModelParts) := do
  let parts ← match modelParts core modelName with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  -- Fast path: if every law is unproved or discharged by Clever's kernel, never start Lean.
  if parts.laws.all (·.unproved) then
    let ver := Lean.versionString
    let ks := keys ver parts
    let entries := ks.map fun k =>
      { name := k.law.name, kind := k.law.kind, function := k.law.function, key := k.key,
        status := "unproven", axioms := [], message := "" : Entry }
    return (ver, entries, false, parts)
  -- without a runnable Lean the cache is still read, under the version clever was built
  -- with (its results were checked by that Lean); a law missing from it then needs Lean
  let found ← leanVersion?
  let ver := match found with
    | .ok v => v
    | .error _ => Lean.versionString
  let ks := keys ver parts
  let entryOf (k : Keyed) (status : String) (axioms : List String) (message : String := "") : Entry :=
    { name := k.law.name, kind := k.law.kind, function := k.law.function, key := k.key,
      status, axioms, message }
  -- unproved laws need no Lean; the others may be in the cache
  let cacheFile (k : Keyed) : System.FilePath := cacheDir / ((k.key.drop 7).toString ++ ".json")
  let mut cached : List (Option Entry) := []
  for k in ks do
    if k.law.unproved then cached := cached ++ [some (entryOf k "unproven" [])]
    else if verify then cached := cached ++ [none]
    else
      let f := cacheFile k
      if ← f.pathExists then
        let text ← IO.FS.readFile f
        let hit := (parseCacheEntry text).bind fun e =>
          if e.key == k.key then some (entryOf k e.status e.axioms e.message) else none
        cached := cached ++ [hit]
      else cached := cached ++ [none]
  if cached.all (·.isSome) then return (ver, cached.filterMap id, false, parts)
  if let .error why := found then throw (IO.userError (leanNotFound why))
  -- Slice `Model.lean` to keep only uncached Lean proofs and their transitive proven dependencies
  -- so already-cached independent Lean theorems are not re-elaborated.
  let cachedProven : Std.HashSet String :=
    (ks.zip cached).foldl (fun s (k, c?) =>
      match c? with
      | some e => if !k.law.unproved && e.status.startsWith "proven" then s.insert k.law.name else s
      | none => s) {}
  let mut keepProofs : Std.HashSet String :=
    (ks.zip cached).foldl (fun s (k, c?) =>
      match c? with
      | none => s.insert k.law.name
      | some _ => if k.law.early && cachedProven.contains k.law.name then s.insert k.law.name else s) {}
  let hasSubstr (hay needle : String) : Bool :=
    !needle.isEmpty && (hay.splitOn needle).length > 1
  let mut changed := true
  while changed do
    changed := false
    for (u, ui) in parts.laws.zipIdx do
      if keepProofs.contains u.name then
        let txt := "\n".intercalate u.proof
        for (d, di) in parts.laws.zipIdx do
          if di < ui && !d.unproved && !d.kernel && !keepProofs.contains d.name &&
              cachedProven.contains d.name then
            if hasSubstr txt d.lean || hasSubstr txt (stripQuotes d.lean) then
              keepProofs := keepProofs.insert d.name
              changed := true
  let slicedParts : ModelParts := { parts with
    laws := parts.laws.map fun l =>
      if l.unproved || l.kernel || keepProofs.contains l.name then l
      else { l with unproved := true } }
  let (failed, alines, extras) ← runModel slicedParts (ks.map fun k => (k.law.name, k.law.lean))
  let mut entries : List Entry := []
  let mut toCache : List (Keyed × Entry) := []
  for (k, c?) in ks.zip cached do
    match c? with
    | some e => entries := entries ++ [e]
    | none =>
      let e :=
        if k.law.unproved then entryOf k "unproven" []
        else if (failed.find? (·.1 == k.law.name)).isSome then
          let msg := ((failed.find? (·.1 == k.law.name)).map (·.2)).getD ""
          entryOf k "failed" [] msg
        else if !extras.isEmpty then
          -- proof text must not declare anything: nothing in this model is trusted then
          entryOf k "failed" [] s!"proof text adds declaration {extras.headD ""}"
        else
          let pfx := s!"LAW {modelName}.{k.law.lean} "
          match alines.find? (·.startsWith pfx) with
          | some l =>
            let rest := (l.drop pfx.length).toString
            if rest.startsWith "ok" then
              let axioms := ((rest.drop 2).toString.splitOn " ").filter (· != "")
              let st := statusOf axioms core
              entryOf k st axioms
                (if st == "failed" then s!"axioms: {" ".intercalate axioms}" else "")
            else entryOf k "failed" [] (rest.drop 4).toString
          | none => entryOf k "failed" [] "not reported by the audit"
      entries := entries ++ [e]
      unless k.law.unproved do
        toCache := toCache ++ [(k, e)]
  -- cache what was freshly decided by Lean
  unless toCache.isEmpty do
    IO.FS.createDirAll cacheDir
    for (k, e) in toCache do
      IO.FS.writeFile (cacheFile k) (cacheEntryJson e)
  pure (ver, entries, true, parts)

/-- Check every law of `core` with Lean and the audit. Returns the manifest entries and
whether Lean was started. -/
def checkLaws (core : Core.Program) (cacheDir : System.FilePath) (verify : Bool) :
    IO (String × List Entry × Bool) := do
  let (ver, entries, ranLean, _) ← checkLawsWithParts core cacheDir verify
  pure (ver, entries, ranLean)

/-- The kernel translation of an entry's statement. -/
def kernelLaw (core : Core.Program) (e : Entry) : Except String Kernel.FromCore.KLaw :=
  if e.kind == "law" then
    match core.findLaw? e.name with
    | some l => Kernel.FromCore.law core l
    | none => .error s!"unknown law {e.name}"
  else match e.function with
    | some f => match (e.name.splitOn ".ensures.").getLast?.bind (·.toNat?) with
      | some k => Kernel.FromCore.ensuresLaw core f k
      | none => .error s!"bad ensures name {e.name}"
    | none => .error s!"bad ensures name {e.name}"

/-- The type of a kernel parameter as Clever source. -/
def kernelTySrc : Kernel.Ty → String
  | .bool => "Bool"
  | .bv w => s!"U{w}"

/-- Translate a Clever expression over the parameters `ps` of a law of `src` (the tactics'
arguments, SPEC-v3 §9.3): the program is elaborated again with the law
`law clever_kernel_expr(ps): (e) == (e)` appended, and the left operand of its claim is the
term. An expression that may trap is refused. `elab_` reads a program's text (see
`kernelEntries`). -/
def elabKernelExpr (src : String) (ps : List (String × Kernel.Ty)) (e : String)
    (elab_ : String → Except String Core.Program := (Driver.frontend ·)) :
    IO (Except String Kernel.FromCore.KT) := do
  let name := "clever_kernel_expr"
  let bs := ", ".intercalate (ps.map fun (n, t) => s!"{n}: {kernelTySrc t}")
  let text := src ++ s!"\nlaw {name}({bs}): ({e}) == ({e})\n"
  match elab_ text with
  | .error err => return .error ((err.splitOn "\n").headD err)
  | .ok core =>
    let core := Core.Hints.erase core
    let some l := core.findLaw? name | return .error "the expression did not elaborate"
    match Kernel.FromCore.law core l with
    | .error m => return .error m
    | .ok kl =>
      match kl.claim with
      | .cmp (w := w) .eq a _ => return .ok ⟨.bv w, a⟩
      | .beq a _ => return .ok ⟨.bool, a⟩
      | _ => return .error "the expression may trap (a lemma argument or a case must not)"

def recExprPrefix : String := "clever_kernel_expr_"

/-- The expression arguments of a script (`use L(e, ..)`, `exact L(e, ..)`, `cases e`,
`induction decreasing e`). -/
def scriptExprs (ts : List Kernel.Tactic) : List String :=
  (ts.flatMap fun t => match t with
    | .use _ as => as
    | .exact _ (some as) => as
    | .cases e => [e]
    | .induction spec => if spec.startsWith "decreasing " then [(spec.drop 11).toString] else []
    | _ => []).eraseDups

/-- The text of a law's parameter list in the source (`law NAME(..)`). -/
def lawParamText (src : String) (name : String) : Option String := do
  let pre := s!"law {name}("
  let parts := src.splitOn pre
  let rest ← parts[1]?
  let mut depth := 1
  let mut out : List Char := []
  for c in rest.toList do
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if depth == 0 then return String.ofList out.reverse
    out := c :: out
  none

/-- The data kernel's view of the scripts' expressions: the program elaborated again with one
helper law per expression, `law clever_kernel_expr_i(<the law's parameters>): { val clever_e =
(e); true }` (`Rec.FromCore.exprM` translates the `val`), and the helpers as (law, expression,
helper name). An expression that does not elaborate is left out (the tactic naming it fails). -/
def recScriptExprs (src : String) (core : Core.Program) (scripts : List (String × List Kernel.Tactic))
    (elab_ : String → Except String Core.Program := (Driver.frontend ·)) :
    IO (Core.Program × List (String × String × String)) := do
  let mut reqs : List (String × String × String × String) := []
  for (n, ts) in scripts do
    let some ps := lawParamText src n | continue
    for e in scriptExprs ts do
      let h := s!"{recExprPrefix}{reqs.length}"
      reqs := reqs ++ [(n, e, h, s!"\nlaw {h}({ps}): \{ val clever_e = ({e}); true }\n")]
  if reqs.isEmpty then return (core, [])
  -- the helpers go at the end of the entry file's own text: in the combined source of a
  -- package build (`Pkg.combine`) the entry file comes first, then the other files and the
  -- entry marker, after which a declaration would belong to no file
  let withHelpers (add : String) : String :=
    let mark := "\n" ++ Pkg.markerPrefix
    match src.splitOn mark with
    | first :: rest@(_ :: _) => first ++ add ++ mark ++ mark.intercalate rest
    | _ => src ++ add
  let all := withHelpers (String.join (reqs.map (·.2.2.2)))
  match elab_ all with
  | .ok c => return (c, reqs.map fun (n, e, h, _) => (n, e, h))
  | .error _ =>
    -- keep the ones that elaborate on their own
    let good := reqs.filter fun (_, _, _, txt) => (elab_ (withHelpers txt)).toOption.isSome
    match elab_ (withHelpers (String.join (good.map (·.2.2.2)))) with
    | .ok c => return (c, good.map fun (n, e, h, _) => (n, e, h))
    | .error _ => return (core, [])

/-- One more than the largest variable of a word term. -/
def wordVars : {t : Kernel.Ty} → Kernel.Tm t → Nat
  | _, .var i _ => i + 1
  | _, .lit .. | _, .blit _ => 0
  | _, .bin _ a b | _, .cmp _ a b | _, .band a b | _, .bor a b | _, .beq a b | _, .assert a b
  | _, .seq a b => max (wordVars a) (wordVars b)
  | _, .not a | _, .cast _ a | _, .extract _ _ a | _, .bnot a => wordVars a
  | _, .ite c a b => max (wordVars c) (max (wordVars a) (wordVars b))

/-- An assignment under which the claim is false or traps, among a few fixed and pseudo-random
ones (edge values, small numbers): then the solver cannot refute its negation, and is not
asked. Only ever skips a solver call that would fail. -/
def quickFalse (t : Kernel.Tm .bool) : Bool := Id.run do
  let n := wordVars t
  if h : n = 0 then return Kernel.den (Lean.RArray.leaf ⟨(0 : BitVec 1)⟩) t != some true else
  let mut seed : Nat := 0x9e3779b97f4a7c15
  for k in [0:24] do
    let vals : Array Nat := (Array.range n).map fun j =>
      match k with
      | 0 => 0 | 1 => 1 | 2 => 2 ^ 128 - 1 | 3 => j | 4 => j + 1 | 5 => 2 ^ 63
      | _ =>
        let h := (seed * (j + 1) * 0x5851f42d4c957f2d + k * 0x14057b7ef767814f) % (2 ^ 128)
        if k % 3 == 0 then h % 8 else if k % 3 == 1 then h % 300 else h
    seed := (seed * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)
    let A : Kernel.Env := Lean.RArray.ofFn (n := n) (fun j => ⟨(BitVec.ofNat 128 (vals[j.val]!))⟩) (by omega)
    if Kernel.den A t != some true then return true
  return false

/-- Laws and `ensures` clauses whose `proof by` text is a Clever proof (SPEC-v3 §9.3): the
Lean model states them as kernel axioms, and here Clever's kernel checks them, in an order
where every law a script names (a lemma) comes first. A law named as a lemma that Lean
proved is added to the kernel's context too (its translation by `fromCore`); the entry
records the lemmas used. `CLEVER_KERNEL_TIMES` prints the solver and kernel times.

Every certificate the kernel accepted is kept in `cacheDir` under the law's key
(`<key>.lrat`, `<key>.<i>.lrat` for the `i`-th `bv` of a script, with `useCache`); a later
run hands it to the kernel, which rechecks it, and starts the solver only if the kernel
rejects it (SPEC-v3 §9.3 K3: the fast, untrusted side is skipped, the kernel's check never
is).

The expressions scripts name are elaborated in `src` with helper laws appended; `elab_` is how
such a text becomes a program. It must give the program `core` was elaborated from: `clever
mutate`, whose programs are changed after parsing, passes a front end that makes the same
change (with the plain one the proofs would be checked against the unchanged program). -/
def kernelEntries (src : String) (core : Core.Program) (entries : List Entry)
    (cacheDir : System.FilePath) (useCache : Bool)
    (elab_ : String → Except String Core.Program := (Driver.frontend ·)) : IO (List Entry) := do
  -- a branch hint means its argument (SPEC-v3 §6.13); the translations see programs without
  let core := Core.Hints.erase core
  -- the scripts
  let mut scripts : List (String × List Kernel.Tactic) := []
  let mut out : Std.HashMap String Entry := {}
  for e in entries do
    match Kernel.route (proofTextOf core e) with
    | .error m => out := out.insert e.name { e with status := "failed", axioms := [], message := m }
    | .ok (.clever ts) => scripts := scripts ++ [(e.name, ts)]
    | .ok _ => pure ()
  -- order: lemmas first (cycles were rejected by the front end; a leftover one fails here)
  let names := scripts.map (·.1)
  let deps (n : String) : List String :=
    ((scripts.lookup n).map Kernel.scriptLaws).getD [] |>.filter names.contains
  let mut order : List String := []
  let mut pending := names
  let mut guard := names.length + 1
  while !pending.isEmpty && guard > 0 do
    guard := guard - 1
    let ready := pending.filter fun n => (deps n).all order.contains
    if ready.isEmpty then break
    order := order ++ ready
    pending := pending.filter (!ready.contains ·)
  for n in pending do
    if let some e := entries.find? (·.name == n) then
      out := out.insert n { e with status := "failed", axioms := [], message := "law cycle through its lemmas" }
  -- the kernel's context: proven laws, by name
  let mut ctx : Array (String × Kernel.FromCore.KLaw) := #[]
  -- Lean-proven laws a script names
  let used := (scripts.flatMap fun (_, ts) => Kernel.scriptLaws ts).eraseDups
  -- the data kernel (SPEC-v3 §9.3 K1): the laws outside the word fragment, in one signature,
  -- with the expressions the scripts name (`recExprsOf`)
  let (core', helpers) ← recScriptExprs src core scripts elab_
  let core' := Core.Hints.erase core'
  -- the `ensures` clauses with Clever proofs, as laws over data too (the word kernel takes
  -- the ones it can state)
  let recEns := core'.funcs.flatMap fun f => (f.ensures.zipIdx.filter fun (e, _) =>
      match Kernel.route e.proof with
      | .ok (.clever _) => true
      | _ => false).map fun (_, k) => (f.name, k)
  -- (only the laws the kernel can use: those with a Clever proof, those a script names (as a
  -- lemma or as an induction's companion), and
  -- the derived instances' laws it proves automatically; a law with no proof, or a Lean one
  -- no script names, would only add its functions to the signature: a law tested by
  -- `clever test` over a whole sort or hash table made the translation run for hours)
  -- (the claims `induction x with L, ..` names for the other enums of a mutual induction)
  let companions := scripts.flatMap fun (_, ts) => ts.flatMap fun
    | .induction x => match x.splitOn " with " with
      | [_, ls] => (ls.splitOn ",").map (·.trim)
      | _ => []
    | _ => []
  let kernelUses (l : Core.Law) : Bool :=
    names.contains l.name || used.contains l.name || companions.contains l.name ||
      l.name.contains '<'
  let (recSig, recRes, recFns, recExprRes, recInvs, invRefused, recMeasures) := Kernel.Rec.FromCore.lawsAndExprsInv core'
    (core'.laws.filter fun l => !l.name.startsWith recExprPrefix && kernelUses l)
    (helpers.filterMap fun (_, _, h) => core'.findLaw? h) recEns
  let recExprsOf (n : String) : List (String × Kernel.Rec.Tm) :=
    helpers.filterMap fun (ln, e, h) =>
      if ln != n then none else
      match recExprRes.lookup h with
      | some (.ok t) => some (e, t)
      | _ => none
  let recSigOk := recSig.ok
  -- the solver's answers, by claim (`simp` asks the same question on many paths)
  let bvMemo ← IO.mkRef (∅ : Std.HashMap String (Option String))
  let recBV (t : Kernel.Tm .bool) : IO (Option String) := do
    let key := toString (repr t)
    if let some r := (← bvMemo.get).get? key then return r
    if quickFalse t then
      bvMemo.modify (·.insert key none)
      return none
    let t0 ← IO.monoMsNow
    -- (a short timeout: `simp` asks many questions it can do without; the answers it needs
    -- come fast)
    let (r, _, _, cert) ← Tactic.proveBV t 4 none
    let ans := if r.isOk then cert else none
    bvMemo.modify (·.insert key ans)
    if (← IO.getEnv "CLEVER_SOLVER_TRACE").isSome then
      IO.eprintln s!"solver: {(← IO.monoMsNow) - t0} ms, {if ans.isSome then "unsat" else "no"}, {(toString (repr t)).length} chars"
    pure ans
  let recCx := { Tactic.Rec.mkCx recSig recFns recBV with
    stmts := recRes.filterMap (fun (n, r) => match r with
      | .ok rl => some (n, rl)
      | .error _ => none)
    invs := recInvs, measures := recMeasures }
  let recLaw? (n : String) : Option Kernel.Rec.FromCore.RLaw :=
    match recRes.lookup n with
    | some (.ok r) => some r
    | _ => none
  -- lemmas nobody wrote, each checked by the kernel: every function that evaluates at every
  -- argument, then the laws of derived instances over enums (`Eq.reflexive<E>`, ..)
  let mut recCtx : Array (String × Kernel.Rec.Law) := #[]
  if recSigOk then recCtx := (← Tactic.Rec.autoTotals recCx).toArray
  if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
    IO.eprintln s!"kernel: automatic lemmas: {", ".intercalate (recCtx.toList.map (·.1))}"
  if recSigOk then
    for e in entries do
      if e.kind == "law" && (proofTextOf core e).isNone && e.name.contains '<' then
        if let some rl := recLaw? e.name then
          if rl.law.tys.any (fun T => match T with | .data _ => true | _ => false) then
            if let some p ← Tactic.Rec.autoProve recCx recCtx.toList rl.law (rl.params.map (·.1)) then
              if Kernel.Rec.checkLaw recSig (recCtx.toList.map (·.2)) rl.law p then
                recCtx := recCtx.push (e.name, rl.law)
                out := out.insert e.name { e with status := kernelStatus, axioms := [], message := "auto (data)" }
  -- Only inject pure Lean-proven laws (NEVER any Lean law whose axioms include a
  -- `Model.kernel.*` axiom, preventing cross-kernel circular proofs).
  let mut leanLemmas : Std.HashMap String (List String) := {}
  let mut blockedLeanLemmas : Std.HashSet String := {}
  for e in entries do
    if used.contains e.name && !names.contains e.name && e.status == "proven" then
      if e.axioms.any isKernelAxiom then
        blockedLeanLemmas := blockedLeanLemmas.insert e.name
      else
        let mut added := false
        if let .ok kl := kernelLaw core e then
          ctx := ctx.push (e.name, kl)
          added := true
        if let some r := recLaw? e.name then
          recCtx := recCtx.push (e.name, r.law)
          added := true
        if added then
          leanLemmas := leanLemmas.insert e.name e.axioms
  -- For each kernel-proven law/invariant, track any Lean-proven lemmas (direct or transitive)
  -- it depends on, so we surface it honestly instead of hiding it as pure `proven (clever kernel)`.
  let mut kernelLeanDeps : Std.HashMap String (List String × List String) := {}
  let leanDepsOf (kDeps : Std.HashMap String (List String × List String)) (lem : List String) :
      List String × List String :=
    let directNames := lem.filter (leanLemmas.contains ·)
    let directAxs := directNames.flatMap fun d => leanLemmas.getD d []
    let transNames := lem.flatMap fun d => (kDeps.getD d ([], [])).1
    let transAxs := lem.flatMap fun d => (kDeps.getD d ([], [])).2
    ((directNames ++ transNames).eraseDups, (directAxs ++ transAxs).eraseDups)
  let formatLemmas (kDeps : Std.HashMap String (List String × List String)) (lem : List String) :
      String :=
    ", ".intercalate (lem.map fun d =>
      if leanLemmas.contains d then s!"{d} (lean)"
      else if !(kDeps.getD d ([], [])).1.isEmpty then s!"{d} (uses lean)"
      else d)
  -- loop invariants (SPEC-v3 §9.7): each is proven before the first law in `order` that is
  -- not a law its scripts name, so that the laws after it can use its exit law
  let invKey (ig : Kernel.Rec.FromCore.InvGen) : String :=
    invariantKey src ig.name ig.start? ig.step?
  let invDeps (ig : Kernel.Rec.FromCore.InvGen) : List String :=
    ([ig.start?, ig.step?].filterMap id).flatMap fun t =>
      match Kernel.parseScript t with
      | .ok ts => Kernel.scriptLaws ts
      | .error _ => []
  let mut invOut : Array Entry := #[]
  for (nm, why) in invRefused do
    let fe : Entry := { name := nm, kind := "invariant", function := some ((nm.splitOn ".invariant.").headD nm),
                        key := "sha256:" ++ Sha256.hexOfString (src ++ nm), status := "failed", message := why }
    invOut := invOut.push fe
  let mut invPending := if recSigOk then recInvs else []
  -- a budget of `simp` steps per law (a planted false law makes `simp` search long)
  let budget := ((← IO.getEnv "CLEVER_SIMP_BUDGET").bind (·.toNat?)).getD 1500
  let withBudget : IO Tactic.Rec.Cx := do
    pure { recCx with steps := some (← IO.mkRef 0), stepLimit := budget }
  for n in order ++ [""] do
    -- the invariants whose scripts' laws are done (all of them before the end)
    let ready := invPending.filter fun ig => n == "" || !(invDeps ig).contains n
    invPending := invPending.filter fun ig => !(ready.any (·.name == ig.name))
    for ig in ready do
      let fail (msg : String) : Entry :=
        { name := ig.name, kind := "invariant", function := some ig.fname,
          key := invKey ig, status := "failed", message := msg }
      let t0 ← IO.monoMsNow
      -- the start, when the loop is reached on every path of its function's body
      let startOk ← match ig.start with
        | none => pure (Except.ok false)
        | some L =>
          match ← (Tactic.Rec.proveStart (← withBudget) recCtx.toList ig L).run with
          | .error m => pure (.error s!"start: {m}")
          | .ok p =>
            if Kernel.Rec.checkLaw recSig (recCtx.toList.map (·.2)) L p then pure (.ok true)
            else pure (.error "start: the kernel rejected the proof")
      if let .error m := startOk then
        invOut := invOut.push (fail m)
        continue
      let startHere := match startOk with | .ok b => b | .error _ => false
      match ← (Tactic.Rec.proveStep (← withBudget) recCtx.toList ig).run with
      | .error m =>
        if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
          IO.eprintln s!"kernel: {ig.name}: step failed after {(← IO.monoMsNow) - t0} ms"
        invOut := invOut.push (fail s!"step: {m}")
      | .ok ps =>
        if !Kernel.Rec.checkLaw recSig (recCtx.toList.map (·.2)) ig.step ps then
          invOut := invOut.push (fail "step: the kernel rejected the proof")
        else
          let stepName := ig.name ++ ".step"
          let ctx1 := recCtx.toList ++ [(stepName, ig.step)]
          match ← (Tactic.Rec.proveExit (← withBudget) ctx1 recCtx.size ig []).run with
          | .error m => invOut := invOut.push (fail s!"exit: {m}")
          | .ok pe =>
            if !Kernel.Rec.checkLaw recSig (ctx1.map (·.2)) ig.exit pe then
              invOut := invOut.push (fail "exit: the kernel rejected the proof")
            else
              recCtx := recCtx.push (stepName, ig.step) |>.push (ig.name, ig.exit)
              let t1 ← IO.monoMsNow
              if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
                IO.eprintln s!"kernel: {ig.name}: invariant proven in {t1 - t0} ms"
              let lem := invDeps ig
              let (lNames, lAxs) := leanDepsOf kernelLeanDeps lem
              unless lNames.isEmpty do
                kernelLeanDeps := kernelLeanDeps.insert ig.name (lNames, lAxs)
              let ok : Entry :=
                { name := ig.name, kind := "invariant", function := some ig.fname,
                  key := invKey ig,
                  status := if lNames.isEmpty then kernelStatus else kernelLeanStatus,
                  axioms := if lNames.isEmpty then [] else lAxs,
                  message := "invariant (data)" ++ (if startHere then "" else ", start where used") ++
                    (if lem.isEmpty then "" else s!"; uses {formatLemmas kernelLeanDeps lem}") }
              invOut := invOut.push ok
    if n == "" then continue
    let some e := entries.find? (·.name == n) | continue
    let some ts := scripts.lookup n | continue
    let blocked := (Kernel.scriptLaws ts).filter (blockedLeanLemmas.contains ·)
    if !blocked.isEmpty then
      let msg := s!"cannot use Lean lemma(s) {", ".intercalate blocked} that depend on Clever kernel axioms"
      out := out.insert n { e with status := "failed", axioms := [], message := msg }
      continue
    match kernelLaw core e with
    | .error m =>
      -- not a law over words alone: the data kernel
      let fail (msg : String) : Entry := { e with status := "failed", axioms := [], message := msg }
      match recRes.lookup n with
      | some (.ok rl) =>
        if !recSigOk then
          out := out.insert n (fail "internal error: the data kernel's signature does not type-check (`clever kernel rec F` shows it)")
        else
          let tt0 ← IO.monoMsNow
          match ← (Tactic.Rec.prove (← withBudget) recCtx.toList rl ts (recExprsOf n)).run with
          | .error m2 =>
            if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
              IO.eprintln s!"kernel: {n}: failed after {(← IO.monoMsNow) - tt0} ms"
            out := out.insert n (fail m2)
          | .ok proof =>
            let t0 ← IO.monoMsNow
            if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
              IO.eprintln s!"kernel: {n}: tactics {t0 - tt0} ms"
            let ok := Kernel.Rec.checkLaw recSig (recCtx.toList.map (·.2)) rl.law proof
            let t1 ← IO.monoMsNow
            if ok then
              recCtx := recCtx.push (n, rl.law)
              if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
                IO.eprintln s!"kernel: {n}: data proof checked in {t1 - t0} ms"
              let lem := Kernel.scriptLaws ts
              let (lNames, lAxs) := leanDepsOf kernelLeanDeps lem
              unless lNames.isEmpty do
                kernelLeanDeps := kernelLeanDeps.insert n (lNames, lAxs)
              let msg := "script (data)" ++ (if lem.isEmpty then "" else s!"; uses {formatLemmas kernelLeanDeps lem}")
              out := out.insert n { e with
                status := if lNames.isEmpty then kernelStatus else kernelLeanStatus,
                axioms := if lNames.isEmpty then [] else lAxs,
                message := msg }
            else out := out.insert n (fail "the kernel rejected the proof")
      | some (.error m2) => out := out.insert n (fail m2)
      | none => out := out.insert n (fail m)
    | .ok kl =>
      let lemmas := (ctx.toList.zip (List.range ctx.size)).map fun ((ln, l), i) =>
        ({ name := ln, idx := i, claim := l.claim, params := l.params } : Tactic.Lemma)
      let bvCount ← IO.mkRef 0
      let times ← IO.mkRef ""
      let runBV (claim : Kernel.Tm .bool) (timeout : Nat) : IO (Except String String) := do
        let i ← bvCount.modifyGet fun i => (i, i + 1)
        let suffix := if i == 0 then "" else s!".{i}"
        let certFile := cacheDir / ((e.key.drop 7).toString ++ suffix ++ ".lrat")
        let cached ← if useCache && (← certFile.pathExists) then
            (some <$> IO.FS.readFile certFile) else pure none
        let (r, ts, tk, cert) ← Tactic.proveBV claim timeout cached
        match r, cert with
        | .ok (), some c =>
          if useCache && cert != cached then
            IO.FS.createDirAll cacheDir
            IO.FS.writeFile certFile c
          let how := if cert == cached then "certificate from the cache" else s!"solver {ts} ms"
          times.modify (· ++ s!" bv#{i}: {claim.sizeUpTo Kernel.FromCore.maxSize} nodes, {how}, kernel {tk} ms;")
          return .ok c
        | .ok (), none => return .error "no certificate"
        | .error m, _ => return .error m
      let cx : Tactic.Cx := {
        params := kl.params, lemmas
        elabExpr := (elabKernelExpr src kl.params · elab_)
        bv := runBV }
      match ← (Tactic.run cx ts kl.claim).run with
      | .error m => out := out.insert n { e with status := "failed", axioms := [], message := m }
      | .ok proof =>
        let t0 ← IO.monoMsNow
        let verdict := Kernel.checkLaw (ctx.toList.map (·.2.claim)) kl.claim proof
        let ok := verdict.isOk
        let t1 ← IO.monoMsNow
        match verdict with
        | .error m => out := out.insert n { e with status := "failed", axioms := [], message := s!"the kernel rejected the proof: {m}" }
        | .ok () =>
          let _ := ok
          ctx := ctx.push (n, kl)
          if let some r := recLaw? n then recCtx := recCtx.push (n, r.law)
          if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
            IO.eprintln s!"kernel: {n}:{← times.get} proof checked in {t1 - t0} ms"
          let lem := (Kernel.scriptLaws ts)
          let (lNames, lAxs) := leanDepsOf kernelLeanDeps lem
          unless lNames.isEmpty do
            kernelLeanDeps := kernelLeanDeps.insert n (lNames, lAxs)
          let tacticLabel := match ts with
            | [.bv _] => "bv"
            | [.linear] => "linear"
            | [.ring] => "ring"
            | [.modp] => "modp"
            | _ => "script"
          let msg := tacticLabel ++ (if lem.isEmpty then "" else s!"; uses {formatLemmas kernelLeanDeps lem}")
          out := out.insert n { e with
            status := if lNames.isEmpty then kernelStatus else kernelLeanStatus,
            axioms := if lNames.isEmpty then [] else lAxs,
            message := msg }
  pure (entries.map (fun e => (out.get? e.name).getD e) ++ invOut.toList)

def describe (e : Entry) : String :=
  let key := s!"[{e.key.take 19}…"
  match e.status with
  | "proven" => s!"proven         {e.name}  {key}; axioms: {", ".intercalate e.axioms}]{if e.message.isEmpty then "" else "; " ++ e.message}"
  | "proven-native" =>
    s!"proven-native  {e.name}  {key}; axioms: {", ".intercalate e.axioms}] (Lean compiler trusted; licenses no assumption)"
  | "unproven" => s!"unproven       {e.name}"
  | "proven (clever kernel)" => s!"proven (clever kernel)  {e.name}  {key}; {e.message}]"
  | "proven (clever kernel + lean)" =>
    s!"proven (clever kernel + lean)  {e.name}  {key}; {e.message}; axioms: {", ".intercalate e.axioms}]"
  | st =>
    if st.startsWith "proven (assuming" then
      s!"{st}  {e.name}  {key}; axioms: {", ".intercalate e.axioms}]"
    else s!"FAILED         {e.name}  {e.message}"

/-- What a manifest licenses and says: the assumptions `accepted` takes from it, and each
entry's name, key and verdict. -/
def manifestClaims (core : Core.Program) (src text : String) :
    List (String × Nat × String) × List (String × String × String) :=
  ((accepted core text src).toOption.getD [],
   (parseManifest text).2.map fun e => (e.name, e.key, e.status))

/-- Why the manifest `text` is not what `clever prove` says of `src` now (`entries`, under
Lean `ver`); `none`: it is. Besides the verdicts, what it licenses must be equal: an edited
message or `source_sha256` changes that alone. -/
def manifestDiff? (core : Core.Program) (file src text ver : String) (entries : List Entry) :
    Option String :=
  let now := manifestText ver file entries (sourceHash src)
  if (parseManifest text).1 == ver && manifestClaims core src text == manifestClaims core src now then
    none
  else some s!"the manifest does not match what Lean {ver} and Clever's kernel report for {file}"

/-- `clever c|wasm|trust --use-proofs M --verify` (SPEC-v1 §11.4): prove every law of `src`
again, without the cache, and compare with the manifest file `m`. -/
def verifyManifest (file src : String) (core : Core.Program) (m : String) : IO (Option String) := do
  let text ← IO.FS.readFile m
  let cacheDir : System.FilePath := "out/proof-cache"
  let (ver, entries, _, parts) ← checkLawsWithParts core cacheDir true
  let entries ← kernelEntries src core entries cacheDir false
  let entries := kernelDeps core parts entries
  pure ((manifestDiff? core file src text ver entries).map (s!"{m}: " ++ ·))

/-- `clever prove F.clv [-o M] [--cache DIR] [--verify M]`. Exit 0 if no law failed, 4 if
one did (and, with `--verify`, if the manifest differs from what Lean says). `after` runs on
the verdicts (`--via lean`, `Clever/Proof/ViaLean.lean`); `false` makes the exit code 4. -/
def cmdProve (file : String) (out cache verifyAgainst : Option String)
    (after : Core.Program → List Entry → IO Bool := fun _ _ => pure true) : IO UInt32 := do
  let src ← Driver.loadSource file
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let cacheDir : System.FilePath := cache.getD "out/proof-cache"
  let (ver, entries, ranLean, parts) ← try
      checkLawsWithParts core cacheDir verifyAgainst.isSome
    catch e => IO.eprintln s!"clever prove: {e}"; return 1
  let entries ← kernelEntries src core entries cacheDir verifyAgainst.isNone
  let entries := kernelDeps core parts entries
  for e in entries do IO.println (describe e)
  IO.println s!"{entries.length} laws; Lean {ver} {if ranLean then "ran" else "was not started (all keys cached)"}"
  let afterOk ← try after core entries
    catch e => IO.eprintln s!"clever prove: {e}"; pure false
  -- `@noabort` obligations (SPEC-v3 §4.3), on the C pipeline with the laws just proven
  let mut noabortOk := true
  if core.funcs.any (·.noabort) then
    let proven := (accepted core (manifestText ver file entries (sourceHash src)) src).toOption.getD []
    match Driver.buildFlow core .c true proven with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok built =>
      let (lines, ok) := Flow.NoAbort.report core built.module
      for l in lines do IO.println l
      noabortOk := ok
  match verifyAgainst with
  | some m =>
    match manifestDiff? core file src (← IO.FS.readFile m) ver entries with
    | none => IO.println s!"manifest verified: {m}"
    | some why => IO.eprintln s!"clever prove: {m}: {why}"; return 4
  | none =>
    let path := out.getD ((file.dropEnd 4).toString ++ ".proofs.json")
    IO.FS.writeFile path (manifestText ver file entries (sourceHash src))
    IO.println s!"wrote {path}"
  return (if entries.any (·.status == "failed") || !noabortOk || !afterOk then 4 else 0)

/-- The `ensures` clauses (and, for the kernel's verdicts, the loop invariants) of `core` a
manifest file proves for the source `src` (`Proof.accepted`). -/
def loadProven (core : Core.Program) (manifest : String) (src : String := "") :
    IO (List (String × Nat × String) × List Entry) := do
  let text ← IO.FS.readFile manifest
  match accepted core text src with
  | .ok ps => pure (ps, (parseManifest text).2)
  | .error e => throw (IO.userError e)

end Clever.Proof
