import Clever.Driver
import Clever.Proof.Key
import Clever.Flow.NoAbort

/-!
# Clever.Proof.Prove — `clever prove` and `clever trust` (SPEC-v1 §11.4, §11.5, §12)

`prove` runs Lean on the model and writes the proof manifest. The verdict is not read from
Lean's output: `tools/proof_audit.lean`, which never imports the model, loads the compiled
model and reports per law whether it is a theorem of its own `L.stmt` and which axioms it
uses, and any declaration the proof text added.

`trust` prints what a build rests on: laws and their status, trap sites remaining and
removed (with the justification), assumptions emitted, and what is assumed about the host.
-/

namespace Clever.Proof

open Clever.Backend.LeanModel (ModelParts LawPart modelParts)

def kernelAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
def nativeAxioms : List String := ["Lean.ofReduceBool", "Lean.trustCompiler"]

/-- The guarded axioms of `pure extern` contracts (SPEC-v3 §4.7), allowed by name:
`<Model>.extern.<f>.ensures_<k>`. -/
def isExternAxiom (a : String) : Bool :=
  match a.splitOn ".extern." with
  | [_, rest] => (rest.splitOn ".ensures_").length == 2
  | _ => false

/-- Status of a law from the audit's axiom list (§11.4). A law that rests on extern
contracts is `proven (assuming extern.f.ensures_k, ...)`, never plain `proven`. -/
def statusOf (axioms : List String) : String :=
  let ext := axioms.filter isExternAxiom
  if !ext.isEmpty && !axioms.contains "sorryAx" &&
      (axioms.filter (!isExternAxiom ·)).all kernelAxioms.contains then
    let names := ext.map fun a => "extern." ++ ((a.splitOn ".extern.").getLast!)
    s!"proven (assuming {", ".intercalate names})"
  else if axioms.contains "sorryAx" then "failed"
  else if axioms.all kernelAxioms.contains then "proven"
  else if axioms.all (fun a => kernelAxioms.contains a || nativeAxioms.contains a) then "proven-native"
  else "failed"

def leanCmd : IO String := do pure ((← IO.getEnv "CLEVER_LEAN").getD "lean")

/-- `4.34.0` from `Lean (version 4.34.0, ...)`. -/
def leanVersion : IO String := do
  let o ← IO.Process.output { cmd := ← leanCmd, args := #["--version"] }
  match o.stdout.splitOn "version " with
  | _ :: rest :: _ => pure ((rest.splitOn ",").headD "unknown").trimAscii.toString
  | _ => throw (IO.userError s!"cannot read the Lean version from `lean --version`: {o.stdout}")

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

/-- Check every law of `core` with Lean and the audit. Returns the manifest entries and
whether Lean was started. -/
def checkLaws (core : Core.Program) (cacheDir : System.FilePath) (verify : Bool) :
    IO (String × List Entry × Bool) := do
  let parts ← match modelParts core modelName with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let ver ← leanVersion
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
        let (_, es) := parseManifest text
        let axioms := (((text.splitOn "\n").findSome? fun l => fieldOf l "axiomlist").getD ""
          |>.splitOn " ").filter (· != "")
        cached := cached ++ [(es.find? (·.key == k.key)).map fun e => entryOf k e.status axioms]
      else cached := cached ++ [none]
  if cached.all (·.isSome) then return (ver, cached.filterMap id, false)
  -- run Lean: the real model and the skeleton (every proof `sorry`)
  let tmp ← IO.FS.createTempDir
  let real := tmp / "real"
  let skel := tmp / "skel"
  IO.FS.createDirAll real
  IO.FS.createDirAll skel
  let text := parts.render
  IO.FS.writeFile (real / "Model.lean") text
  let out ← compileModel real
  -- attribute errors to laws by position: a theorem's text runs to the next theorem
  let lines := text.splitOn "\n"
  let starts := ks.filterMap fun k =>
    (lines.findIdx? (·.startsWith s!"theorem {k.law.lean} :")).map fun i => (i + 1, k.law.name)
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
      (ks.map fun k => s!"{modelName}.{k.law.lean}").toArray }
  IO.FS.removeDirAll tmp
  let alines := audit.stdout.splitOn "\n"
  let extras := alines.filterMap fun l =>
    if l.startsWith "EXTRA " then some (l.drop 6).toString else none
  if audit.exitCode != 0 then
    throw (IO.userError s!"proof audit failed: {audit.stderr}")
  let mut entries : List Entry := []
  for k in ks do
    if k.law.unproved then entries := entries ++ [entryOf k "unproven" []]
    else if (failed.find? (·.1 == k.law.name)).isSome then
      let msg := ((failed.find? (·.1 == k.law.name)).map (·.2)).getD ""
      entries := entries ++ [entryOf k "failed" [] msg]
    else if !extras.isEmpty then
      -- proof text must not declare anything: nothing in this model is trusted then
      entries := entries ++ [entryOf k "failed" []
        s!"proof text adds declaration {extras.headD ""}"]
    else
      let pfx := s!"LAW {modelName}.{k.law.lean} "
      match alines.find? (·.startsWith pfx) with
      | some l =>
        let rest := (l.drop pfx.length).toString
        if rest.startsWith "ok" then
          let axioms := ((rest.drop 2).toString.splitOn " ").filter (· != "")
          let st := statusOf axioms
          entries := entries ++ [entryOf k st axioms
            (if st == "failed" then s!"axioms: {" ".intercalate axioms}" else "")]
        else entries := entries ++ [entryOf k "failed" [] (rest.drop 4).toString]
      | none => entries := entries ++ [entryOf k "failed" [] "not reported by the audit"]
  -- cache what was decided by Lean
  IO.FS.createDirAll cacheDir
  for (k, e) in ks.zip entries do
    unless k.law.unproved do
      IO.FS.writeFile (cacheFile k)
        (e.json ++ "\n" ++ s!"\"axiomlist\": {jsonStr (" ".intercalate e.axioms)}\n")
  pure (ver, entries, true)

def describe (e : Entry) : String :=
  let key := s!"[{e.key.take 19}…"
  match e.status with
  | "proven" => s!"proven         {e.name}  {key}; axioms: {", ".intercalate e.axioms}]"
  | "proven-native" =>
    s!"proven-native  {e.name}  {key}; axioms: {", ".intercalate e.axioms}] (Lean compiler trusted; licenses no assumption)"
  | "unproven" => s!"unproven       {e.name}"
  | st =>
    if st.startsWith "proven (assuming" then
      s!"{st}  {e.name}  {key}; axioms: {", ".intercalate e.axioms}]"
    else s!"FAILED         {e.name}  {e.message}"

/-- `clever prove F.clv [-o M] [--cache DIR] [--verify M]`. Exit 0 if no law failed, 4 if
one did (and, with `--verify`, if the manifest differs from what Lean says). -/
def cmdProve (file : String) (out cache verifyAgainst : Option String) : IO UInt32 := do
  let src ← Driver.loadSource file
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let cacheDir : System.FilePath := cache.getD "out/proof-cache"
  let (ver, entries, ranLean) ← try
      checkLaws core cacheDir verifyAgainst.isSome
    catch e => IO.eprintln s!"clever prove: {e}"; return 1
  for e in entries do IO.println (describe e)
  IO.println s!"{entries.length} laws; Lean {ver} {if ranLean then "ran" else "was not started (all keys cached)"}"
  -- `@noabort` obligations (SPEC-v3 §4.3), on the C pipeline with the laws just proven
  let mut noabortOk := true
  if core.funcs.any (·.noabort) then
    let proven := (accepted core (manifestText ver file entries)).toOption.getD []
    match Driver.buildFlow core .c true proven with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok built =>
      let (lines, ok) := Flow.NoAbort.report core built.module
      for l in lines do IO.println l
      noabortOk := ok
  match verifyAgainst with
  | some m =>
    let (mver, mes) := parseManifest (← IO.FS.readFile m)
    let same := mver == ver && mes.length == entries.length &&
      (mes.zip entries).all fun (a, b) => a.name == b.name && a.key == b.key && a.status == b.status
    if same then IO.println s!"manifest verified: {m}"
    else IO.eprintln s!"clever prove: {m} does not match what Lean {ver} reports for {file}"; return 4
  | none =>
    let path := out.getD ((file.dropEnd 4).toString ++ ".proofs.json")
    IO.FS.writeFile path (manifestText ver file entries)
    IO.println s!"wrote {path}"
  return (if entries.any (·.status == "failed") || !noabortOk then 4 else 0)

/-- The `ensures` clauses of `core` a manifest file proves (`Proof.accepted`). -/
def loadProven (core : Core.Program) (manifest : String) :
    IO (List (String × Nat × String) × List Entry) := do
  let text ← IO.FS.readFile manifest
  match accepted core text with
  | .ok ps => pure (ps, (parseManifest text).2)
  | .error e => throw (IO.userError e)

def reasonName : Flow.TrapReason → String
  | .overflow => "overflow" | .divByZero => "div" | .outOfBounds => "bounds"
  | .badShift => "shift" | .unreachable => "unreachable" | .contract => "precondition"
  | .overlap => "overlap"
  | .measure => "measure"
  | .recMeasure => "recursion measure"
  | .unwrap => "unwrap"
  | .outOfMemory => "memory"

def countBy (xs : List String) : String :=
  let names := xs.eraseDups
  if names.isEmpty then "none"
  else ", ".intercalate (names.map fun n => s!"{n} {(xs.filter (· == n)).length}")

/-- Does Flow code use a signed op (SPEC-v2 §2.4)? Its C relies on clang's two's-complement
conversions and arithmetic `>>`, which the trust report then lists. -/
partial def usesSigned (xs : List Flow.Inst) : Bool := xs.any fun
  | .bin _ op _ _ _ => op.isSigned
  | .sext .. => true
  | .block _ b | .loop _ b => usesSigned b
  | .ite _ t e => usesSigned t || usesSigned e
  | _ => false

/-- `clever trust F.clv [--use-proofs M] [--target c|wasm]`: the trust report (§12). -/
def cmdTrust (file : String) (manifest : Option String) (target : Option String) : IO UInt32 := do
  let src ← Driver.loadSource file
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let (proven, entries) ← match manifest with
    | some m => try loadProven core m catch e => IO.eprintln s!"clever trust: {e}"; return 2
    | none => pure ([], [])
  let t := (target.bind Flow.Target.ofString?).getD .c
  let built ← match Driver.buildFlow core t true proven with
    | .ok b => pure b
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let lawStatus (name : String) (key? : Option String) : String :=
    match key?, entries.find? (·.name == name) with
    | some key, some e =>
      if e.key != key then "not proven (the manifest entry is for other code)"
      else if e.status == "proven-native" then "proven (native: Lean compiler trusted)"
      else e.status
    | _, some e => e.status
    | _, none => if manifest.isSome then "not in the manifest" else "not checked (no manifest)"
  let keyOf (f : String) (k : Nat) : Option String :=
    (proven.find? fun (g, j, _) => g == f && j == k).map (·.2.2)
  for f in core.funcs do
    -- a function with `requires` is the wrapper `f` and the body `f$impl`
    let flows := built.module.funcs.filter fun g => g.name == f.name || g.name == Core.implName f.name
    let remaining := flows.flatMap fun g => (Flow.Optimize.trapSites g.body).map reasonName
    let removed := built.elisions.filter fun e => e.func == f.name || e.func == Core.implName f.name
    let checksOut := removed.filter (·.reason != .contract)
    let discharged := removed.filter (·.reason == .contract)
    let assumed := (built.notes.assumed.filter fun (g, _) =>
      g == f.name || g == Core.implName f.name).map (·.2)
    let notUsed := built.notes.notUsed.filter fun (l, _) =>
      (List.range f.ensures.length).any fun k => l == Core.ensuresName f.name k
    let sched := built.sched.filter fun l =>
      (l.func == f.name || l.func == Core.implName f.name) && l.regions + l.skipped > 0
    if f.ensures.isEmpty && remaining.isEmpty && removed.isEmpty && assumed.isEmpty &&
      sched.isEmpty then continue
    IO.println s!"function {f.name}  ({file}:{f.pos.line})"
    for (e, k) in f.ensures.zipIdx do
      let name := Core.ensuresName f.name k
      IO.println s!"  laws        {name}  {lawStatus name (keyOf f.name k)}  ({e.text})"
    IO.println s!"  checks      remaining      {countBy remaining}"
    unless checksOut.isEmpty do
      IO.println s!"              removed        {countBy (checksOut.map fun e => s!"{reasonName e.reason} ({e.by_})")}"
    unless discharged.isEmpty do
      IO.println s!"  preconds    discharged     {countBy (discharged.map fun e => s!"by {e.by_}")}"
    unless assumed.isEmpty do
      IO.println s!"  assumptions emitted        {"; ".intercalate assumed.eraseDups}"
    for (l, why) in notUsed do
      IO.println s!"              not used       {l}  proven, not used: {why}"
    for l in sched do
      IO.println (s!"  schedule    reordered      {l.regions} regions ({l.items} items), validated" ++
        (if l.skipped > 0 then s!"; {l.skipped} over {Flow.Sched.maxRegion} items left as written" else ""))
  IO.println ""
  -- `@noabort` obligations (SPEC-v3 §4.3)
  for l in (Flow.NoAbort.report core built.module).1 do IO.println l
  for f in core.funcs.filter (·.isExtern) do
    IO.println (s!"assumed     extern {f.name}: its implementation and its result" ++
      (if f.requires.isEmpty then "" else s!" (requires checked at each call: {"; ".intercalate (f.requires.map (·.text))})"))
  -- hardware intrinsics (§8.1): on the C target the instruction stands in for the body
  if t == .c then
    for f in core.funcs do
      if let some i := f.hw.bind Prim.Hw.find? then IO.println (Prim.Hw.trustLine i)
  for f in core.funcs.filter (fun f => f.isExport && f.params.any (·.mode != .own)) do
    IO.println s!"assumed     host of export {f.name}: valid, non-overlapping buffers; discard `&mut` memory (and the wasm instance) after a trap"
  IO.println "noalias     ownership checker (tested), host (assumed)"
  unless built.sched.isEmpty do
    IO.println ("checked     scheduled order (SPEC-v2 §6): every reordered region validated against " ++
      "the dependency table at compile time (tested validator; pure scalar reordering proven)")
  match manifest with
  | some m => IO.println s!"manifest    {m}: not re-verified (run `clever prove --verify {m}`)"
  | none => pure ()
  let signedC := if t == .c && built.module.funcs.any (usesSigned ·.body) then
      "; clang: signed conversion and `>>` are two's complement" else ""
  IO.println ("trusted     Lean's kernel; the Lean model means the same as the interpreter (tested); " ++
    "every compiler pass and printer (tested); clang/LLVM and the linker; the CPU" ++ signedC)
  return 0

end Clever.Proof
