import Clever.Driver
import Clever.Tools.Gen

/-!
# Clever.Tools.Test — `clever test` (SPEC-v1 §11.1)

Runs every law, and every `ensures` law, in the reference interpreter on generated inputs
(`Tools/Gen.lean`) and reports a shrunk counterexample.

**A law as a function.** For tooling only, each law becomes a Core function that returns
`Bool`, added to a copy of the program and lowered with it on the reference path (no
optimizer, no proofs):

* `law L(params): claim` becomes `law$L(params): Bool = claim`. The law passes on an input
  iff the call returns `true`; `false` **or a trap** is a counterexample.
* The `k`-th `ensures` clause of `f` becomes `ensures$f$k(params, old.q.., result..): Bool`.
  An input is run in the three steps of §6.2 and §11.1: (1) and (2) call `f` itself, which
  checks its `requires` and runs the body; if that call **traps the input is discarded**
  (the law only speaks about calls that return). (3) The clause is evaluated on the
  arguments, the returned value and the final `&mut` values; `false` or a trap here is a
  counterexample. If fewer than 1% of the inputs reach step 3 the law is reported
  **untested**.

A law that passes here is *tested*, never *proven* (§1.2 rule 4).

Owner: tooling.
-/

namespace Clever.Tools

open Clever.Core (Ty Value Func Law Param Ensures Program)
open Clever.Flow (Module)

/-- One law the tools can run. -/
structure LawCase where
  /-- `L`, or `f.ensures.k`. -/
  name    : String
  /-- `law` or `ensures`. -/
  kind    : String
  /-- The function an `ensures` law is about, and the clause's index. -/
  func    : Option Func := none
  index   : Nat := 0
  /-- The synthesized Core function that evaluates the claim. -/
  checker : String
  /-- The parameters inputs are generated for (the law's, or the function's). -/
  params  : List Param
  /-- Their types before `String` was erased, when one mentions it (inputs are generated at
  these types, then passed as their bytes). -/
  genTys  : Option (List Ty) := none
  pos     : Clever.Pos := {}
  deriving Inhabited

def lawCheckerName (l : String) : String := "law$" ++ l
def ensuresCheckerName (f : String) (k : Nat) : String := s!"ensures${f}${k}"

/-- `law$L(params): Bool = claim`. -/
def lawChecker (l : Law) : Func :=
  { pos := l.pos, name := lawCheckerName l.name, params := l.params, ret := .bool,
    body := some l.claim }

/-- Parameters that carry the result of `f` into an `ensures` checker, named as Elab names
them inside the clause. -/
def resultParams (f : Func) : List Param :=
  match f.ret with
  | .tuple ts => ts.zipIdx.map fun (t, j) => { name := s!"result.{j}", ty := t }
  | .unit => []
  | t => [{ name := "result", ty := t }]

/-- `ensures$f$k(params, old.q.., result..): Bool = clause`. -/
def ensuresChecker (f : Func) (k : Nat) (e : Ensures) : Func :=
  let olds := (f.params.filter (·.mode == .refMut)).map fun q =>
    { q with name := s!"old.{q.name}", mode := .ref }
  { pos := e.pos, name := ensuresCheckerName f.name k,
    params := f.params ++ olds ++ resultParams f, ret := .bool, body := some e.claim }

/-- The laws of a program, in the order `clever prove` lists them: laws, then `ensures`. -/
def lawCases (p : Program) : List LawCase :=
  p.laws.map (fun l =>
    { name := l.name, kind := "law", checker := lawCheckerName l.name, params := l.params,
      pos := l.pos, genTys := l.hostParams }) ++
  p.funcs.flatMap fun f => f.ensures.zipIdx.map fun (e, k) =>
    { name := Core.ensuresName f.name k, kind := "ensures", func := some f, index := k,
      checker := ensuresCheckerName f.name k, params := f.params, pos := e.pos }

/-- A program with its law checkers, lowered for the reference interpreter. -/
structure Harness where
  /-- The program as written. -/
  source : Program
  /-- The program plus one checker function per law. -/
  core   : Program
  module : Module
  cases  : List LawCase
  gen    : GenEnv
  /-- Instruction budget of one call. -/
  fuel   : Nat := 50000000

def Harness.build (p : Program) (fuel : Nat := 50000000) : Except String Harness := do
  let checkers := p.laws.map lawChecker ++
    p.funcs.flatMap fun f => f.ensures.zipIdx.map fun (e, k) => ensuresChecker f k e
  let core := { p with funcs := p.funcs ++ checkers }
  let module ← Driver.toFlow core .interp
  pure { source := p, core, module, cases := lawCases p, gen := GenEnv.ofProgram p, fuel }

/-- Run `fn` in the reference interpreter. -/
def Harness.call (h : Harness) (fn : String) (args : List Value) :
    Except String Flow.Interp.RunResult :=
  Flow.Interp.runFunctionWith { fuel := h.fuel } h.core h.module fn args

/-- What one input says about a law. -/
inductive Verdict where
  | pass
  /-- `ensures` only: the call did not return (a `requires` failed or the body trapped). -/
  | discard
  /-- A counterexample; `shown` are extra `name = value` lines (the result of the call). -/
  | fail (why : String) (shown : List (String × Value))
  deriving Inhabited

/-- A `&mut` slice comes back as an array of the same length. -/
private def likeParam (p : Param) (v : Value) : Value :=
  match p.ty, v with
  | .slice e, .array _ xs => .slice e xs
  | _, v => v

def Harness.runCase (h : Harness) (c : LawCase) (args : List Value) : Except String Verdict := do
  let judge (r : Flow.Interp.RunResult) (shown : List (String × Value)) : Verdict :=
    match r.outcome with
    | .ok (.bool true) => .pass
    | .ok _ => .fail "claim is false" shown
    | .error reason => .fail s!"evaluating the claim traps ({reason})" shown
  match c.func with
  | none => pure (judge (← h.call c.checker args) [])
  | some f =>
    let r ← h.call f.name args
    match r.outcome with
    | .error _ => pure .discard
    | .ok v =>
      let finals := (f.params.zip args).map fun (p, a) =>
        if p.mode == .refMut then ((r.mutated.lookup p.name).map (likeParam p)).getD a else a
      let olds := (f.params.zip args).filterMap fun (p, a) =>
        if p.mode == .refMut then some a else none
      let results := match f.ret, v with
        | .tuple _, .tuple vs => vs
        | .unit, _ => []
        | _, v => [v]
      let shown := ((resultParams f).map (·.name)).zip results ++
        r.mutated.map fun (n, x) => (s!"{n} (at exit)", x)
      pure (judge (← h.call c.checker (finals ++ olds ++ results)) shown)

/-- The outcome of testing one law. -/
structure LawResult where
  name     : String
  kind     : String
  /-- `ok`, `fail`, `untested` or `error`. -/
  status   : String
  /-- Inputs run. -/
  inputs   : Nat := 0
  /-- Inputs on which the claim was evaluated (all of them for a plain law). -/
  accepted : Nat := 0
  why      : String := ""
  /-- The shrunk counterexample: parameters, then what the call returned. -/
  cex      : List (String × Value) := []
  deriving Inhabited

/-- A generated value fitted to the type the erased program takes (`Strings.erase` turns
`String` into `Bytes` in signatures and type arguments, while records and enums keep their
`String` fields): a `String` where `Bytes` is expected becomes its bytes. -/
partial def fitTo (env : Core.RecordEnv) (t : Ty) (v : Value) : Value :=
  match t, v with
  | .buf (.uint .w8), .str bs => .buf (.uint .w8) (bs.map (.uint .w8 ·))
  | .buf e, .buf _ xs => .buf e (xs.map (fitTo env e))
  | .array e _, .array _ xs => .array e (xs.map (fitTo env e))
  | .record r, .record _ xs => match env.find? r with
    | some d => .record r ((xs.zip d.fields).map fun (x, f) => fitTo env f.ty x)
    | none => v
  | t@(.adt ..), .variant _ vn xs => match env.enumDef? t with
    | some d => match d.variant? vn with
      | some (_, vd) => .variant t vn ((xs.zip vd.fields).map fun (x, f) => fitTo env f.ty x)
      | none => v
    | none => v
  | _, v => v

/-- Test one law on the edge inputs and `n` random inputs of `seed`. -/
def Harness.testLaw (h : Harness) (c : LawCase) (n seed : Nat) : LawResult := Id.run do
  let base : LawResult := { name := c.name, kind := c.kind, status := "ok" }
  let tys := c.genTys.getD (c.params.map (·.ty))
  if let some (p, t) := (c.params.zip tys).find? fun (_, t) => !h.gen.canGen t then
    return { base with status := "untested"
                       why := s!"no generator for parameter `{p.name}: {t}`" }
  let inputs := if c.params.isEmpty then [[]] else h.gen.inputs tys n seed
  -- a generated `String` is passed as its bytes (the program sees `Bytes`, `Strings.erase`);
  -- shrinking works on the strings (whose characters it leaves alone)
  let env := h.core.recordEnv
  let run (a : List Value) := h.runCase c ((c.params.zip a).map fun (q, x) => fitTo env q.ty x)
  let mut ran := 0
  let mut accepted := 0
  for args in inputs do
    ran := ran + 1
    match run args with
    | .error e => return { base with status := "error", inputs := ran, accepted, why := e }
    | .ok .pass => accepted := accepted + 1
    | .ok .discard => pure ()
    | .ok (.fail ..) =>
      let bad (a : List Value) : Bool := match run a with
        | .ok (.fail ..) => true
        | _ => false
      let small := shrink bad args
      let (why, shown) := match run small with
        | .ok (.fail w s) => (w, s)
        | _ => ("claim is false", [])
      return { base with status := "fail", inputs := ran, accepted := accepted + 1, why,
                         cex := (c.params.map (·.name)).zip small ++ shown }
  if accepted * 100 < ran then
    return { base with status := "untested", inputs := ran, accepted,
                       why := s!"requires too narrow for random testing ({accepted} of {ran} accepted)" }
  return { base with inputs := ran, accepted }

/-- Test every law (or only `only`). -/
def Harness.testAll (h : Harness) (n seed : Nat) (only : Option String := none) : List LawResult :=
  (h.cases.filter fun c => only.all (· == c.name)).map (h.testLaw · n seed)

/-- The report lines of one law (SPEC-v1 §11.1). -/
def LawResult.lines (r : LawResult) (file : String) (n seed : Nat) : List String :=
  match r.status with
  | "ok" =>
    [if r.kind == "ensures" && r.accepted != r.inputs then
       s!"ok law {r.name} ({r.inputs} inputs, {r.accepted} returned)"
     else s!"ok law {r.name} ({r.inputs} inputs)"]
  | "fail" =>
    [s!"FAIL law {r.name}: {r.why}"] ++ r.cex.map (fun (x, v) => s!"  {x} = {v.render}") ++
    [s!"  rerun: clever test {file} --law {r.name} --seed {seed} --n {n}"]
  | "untested" => [s!"untested law {r.name}: {r.why}"]
  | _ => [s!"error law {r.name}: {r.why}"]

def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c.toNat < 32 then " " else c.toString) ++ "\""

def LawResult.json (r : LawResult) : String :=
  let cex := ", ".intercalate (r.cex.map fun (x, v) => s!"{jsonStr x}: {jsonStr v.render}")
  "{ " ++ ", ".intercalate
    ([s!"\"name\": {jsonStr r.name}", s!"\"kind\": {jsonStr r.kind}",
      s!"\"status\": {jsonStr r.status}", s!"\"inputs\": {r.inputs}",
      s!"\"accepted\": {r.accepted}"] ++
     (if r.why.isEmpty then [] else [s!"\"message\": {jsonStr r.why}"]) ++
     (if r.cex.isEmpty then [] else ["\"counterexample\": { " ++ cex ++ " }"])) ++ " }"

/-- `clever test F.clv [--law NAME] [--n 1000] [--seed S] [--json]`. Exit 0 if no law
fails, 4 if one does, 2 if a law could not be run at all. -/
def cmdTest (file : String) (law : Option String) (n seed : Nat) (json : Bool) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  let h ← match Driver.frontend src >>= (Harness.build ·) with
    | .ok h => pure h
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  if let some l := law then
    unless h.cases.any (·.name == l) do
      IO.eprintln s!"clever test: {file} has no law named `{l}`"
      return 2
  let results := h.testAll n seed law
  if json then
    IO.println ("{ \"source\": " ++ jsonStr file ++ s!", \"seed\": {seed}, \"n\": {n},\n  \"laws\": [\n    " ++
      ",\n    ".intercalate (results.map (·.json)) ++ " ] }")
  else
    for r in results do
      for l in r.lines file n seed do IO.println l
    let count (s : String) := (results.filter (·.status == s)).length
    IO.println (s!"{results.length} laws: {count "ok"} ok, {count "fail"} failed, " ++
      s!"{count "untested"} untested" ++
      (if count "error" > 0 then s!", {count "error"} could not be run" else "") ++
      " (tested, not proven)")
  if results.any (·.status == "fail") then return 4
  if results.any (·.status == "error") then return 2
  return 0

end Clever.Tools
