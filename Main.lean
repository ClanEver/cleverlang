import Clever

/-!
# `clever` CLI

```
clever check F                 parse + elaborate + ownership check; prints `ok`
clever run F fn args...        run `fn` in the reference interpreter (args: see Driver)
clever c F [-o out.c]          emit C (stdout if no -o)
clever wasm F -o out.wasm      emit a wasm binary (-o required)
clever lean F [-o Model.lean]  emit the Lean model (namespace = output file stem, or Model)
clever wgsl F [-o out.wgsl]    emit WGSL
clever ast F | core F | flow F [--target T]   debug dumps (Repr)
```
Exit codes: 0 success; 1 compile error; 2 usage / IO error; 3 `run` trapped
(the trap line is still printed on stdout).
-/

open Clever

def usage : String :=
"usage:
  clever check F
  clever run F fn args...
  clever c F [-o out.c]
  clever wasm F -o out.wasm
  clever lean F [-o Model.lean]
  clever wgsl F [-o out.wgsl]
  clever ast F | clever core F | clever flow F [--target c|wasm|wgsl|interp]"

/-- Split `-o path` / `--target t` options from positional arguments. -/
def parseOpts (args : List String) : List String × Option String × Option String :=
  go args [] none none
where
  go : List String → List String → Option String → Option String →
      List String × Option String × Option String
    | "-o" :: p :: rest, pos, _, t => go rest pos (some p) t
    | "--target" :: t :: rest, pos, o, _ => go rest pos o (some t)
    | a :: rest, pos, o, t => go rest (pos ++ [a]) o t
    | [], pos, o, t => (pos, o, t)

def readSource (file : String) : IO (Option String) := do
  try
    return some (← IO.FS.readFile file)
  catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return none

def writeText (out : Option String) (s : String) : IO UInt32 := do
  match out with
  | some p => IO.FS.writeFile p s
  | none => IO.print s
  return 0

def reportError (file : String) (e : String) : IO UInt32 := do
  IO.eprintln (Driver.formatError file e)
  return 1

/-- Module name for the Lean model: the output file's stem, default `Model`. -/
def leanModuleName (out : Option String) : String :=
  match out with
  | some p => (System.FilePath.mk p).fileStem.getD "Model"
  | none => "Model"

def withSource (file : String) (k : String → IO UInt32) : IO UInt32 := do
  match ← readSource file with
  | none => return 2
  | some src => k src

/-- Emit text produced by a compile function, or report its error. -/
def emitWith (file : String) (out : Option String) (k : String → Except String String) :
    IO UInt32 :=
  withSource file fun src => do
    match k src with
    | .ok s => writeText out s
    | .error e => reportError file e

def cmdCheck (file : String) : IO UInt32 :=
  withSource file fun src => do
    match Driver.frontend src with
    | .ok core =>
      IO.println s!"ok: {core.funcs.length} functions, {core.laws.length} laws"
      return 0
    | .error e => reportError file e

def cmdRun (file fnName : String) (args : List String) : IO UInt32 :=
  withSource file fun src => do
    match Driver.run src fnName args with
    | .ok r =>
      IO.println r.render
      return (if r.outcome matches .ok _ then 0 else 3)
    | .error e => reportError file e

def cmdWasm (file : String) (out : Option String) : IO UInt32 :=
  withSource file fun src => do
    let some p := out
      | IO.eprintln "clever wasm: -o out.wasm is required"; return 2
    match Driver.compileWasm src with
    | .ok bytes => IO.FS.writeBinFile p bytes; return 0
    | .error e => reportError file e

def main (argv : List String) : IO UInt32 := do
  let (pos, out, target) := parseOpts argv
  match pos with
  | ["check", file] => cmdCheck file
  | "run" :: file :: fnName :: args => cmdRun file fnName args
  | ["c", file] => emitWith file out Driver.compileC
  | ["wasm", file] => cmdWasm file out
  | ["lean", file] => emitWith file out (Driver.compileLean · (leanModuleName out))
  | ["wgsl", file] => emitWith file out Driver.compileWGSL
  | ["ast", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.parse src)}\n"
  | ["core", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.frontend src)}\n"
  | ["flow", file] =>
    let t := (target.bind Flow.Target.ofString?).getD .interp
    emitWith file out fun src => do
      return s!"{repr (← Driver.toFlow (← Driver.frontend src) t)}\n"
  | _ =>
    IO.eprintln usage
    return 2
