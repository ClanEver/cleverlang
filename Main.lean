import Clever

/-!
# `clever` CLI

```
clever check F                 parse + elaborate + ownership check; prints `ok`
clever run F fn args...        run `fn` in the reference interpreter (args: see Driver)
clever run F fn args... --target c|wasm [--no-opt]
                               interpret the Flow that target's backend prints instead
clever c F [-o out.c]          emit C (stdout if no -o)
clever wasm F -o out.wasm      emit a wasm binary (-o required) by the LLVM route: wasm32 C
                               (`wasm-c`) linked with clang (`CLEVER_CC`, else the first clang
                               found with the wasm32 target); `CLEVER_WASM_CFLAGS` replaces the
                               default `-O3`. `--via-c` names this route explicitly.
clever wasm F -o out.wasm --direct
                               the reference route: Clever's own wasm binary emitter, no clang.
                               Same exports, imports, ABI and wasm feature set; slower code.
clever wasm-c F [-o out.c]     emit the freestanding wasm32 C of the LLVM route
clever lean F [-o Model.lean] [--calls CALLS]
                               emit the Lean model (namespace = output file stem, or Model);
                               with --calls, append an `#eval` per line `fn args...` of CALLS
                               that prints `>>> fn args...` and the call's `clever run` output
clever wgsl F [-o out.wgsl]    emit WGSL
clever ast F | core F | flow F [--target T]   debug dumps (Repr)
```
`c`, `wasm`, `wasm-c`, `wgsl` and `flow` run `Flow.Optimize` unless `--no-opt` is given;
`--no-opt` restores the unoptimized lowering. `run` (the reference interpreter) and `lean` never
optimize; `run --target c|wasm` interprets the optimized Flow of that target, as a check.
Exit codes: 0 success; 1 compile error; 2 usage / IO error (including a failing clang);
3 `run` trapped
(the trap line is still printed on stdout).
-/

open Clever

def usage : String :=
"usage:
  clever check F
  clever run F fn args... [--target c|wasm [--no-opt]]
  clever c F [-o out.c] [--no-opt]
  clever wasm F -o out.wasm [--no-opt] [--direct | --via-c]
  clever wasm-c F [-o out.c] [--no-opt]
  clever lean F [-o Model.lean] [--calls CALLS]
  clever wgsl F [-o out.wgsl] [--no-opt]
  clever ast F | clever core F | clever flow F [--target c|wasm|wgsl|interp] [--no-opt]"

/-- Options given anywhere on the command line. -/
structure Opts where
  out : Option String := none
  target : Option String := none
  calls : Option String := none
  /-- Run `Flow.Optimize` for the C, wasm and WGSL paths (`--no-opt` clears it). -/
  optimize : Bool := true
  /-- `clever wasm` through wasm32 C and clang (`--via-c`, the default route). -/
  viaC : Bool := false
  /-- `clever wasm` through the direct reference emitter instead (`--direct`). -/
  direct : Bool := false

/-- Split `-o path` / `--target t` / `--calls file` / `--no-opt` / `--via-c` / `--direct` options from
positional arguments. -/
def parseOpts (args : List String) : List String × Opts :=
  go args [] {}
where
  go : List String → List String → Opts → List String × Opts
    | "-o" :: p :: rest, pos, o => go rest pos { o with out := some p }
    | "--target" :: t :: rest, pos, o => go rest pos { o with target := some t }
    | "--calls" :: f :: rest, pos, o => go rest pos { o with calls := some f }
    | "--no-opt" :: rest, pos, o => go rest pos { o with optimize := false }
    | "--via-c" :: rest, pos, o => go rest pos { o with viaC := true }
    | "--direct" :: rest, pos, o => go rest pos { o with direct := true }
    | a :: rest, pos, o => go rest (pos ++ [a]) o
    | [], pos, o => (pos, o)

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

def cmdRun (file fnName : String) (args : List String) (target : Option String)
    (optimize : Bool) : IO UInt32 :=
  withSource file fun src => do
    let t ← match target with
      | none => pure Flow.Target.interp
      | some s => match Flow.Target.ofString? s with
        | some t => pure t
        | none => IO.eprintln s!"clever run: unknown target {s}"; return 2
    match Driver.run src fnName args t optimize with
    | .ok r =>
      IO.println r.render
      return (if r.outcome matches .ok _ then 0 else 3)
    | .error e => reportError file e

/-- `clever wasm --direct`: the reference wasm binary emitter (`Driver.compileWasm`). -/
def cmdWasmDirect (file : String) (out : Option String) (optimize : Bool) : IO UInt32 :=
  withSource file fun src => do
    let some p := out
      | IO.eprintln "clever wasm: -o out.wasm is required"; return 2
    match Driver.compileWasm src optimize with
    | .ok bytes => IO.FS.writeBinFile p bytes; return 0
    | .error e => reportError file e

/-- Does `cc --print-targets` list wasm32? -/
def hasWasm32 (cc : String) : IO Bool := do
  try
    let o ← IO.Process.output { cmd := cc, args := #["--print-targets"] }
    return o.exitCode == 0 && (o.stdout.splitOn "wasm32").length > 1
  catch _ => return false

/-- clang for the LLVM wasm route: `CLEVER_CC` if set, else the first candidate whose
`--print-targets` lists wasm32 (Homebrew's LLVM first, which ships wasm-ld). -/
def findWasmCC : IO (Option String) := do
  if let some cc ← IO.getEnv "CLEVER_CC" then
    if cc != "" then return some cc
  for cc in ["/opt/homebrew/opt/llvm/bin/clang", "/usr/local/opt/llvm/bin/clang", "clang"] do
    if ← hasWasm32 cc then return some cc
  return none

/-- `clever wasm` (the default route, also `--via-c`): wasm32 C (`Driver.compileWasmC`)
written to a temporary file and linked by clang with `Driver.wasmCFlags`. -/
def cmdWasmViaC (file : String) (out : Option String) (optimize : Bool) : IO UInt32 :=
  withSource file fun src => do
    let some p := out
      | IO.eprintln "clever wasm: -o out.wasm is required"; return 2
    match Driver.compileWasmC src optimize with
    | .error e => reportError file e
    | .ok csrc =>
      let some cc ← findWasmCC
        | IO.eprintln ("clever wasm: no clang with the wasm32 target found; set CLEVER_CC, " ++
            "or pass --direct for the reference emitter")
          return 2
      let opt := match ← IO.getEnv "CLEVER_WASM_CFLAGS" with
        | some s => (s.splitOn " ").filter (· != "")
        | none => Driver.wasmCOptFlags
      let (h, tmp) ← IO.FS.createTempFile
      try
        h.putStr csrc
        h.flush
        let args := Driver.wasmCFlags ++ opt ++ ["-x", "c", tmp.toString, "-o", p]
        let r ← IO.Process.output { cmd := cc, args := args.toArray }
        unless r.stderr.isEmpty do IO.eprint r.stderr
        if r.exitCode != 0 then
          IO.eprintln s!"clever wasm: {cc} failed (exit {r.exitCode})"
          return 2
        return 0
      catch e =>
        IO.eprintln s!"clever wasm: cannot run {cc}: {e}"
        return 2
      finally
        try IO.FS.removeFile tmp catch _ => pure ()

def cmdLean (file : String) (out calls : Option String) : IO UInt32 := do
  let name := leanModuleName out
  match calls with
  | none => emitWith file out (Driver.compileLean · name)
  | some cf =>
    let some text ← readSource cf | return 2
    emitWith file out (Driver.compileLeanWithCalls · name (text.splitOn "\n"))

def main (argv : List String) : IO UInt32 := do
  let (pos, { out, target, calls, optimize, viaC, direct }) := parseOpts argv
  match pos with
  | ["check", file] => cmdCheck file
  | "run" :: file :: fnName :: args => cmdRun file fnName args target optimize
  | ["c", file] => emitWith file out (Driver.compileC · optimize)
  | ["wasm", file] =>
    if viaC && direct then
      IO.eprintln "clever wasm: --via-c and --direct are mutually exclusive"
      return 2
    else if direct then cmdWasmDirect file out optimize
    else cmdWasmViaC file out optimize
  | ["wasm-c", file] => emitWith file out (Driver.compileWasmC · optimize)
  | ["lean", file] => cmdLean file out calls
  | ["wgsl", file] => emitWith file out (Driver.compileWGSL · optimize)
  | ["ast", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.parse src)}\n"
  | ["core", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.frontend src)}\n"
  | ["flow", file] =>
    let t := (target.bind Flow.Target.ofString?).getD .interp
    emitWith file out fun src => do
      return s!"{repr (← Driver.toFlow (← Driver.frontend src) t optimize)}\n"
  | _ =>
    -- commands of the other implementers (SPEC-v1 §2 F5): they see the raw arguments
    match Cli.Vector.dispatch argv with
    | some act => act
    | none =>
      match Cli.Safety.dispatch argv with
      | some act => act
      | none =>
        IO.eprintln usage
        for l in Cli.Vector.usage ++ Cli.Safety.usage do IO.eprintln ("  " ++ l)
        return 2
