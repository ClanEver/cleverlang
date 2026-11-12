import Clever

/-!
# `clever` CLI

```
clever check F                 parse + elaborate + ownership check; prints `ok`
clever run F fn args...        run `fn` in the interpreter (args: see Driver)
clever run ... --interp=spec   run it in the reference interpreter (default: the fast one,
                               SPEC-v3 §6.11); `check`: the reference's result, after comparing
                               the fast one's with it (outcome, memory, steps, heap, output);
                               `fast-only`: no fallback to the reference. --stats prints
                               instructions, time and ns per instruction on standard error
clever run F --calls CALLS     every `fn args...` line of CALLS, the program compiled once; per
                               call a header `>>> CODE NOUT NERR` then the lines `clever run F fn
                               args...` prints on stdout and stderr (CODE: its exit code)
clever run F fn args... --target c|wasm|js [--no-opt]
                               interpret the Flow that target's backend prints instead
                               (`js`: the module legalized for `w32`, SPEC-v3 §11.1)
clever c F [-o out.c]          emit C (stdout if no -o)
clever c F --count-checks      the counting build (SPEC-v2 §7.3): a 64-bit counter before every
                               guard and at every function entry, written at exit to
                               clever-counts.json (or $CLEVER_COUNTS); never for timing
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
clever js F [-o out.mjs]       emit an ES module (SPEC-v3 §11.2)
clever wgsl F                  fails: WGSL is not built in v3 (SPEC-v3 §5.8)
clever ast F | core F | flow F [--target T]   debug dumps (Repr)
clever expand F                the program's source: for a file of a package (SPEC-v3 §8.1), the
                               entry file and every other file of its build after a marker line
```
`c`, `wasm`, `wasm-c`, `js` and `flow` run `Flow.Optimize` unless `--no-opt` is given;
`--no-opt` restores the unoptimized lowering. `--opt-off P1,P2,...` turns off optimizer phases
(`inline`, `fold`, `facts`, `linear`, `promote`, `expand`, `sched`; SPEC-v2 §7.2): it can keep
checks a phase would have removed, never drop one. `run` (the reference interpreter) and `lean` never
optimize; `run --target c|wasm` interprets the optimized Flow of that target, as a check.
Exit codes: 0 success; 1 compile error; 2 usage / IO error (including a failing clang);
3 `run` trapped
(the trap line is still printed on stdout).
-/

open Clever

def usage : String :=
"usage:
  clever check F
  clever run F fn args... [--target c|wasm|js [--no-opt]] [--interp=fast|spec] [--stats]
  clever run F --calls CALLS [--target c|wasm|js [--no-opt]] [--interp=fast|spec]
  clever c F [-o out.c] [--no-opt] [--opt-off P1,P2,...] [--count-checks]
  clever wasm F -o out.wasm [--no-opt] [--opt-off P1,P2,...] [--direct | --via-c]
  clever wasm-c F [-o out.c] [--no-opt]
    c, wasm, wasm-c: [--caps=host] [--trap=return] [--heap=host (wasm)]
  clever c F --exe -o prog [--link host.c ...]    a native executable of main(io: Io)
  clever run F main [--clock T] [--seed S]       main(io: Io) on this process's input
      [--root DIR] [--net FILE] [-- ARGS...]       its file system, network oracle, arguments
  clever lean F [-o Model.lean] [--calls CALLS]
  clever js F [-o out.mjs] [--no-opt] [--opt-off P1,P2,...]
  clever ast F | clever core F | clever flow F [--target c|wasm|w32|interp] [--no-opt]
  clever expand F
    --opt-off phases: inline, fold, facts, linear, promote, expand, sched (SPEC-v2 §7.2)"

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
  /-- `--use-proofs M`: the proof manifest whose proven `ensures` clauses the optimized
  pipeline may assume (SPEC-v1 §6.4, §11.4). -/
  useProofs : Option String := none
  /-- `--check-elisions` (SPEC-v2 §1.7): keep every guard the linear engine removes as an
  assumption that a test build checks. -/
  checkElisions : Bool := false
  /-- `--count-checks` (SPEC-v2 §7.3): the counting build of `clever c`. -/
  countChecks : Bool := false
  /-- `--opt-off P1,P2,...` (SPEC-v2 §7.2): optimizer phases to turn off. -/
  optOff : List String := []
  /-- `--seed S` (SPEC-v3 §10.3): the seed of the deterministic task scheduler. -/
  seed : Nat := 0
  /-- `--caps=host`, `--trap=return`, `--heap=host` (SPEC-v3 §2.4, §4.6): a build for a
  long-running host (`clever c`, `clever wasm`, `clever wasm-c`). -/
  host : Backend.C.HostOpts := {}
  /-- `--clock T` (SPEC-v3 §4.4): the first reading of the interpreter's clock. -/
  clock : Nat := 0
  /-- `--root DIR` (`clever run F main`): the directory the run's `Fs` is confined to. -/
  root : Option String := none
  /-- `--net FILE` (`clever run F main`): the network oracle, one peer per line. -/
  net : Option String := none
  /-- The program's arguments, after `--` (`clever run F main -- a b`). -/
  progArgs : List String := []
  /-- `--exe` (SPEC-v3 §4.5): `clever c` builds a native executable of `main(io: Io)`. -/
  exe : Bool := false
  /-- `--link F` (with `--exe`): more C sources or objects for `$CC`, such as the host of a
  `--caps=host` capability. -/
  links : List String := []
  /-- `--interp=fast|spec` (SPEC-v3 §6.11): the engine of `clever run`; `spec` is the reference
  interpreter (`Clever/Flow/Interp.lean`). -/
  interp : Option String := none
  /-- `--stats` (with `clever run`): print the instructions executed, the time and the time
  per instruction on standard error. -/
  stats : Bool := false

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
    | "--use-proofs" :: m :: rest, pos, o => go rest pos { o with useProofs := some m }
    | "--check-elisions" :: rest, pos, o => go rest pos { o with checkElisions := true }
    | "--count-checks" :: rest, pos, o => go rest pos { o with countChecks := true }
    | "--caps=host" :: rest, pos, o => go rest pos { o with host := { o.host with caps := true } }
    | "--caps=model" :: rest, pos, o => go rest pos { o with host := { o.host with caps := false } }
    | "--trap=return" :: rest, pos, o => go rest pos { o with host := { o.host with trapReturn := true } }
    | "--trap=abort" :: rest, pos, o => go rest pos { o with host := { o.host with trapReturn := false } }
    | "--heap=host" :: rest, pos, o => go rest pos { o with host := { o.host with heapHost := true } }
    | "--heap=builtin" :: rest, pos, o => go rest pos { o with host := { o.host with heapHost := false } }
    | "--clock" :: s :: rest, pos, o =>
      go rest pos { o with clock := (Driver.parseNat? s).getD o.clock }
    | "--exe" :: rest, pos, o => go rest pos { o with exe := true }
    | "--root" :: d :: rest, pos, o => go rest pos { o with root := some d }
    | "--net" :: f :: rest, pos, o => go rest pos { o with net := some f }
    | "--" :: rest, pos, o => (pos, { o with progArgs := rest })
    | "--stats" :: rest, pos, o => go rest pos { o with stats := true }
    | "--link" :: f :: rest, pos, o => go rest pos { o with links := o.links ++ [f] }
    | "--seed" :: s :: rest, pos, o =>
      go rest pos { o with seed := (Driver.parseNat? s).getD o.seed }
    | "--opt-off" :: ps :: rest, pos, o =>
      go rest pos { o with optOff := o.optOff ++ (ps.splitOn ",").filter (· != "") }
    | a :: rest, pos, o =>
      if a.startsWith "--interp=" then go rest pos { o with interp := some (a.drop 9).toString }
      else go rest (pos ++ [a]) o
    | [], pos, o => (pos, o)

def readSource (file : String) : IO (Option String) := do
  try
    return some (← Driver.loadSource file)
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

/-- The `ensures` clauses a `--use-proofs` manifest proves for this source: entries with
`status: proven` whose key matches the code being compiled (`Proof.accepted`). -/
def provenOf (file : String) (src : String) (manifest : Option String) :
    IO (Except String (List (String × Nat × String))) := do
  match manifest with
  | none => pure (.ok [])
  | some m =>
    match Driver.frontend src with
    | .error e => pure (.error (Driver.formatError file e))
    | .ok core =>
      try pure (.ok (← Proof.loadProven core m).1)
      catch e => pure (.error s!"clever: cannot use {m}: {e}")

/-- `emitWith` for the commands that accept `--use-proofs`. -/
def emitProven (file : String) (out manifest : Option String)
    (k : String → List (String × Nat × String) → Except String String) : IO UInt32 :=
  withSource file fun src => do
    match ← provenOf file src manifest with
    | .error e => IO.eprintln e; return 1
    | .ok proven =>
      match k src proven with
      | .ok s => writeText out s
      | .error e => reportError file e

def cmdCheck (file : String) : IO UInt32 :=
  withSource file fun src => do
    match Driver.frontend src with
    | .ok core =>
      for w in Driver.frontWarnings file src core do IO.eprintln w
      IO.println s!"ok: {core.funcs.length} functions, {core.laws.length} laws"
      return 0
    | .error e => reportError file e

/-- Everything on standard input. -/
partial def readStdin : IO ByteArray := do
  let h ← IO.getStdin
  let rec go (acc : ByteArray) : IO ByteArray := do
    let b ← h.read 65536
    if b.isEmpty then pure acc else go (acc ++ b)
  go .empty

/-- Every file and directory below `root`, by relative path (`a/b.txt`). -/
partial def loadTree (root : System.FilePath) (rel : String := "") :
    IO (Array (String × ByteArray) × Array String) := do
  let mut files := #[]
  let mut dirs := #[]
  let here : System.FilePath := if rel.isEmpty then root else root / rel
  for e in ← here.readDir do
    let r := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
    if ← e.path.isDir then
      dirs := dirs.push r
      let (fs, ds) ← loadTree root r
      files := files ++ fs
      dirs := dirs ++ ds
    else files := files.push (r, ← IO.FS.readBinFile e.path)
  pure (files, dirs)

/-- A network oracle file (SPEC-v3 §4.4): one line per peer, the bytes it sends, with the
escapes `\n`, `\\` and `\xHH`. -/
def parseNetOracle (txt : String) : Array ByteArray := Id.run do
  let hexv (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else if c ≥ 'a' && c ≤ 'f' then c.toNat - 'a'.toNat + 10
    else if c ≥ 'A' && c ≤ 'F' then c.toNat - 'A'.toNat + 10 else 0
  let mut out := #[]
  for line in (txt.splitOn "\n").filter (!·.isEmpty) do
    let cs := line.toList.toArray
    let mut b := ByteArray.empty
    let mut i := 0
    while i < cs.size do
      let c := cs[i]!
      if c == '\\' && i + 1 < cs.size then
        match cs[i + 1]! with
        | 'n' => b := b.push 10; i := i + 2
        | 'x' => b := b.push (UInt8.ofNat (hexv cs[i + 2]! * 16 + hexv cs[i + 3]!)); i := i + 4
        | d => b := b.push (UInt8.ofNat d.toNat); i := i + 2
      else
        for x in (String.singleton c).toUTF8.toList do b := b.push x
        i := i + 1
    out := out.push b
  out

/-- Write the run's file system back below `root`: new directories, changed and new files,
removed files and directories. -/
def syncTree (root : System.FilePath) (files0 : Array (String × ByteArray)) (dirs0 : Array String)
    (ws : Flow.Interp.WState) : IO Unit := do
  if !ws.fsInit then return
  for d in ws.dirs.qsort (·.length < ·.length) do
    if !dirs0.contains d then IO.FS.createDirAll (root / d)
  for (p, c) in ws.files do
    if (files0.find? (·.1 == p)).map (·.2.toList) != some c.toList then IO.FS.writeBinFile (root / p) c
  for (p, _) in files0 do
    if !ws.files.any (·.1 == p) then IO.FS.removeFile (root / p)
  for d in dirs0.qsort (·.length > ·.length) do
    if !ws.dirs.contains d then IO.FS.removeDir (root / d)

/-- `clever run F main [--clock T] [--seed S] [--root DIR] [--net FILE] [-- ARGS]` (SPEC-v3
§4.5): the program in the reference interpreter, with this process's standard input; prints
what it writes. The file system is the tree below `--root` (written back after the run;
without `--root` it starts empty and stays in memory), the network the oracle of `--net`.
Exit 3 on a trap (the trap line goes to standard error). -/
def cmdRunMain (file : String) (clock seed : Nat) (engine : Flow.InterpFast.Engine := .fast)
    (root net : Option String := none) (progArgs : List String := []) :
    IO UInt32 :=
  withSource file fun src => do
    let input ← readStdin
    let (files, dirs) ← match root with
      | some r => loadTree r
      | none => pure (#[], #[])
    let peers ← match net with
      | some f => pure (parseNetOracle (← IO.FS.readFile f))
      | none => pure #[]
    let args := progArgs.toArray.map (·.toUTF8)
    match Driver.runMain src { input, clock, seed, args, files, dirs, peers } engine with
    | .ok r =>
      let out ← IO.getStdout
      out.write r.out
      out.flush
      let err ← IO.getStderr
      err.write r.err
      if let some d := root then syncTree d files dirs r.world
      match r.outcome with
      | .ok _ => return 0
      | .error reason => IO.eprintln s!"trap: {reason}"; return 3
    | .error e => reportError file e

def cmdRun (file fnName : String) (args : List String) (target : Option String)
    (optimize : Bool) (manifest : Option String := none)
    (opts : Flow.Optimize.Options := {}) (engine : Flow.InterpFast.Engine := .fast)
    (stats : Bool := false) : IO UInt32 :=
  withSource file fun src => do
    let t ← match target with
      | none => pure Flow.Target.interp
      | some s => match Flow.Target.ofString? (if s == "js" then "w32" else s) with
        | some t => pure t
        | none => IO.eprintln s!"clever run: unknown target {s}"; return 2
    let proven ← match ← provenOf file src manifest with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    let res ← if !stats then pure (Driver.run src fnName args t optimize proven opts engine)
      else match Driver.prepareRun src fnName args t optimize proven opts with
        | .error e => pure (.error e)
        | .ok (core, m, vals) => do
          let t0 ← IO.monoNanosNow
          -- `t0 - t0` keeps the run after the first clock reading
          let r := Driver.runPrepared engine core m fnName (vals.take (vals.length + (t0 - t0)))
          match r with
          | .error e => pure (.error e)
          | .ok r =>
            let t1 ← IO.monoNanosNow
            let ns := t1 - t0
            let per := if r.steps == 0 then 0 else ns * 100 / r.steps
            IO.eprintln s!"stats: engine {engine.name}, \
              {r.steps} instructions, {ns / 1000} us, {per / 100}.{toString (per % 100 + 100) |>.drop 1} ns/instruction"
            pure (.ok r)
    match res with
    | .ok r =>
      IO.println r.render
      return (if r.outcome matches .ok _ then 0 else 3)
    | .error e => reportError file e

/-- `clever run F --calls CALLS [--target T]`: every call of CALLS (one `fn args...` per
line; blank lines skipped) against the program elaborated and lowered once (`Driver.runCall`).
For each call it prints a header `>>> CODE NOUT NERR MS` and then NOUT lines of standard output
and NERR lines of standard error: exactly what `clever run F fn args...` prints on each stream,
with CODE its exit code (0 returned, 3 trapped, 1 compile or argument error) and MS the call's
time in milliseconds (so a test runner can keep a per-call time limit). Exits 0 when every call
was answered (traps included). -/
def cmdRunCalls (file callsFile : String) (target : Option String) (optimize : Bool)
    (manifest : Option String := none) (opts : Flow.Optimize.Options := {})
    (engine : Flow.InterpFast.Engine := .fast) : IO UInt32 :=
  withSource file fun src => do
    let some text ← readSource callsFile | return 2
    let calls := (text.splitOn "\n").filterMap fun line =>
      match (line.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "") with
      | [] => none
      | fn :: args => some (fn, args)
    let t ← match target with
      | none => pure Flow.Target.interp
      | some s => match Flow.Target.ofString? (if s == "js" then "w32" else s) with
        | some t => pure t
        | none => IO.eprintln s!"clever run: unknown target {s}"; return 2
    let proven ← match ← provenOf file src manifest with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    let lines (s : String) : List String := if s.isEmpty then [] else s.splitOn "\n"
    let stdout ← IO.getStdout
    let emit (code : Nat) (out err : List String) (ms : Nat) : IO Unit := do
      stdout.putStrLn s!">>> {code} {out.length} {err.length} {ms}"
      for l in out ++ err do stdout.putStrLn l
      stdout.flush
    let t0 ← IO.monoMsNow
    let prepared := do
      let core ← Driver.frontend src
      pure (core, Driver.toFlow core t optimize proven opts)
    match prepared with
    | .error e =>
      -- the program itself does not compile: every call reports it, as `run` would
      let ms := (← IO.monoMsNow) - t0
      for _ in calls do emit 1 [] (lines (Driver.formatError file e)) ms
    | .ok (core, m) =>
      -- the lowering is shared: its time is charged to the first call, as in `run`
      let mut start := t0
      for (fn, args) in calls do
        let r := Driver.runCall core m fn args engine
        match r with
        | .ok r =>
          let now ← IO.monoMsNow
          emit (if r.outcome matches .ok _ then 0 else 3) (lines r.render) [] (now - start)
        | .error e =>
          let now ← IO.monoMsNow
          emit 1 [] (lines (Driver.formatError file e)) (now - start)
        start ← IO.monoMsNow
    return 0

/-- `clever wasm --direct`: the reference wasm binary emitter (`Driver.compileWasm`). -/
def cmdWasmDirect (file : String) (out : Option String) (optimize : Bool)
    (manifest : Option String := none) (opts : Flow.Optimize.Options := {}) : IO UInt32 :=
  withSource file fun src => do
    let some p := out
      | IO.eprintln "clever wasm: -o out.wasm is required"; return 2
    let proven ← match ← provenOf file src manifest with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    match Driver.compileWasm src optimize proven opts with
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
def cmdWasmViaC (file : String) (out : Option String) (optimize : Bool)
    (manifest : Option String := none) (opts : Flow.Optimize.Options := {})
    (host : Backend.C.HostOpts := {}) : IO UInt32 :=
  withSource file fun src => do
    let some p := out
      | IO.eprintln "clever wasm: -o out.wasm is required"; return 2
    let proven ← match ← provenOf file src manifest with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    match Driver.compileWasmC src optimize proven opts host with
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
        let args := Driver.wasmCFlags ++ Driver.wasmCExtraFlags csrc ++ opt ++
          ["-x", "c", tmp.toString, "-o", p]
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

/-- `clever c F --exe -o prog` (SPEC-v3 §4.5): the program with its `main(io: Io)` entry and
the C host of the standard capabilities, compiled by `$CC` (default `cc`) with `-O2`. -/
def cmdExe (file : String) (out : Option String) (optimize : Bool) (manifest : Option String)
    (opts : Flow.Optimize.Options) (host : Backend.C.HostOpts) (links : List String) : IO UInt32 :=
  withSource file fun src => do
    let some p := out | IO.eprintln "clever c --exe: -o prog is required"; return 2
    let proven ← match ← provenOf file src manifest with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    match Driver.compileExe src optimize proven opts host with
    | .error e => reportError file e
    | .ok csrc =>
      let cc := ((← IO.getEnv "CC").filter (· != "")).getD "cc"
      let cfile := p ++ ".c"
      IO.FS.writeFile cfile csrc
      -- `par for` needs the parallel runtime, beside the compiler's build tree
      let rt ← if (csrc.splitOn "clv_par_for(").length > 1 then do
          let app ← IO.appPath
          let root := (app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent))
          match root with
          | some r => pure [(r / "runtime" / "clever_rt.c").toString]
          | none => pure []
        else pure []
      let ccArgs := #["-std=c11", "-O2", "-w", cfile] ++ rt.toArray ++ links.toArray ++ #["-o", p, "-lpthread"]
      let r ← IO.Process.output { cmd := cc, args := ccArgs }
      unless r.stderr.isEmpty do IO.eprint r.stderr
      if r.exitCode != 0 then
        IO.eprintln s!"clever c --exe: {cc} failed (exit {r.exitCode})"
        return 2
      return 0

def cmdLean (file : String) (out calls : Option String) : IO UInt32 := do
  let name := leanModuleName out
  match calls with
  | none => emitWith file out (Driver.compileLean · name)
  | some cf =>
    let some text ← readSource cf | return 2
    emitWith file out (Driver.compileLeanWithCalls · name (text.splitOn "\n"))

def mainCompiler (argv : List String) : IO UInt32 := do
  let (pos, o) := parseOpts argv
  let { out, target, calls, optimize, viaC, direct, useProofs, checkElisions, .. } := o
  let countChecks := o.countChecks
  let optOff := o.optOff
  if let some p := optOff.find? (!Flow.Optimize.phases.contains ·) then
    IO.eprintln s!"clever: unknown phase {p} for --opt-off (phases: {", ".intercalate Flow.Optimize.phases})"
    return 2
  let opts : Flow.Optimize.Options :=
    { checkElisions, off := optOff, sched := !optOff.contains "sched", seed := o.seed }
  if countChecks && pos.head? != some "c" then
    IO.eprintln "clever: --count-checks is an option of `clever c` (SPEC-v2 §7.3)"
    return 2
  let host := o.host
  let hostSet := host.caps || host.trapReturn || host.heapHost
  if hostSet && !["c", "wasm", "wasm-c"].contains (pos.headD "") then
    IO.eprintln "clever: --caps=host, --trap=return and --heap=host are options of `clever c`, `clever wasm` and `clever wasm-c` (the interpreter and the Lean model run model mode, SPEC-v3 §4.6)"
    return 2
  if hostSet && direct then
    IO.eprintln (Flow.notInReference "--caps=host, --trap=return and --heap=host")
    return 1
  let engine ← match o.interp with
    | none => pure Flow.InterpFast.Engine.fast
    | some s => match Flow.InterpFast.Engine.ofString? s with
      | some e => pure e
      | none => IO.eprintln s!"clever: unknown interpreter {s} (--interp=fast, spec, check or fast-only)"; return 2
  if (o.interp.isSome || o.stats) && pos.head? != some "run" then
    IO.eprintln "clever: --interp and --stats are options of `clever run`"
    return 2
  match pos with
  | ["check", file] => cmdCheck file
  | ["run", file, "main"] =>
    -- `main(io: Io)` runs with the world; a plain `main()` is an ordinary function
    let plain ← (do
      let src ← Driver.loadSource file
      pure (match Driver.hasIoMain src with | .ok b => !b | .error _ => false)) <|> pure false
    if plain then cmdRun file "main" [] target optimize useProofs opts engine o.stats
    else cmdRunMain file o.clock o.seed engine o.root o.net o.progArgs
  | ["run", file] =>
    match calls with
    | some cf => cmdRunCalls file cf target optimize useProofs opts engine
    | none => do IO.eprintln usage; return 2
  | "run" :: file :: fnName :: args =>
    cmdRun file fnName args target optimize useProofs opts engine o.stats
  | ["c", file] =>
    if o.exe then cmdExe file out optimize useProofs opts host o.links
    else withSource file fun src => do
      match ← provenOf file src useProofs with
      | .error e => IO.eprintln e; return 1
      | .ok proven =>
        match Driver.compileCWarn file src optimize proven opts countChecks host with
        | .ok (c, ws) =>
          for w in ws do IO.eprintln w
          writeText out c
        | .error e => reportError file e
  | ["wasm", file] =>
    if viaC && direct then do
      IO.eprintln "clever wasm: --via-c and --direct are mutually exclusive"
      return 2
    else if direct then cmdWasmDirect file out optimize useProofs opts
    else cmdWasmViaC file out optimize useProofs opts host
  | ["wasm-c", file] => emitProven file out useProofs fun src proven =>
      Driver.compileWasmC src optimize proven opts host
  | ["lean", file] => cmdLean file out calls
  | ["js", file] => emitProven file out useProofs fun src proven =>
      Driver.compileJs src optimize proven opts
  | ["wgsl", file] => emitWith file out (Driver.compileWGSL · optimize)
  | ["expand", file] => emitWith file out fun src => pure src
  | ["ast", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.parse src)}\n"
  | ["core", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.frontend src)}\n"
  | ["flow", file] =>
    let t := (target.bind fun s => Flow.Target.ofString? (if s == "js" then "w32" else s)).getD .interp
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
        match Cli.Metal.dispatch argv with
        | some act => act
        | none => do
          IO.eprintln usage
          for l in Cli.Core.usage ++ Cli.Checks.usage ++ Cli.Measure.usage ++ Cli.Tools.usage ++ Cli.Vector.usage ++ Cli.Safety.usage ++ Cli.Metal.usage ++ Cli.Effects.usage ++ Cli.Interop.usage ++ Cli.Pkg.usage ++ Cli.Script.usage ++ Cli.Trust.usage ++ Cli.Sim.usage ++ Cli.Kernel.usage do
            IO.eprintln ("  " ++ l)
          return 2

def main (argv0 : List String) : IO UInt32 := do
  -- `--consensus` (SPEC-v3 §5.7) applies to every command that reads a program
  if argv0.contains "--consensus" then Driver.consensusBuild.set true
  let argv := argv0.filter (· != "--consensus")
  -- `clever prove` / `clever trust` (SPEC-v1 §11.4, §11.5) and the law tools (§11.1–§11.3)
  -- take the raw arguments
  match Cli.Trust.dispatch argv with
  | some act => act
  | none =>
  match Cli.Core.dispatch argv with
  | some act => act
  | none =>
  match Cli.Checks.dispatch argv with
  | some act => act
  | none =>
  match Cli.Measure.dispatch argv with
  | some act => act
  | none =>
  match Cli.Effects.dispatch argv with
  | some act => act
  | none =>
  match Cli.Interop.dispatch argv with
  | some act => act
  | none =>
  match Cli.Pkg.dispatch argv with
  | some act => act
  | none =>
  match Cli.Script.dispatch argv with
  | some act => act
  | none =>
  match Cli.Sim.dispatch argv with
  | some act => act
  | none =>
  match Cli.Kernel.dispatch argv with
  | some act => act
  | none =>
    match Cli.Tools.dispatch argv with
    | some act => act
    | none =>
      let compile0 (argv : List String) : IO UInt32 :=
        if argv.contains "--require-noabort" then Cli.Effects.requireNoabort argv mainCompiler
        else mainCompiler argv
      -- `@budget(code = ..)` (SPEC-v3 §6.7): measured after the output is written
      let compile (argv : List String) : IO UInt32 := Cli.Trust.checkBudget argv compile0
      -- `--trust-report R` (SPEC-v3 §6.1): the report of the build just made
      if argv.contains "--trust-report" then Cli.Trust.withReport argv compile
      else compile argv
