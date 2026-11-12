import Clever.Driver
import Clever.Kernel.FromCore
import Clever.Proof.Tactic.BV

/-!
# Clever.Cli.Kernel — `clever kernel` (SPEC-v3 §9)

```
clever kernel fragment F            which functions and laws of F the kernel translates (K1)
clever kernel diff F [--n N]        evaluate every translated function with the kernel's
                                    semantics and with the interpreter on N inputs each
                                    (edge values, then pseudo-random); exit 1 on a mismatch
clever kernel eval F fn args...     the kernel's value of `fn` (`trap` when it traps)
clever kernel cnf F law [-o OUT]    the DIMACS the kernel bit-blasts for `law`'s `bv` proof
clever kernel check F law CERT      check an LRAT certificate for `law` with the kernel only
clever kernel bench F...            time the checker on every `proof by bv` law of each F
                                    (translation, solver, kernel) and the translation of every
                                    function; one line per law, read by tools/bench_checker.py
```

`diff` is the test of `fromCore` that §9.6 asks for: the translation is trusted, so it is
compared with the interpreter (the reference semantics) on every function it covers.
-/

namespace Clever.Cli.Kernel

open Clever.Kernel

def usage : List String :=
  ["clever kernel fragment F | diff F [--n N] | eval F fn args... | cnf F law [-o OUT] | check F law CERT | bench F..."]

def load (file : String) : IO (Except String Core.Program) := do
  let src ← Driver.loadSource file
  pure (Driver.frontend src)

/-- An assignment giving variable `i` the `i`-th value. -/
def envOf : List (Σ w, BitVec w) → Env
  | [] => .leaf ⟨0#0⟩
  | vs => go 0 vs
where
  go (i : Nat) : List (Σ w, BitVec w) → Env
    | [] => .leaf ⟨0#0⟩
    | [⟨_, v⟩] => .leaf ⟨v⟩
    | ⟨_, v⟩ :: rest => .branch (i + 1) (.leaf ⟨v⟩) (go (i + 1) rest)

def renderVal : (t : Ty) → t.den → String
  | .bool, b => toString b
  | .bv _, v => toString v.toNat

/-- The kernel's value of a translated function on arguments. -/
def kernelEval (k : FromCore.KT) (args : List (Σ w, BitVec w)) : String :=
  match den (envOf args) k.2 with
  | some v => renderVal k.1 v
  | none => "trap"

def interpVal : Core.Value → Option String
  | .uint _ n => some (toString n)
  | .bool b => some (toString b)
  | _ => none

/-- Edge values for a width, then pseudo-random ones. -/
def edges (w : Nat) : List Nat :=
  let m := 2 ^ w
  let base := [0, 1, 2, m - 1, m - 2, 2 ^ (w - 1), 2 ^ (w - 1) - 1]
  let wide := if w ≥ 64 then [0xFFFF_FFFF_0000_0001, 0xFFFF_FFFF_0000_0000, 0xFFFF_FFFF_0000_0002,
    0xFFFF_FFFF, 0x1_0000_0000] else if w == 16 then [3329, 3328, 6658, 6657, 3330] else []
  (base ++ wide).map (· % m)

/-- A 64-bit LCG step. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def randVal (s w : Nat) : Nat :=
  if w ≤ 64 then s % 2 ^ w else (s * 2 ^ 64 + lcg s) % 2 ^ w

/-- Argument vectors: every combination of the first few edge values (bounded), then random. -/
def inputs (ws : List Nat) (n : Nat) (seed : Nat) : List (List Nat) := Id.run do
  let mut out : List (List Nat) := []
  -- diagonal edges: argument j takes edge (i + j) mod k
  for i in List.range 12 do
    out := out ++ [ws.zip (List.range ws.length) |>.map fun (w, j) =>
      let es := edges w
      es[(i + j) % es.length]!]
  let mut s := seed
  while out.length < n do
    let mut v := []
    for w in ws do
      s := lcg s
      v := v ++ [randVal s w]
    out := out ++ [v]
  return out.take n

def tyWidth : Ty → Nat
  | .bool => 1
  | .bv w => w

def toArgs (ps : List (String × Ty)) (xs : List Nat) : List (Σ w, BitVec w) :=
  (ps.zip xs).map fun ((_, t), x) => ⟨tyWidth t, BitVec.ofNat (tyWidth t) x⟩

def coreArgs (f : Core.Func) (xs : List Nat) : List Core.Value :=
  (f.params.zip xs).map fun (p, x) =>
    match p.ty with
    | .bool => .bool (x % 2 == 1)
    | .uint w => .uint w x
    | _ => .unit

def candidates (core : Core.Program) : List Core.Func :=
  core.funcs.filter fun f => f.body.isSome && !f.isExtern && f.tparams.isEmpty

def cmdFragment (file : String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    let mut ok := 0
    let fs := candidates core
    for f in fs do
      match FromCore.func core f.name with
      | .ok (_, some k) => ok := ok + 1; IO.println s!"fun {f.name}: {k.2.sizeUpTo FromCore.maxSize} nodes"
      | .ok (_, none) => ok := ok + 1; IO.println s!"fun {f.name}: Unit"
      | .error e => IO.println s!"fun {f.name}: {e}"
    let mut lok := 0
    for l in core.laws do
      match FromCore.law core l with
      | .ok kl => lok := lok + 1; IO.println s!"law {l.name}: {kl.claim.sizeUpTo FromCore.maxSize} nodes"
      | .error e => IO.println s!"law {l.name}: {e}"
    IO.println s!"{ok}/{fs.length} functions and {lok}/{core.laws.length} laws in the kernel fragment"
    return 0

def cmdDiff (file : String) (n : Nat) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    let m ← match Driver.toFlow core .interp false with
      | .ok m => pure m
      | .error e => IO.eprintln (Driver.formatError file e); return 1
    let mut funcs := 0
    let mut calls := 0
    let mut bad := 0
    for f in candidates core do
      let .ok (ps, some k) := FromCore.func core f.name | continue
      funcs := funcs + 1
      for xs in inputs (ps.map (tyWidth ·.2)) n (f.name.hash.toNat + 1) do
        calls := calls + 1
        let kv := kernelEval k (toArgs ps xs)
        let iv := match Flow.Interp.runFunction core m f.name (coreArgs f xs) with
          | .ok r => match r.outcome with
            | .ok v => (interpVal v).getD "?"
            | .error _ => "trap"
          | .error e => s!"error: {e}"
        if kv != iv then
          bad := bad + 1
          if bad ≤ 20 then
            IO.println s!"MISMATCH {f.name} {" ".intercalate (xs.map toString)}: kernel {kv}, interpreter {iv}"
    IO.println s!"{file}: {funcs} functions, {calls} calls, {bad} mismatches"
    return (if bad == 0 then 0 else 1)

def cmdEval (file fn : String) (args : List String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    match FromCore.func core fn with
    | .error e => IO.eprintln e; return 1
    | .ok (_, none) => IO.println "()"; return 0
    | .ok (ps, some k) =>
      let some xs := args.mapM String.toNat? | IO.eprintln "arguments must be naturals"; return 2
      IO.println (kernelEval k (toArgs ps xs))
      return 0

def lawOf (core : Core.Program) (name : String) : Except String FromCore.KLaw := do
  let some l := core.findLaw? name | throw s!"no law {name}"
  FromCore.law core l

def cmdCnf (file law : String) (out : Option String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    match lawOf core law with
    | .error e => IO.eprintln e; return 1
    | .ok kl =>
      let d := Proof.Tactic.dimacsOf kl.claim
      match out with
      | some p => IO.FS.writeFile p d
      | none => IO.print d
      return 0

def cmdCheck (file law cert : String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    match lawOf core law with
    | .error e => IO.eprintln e; return 1
    | .ok kl =>
      match checkLaw [] kl.claim (.bv kl.claim (← IO.FS.readFile cert)) with
      | .ok () => IO.println s!"accepted: {law}"; return 0
      | .error e => IO.println s!"rejected: {law}: {e}"; return 4

/-- `p cnf V C` → `(V, C)`. -/
def cnfSize (d : String) : Nat × Nat :=
  match ((d.splitOn "\n").find? (·.startsWith "p cnf ")).map (·.splitOn " ") with
  | some [_, _, v, c] => (v.toNat?.getD 0, c.trimAscii.toString.toNat?.getD 0)
  | _ => (0, 0)

def usSince (t0 : Nat) : IO Nat := do pure (((← IO.monoNanosNow) - t0) / 1000)

/-- `clever kernel bench F...`: for each file, the time to translate every function and law
(K1), then for each law proved `by bv`: the translation, the CNF the kernel rebuilds, the
solver (untrusted) and the kernel's check of the solver's certificate. Times in microseconds.
A law the solver or the kernel does not prove is reported and makes the exit code 4. -/
def cmdBench (files : List String) : IO UInt32 := do
  let mut bad := false
  for file in files do
    match ← load file with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok core =>
      -- translation of every definition (the kernel's K1 input)
      let t0 ← IO.monoNanosNow
      let mut defs := 0
      let mut nodes := 0
      let fs := candidates core
      for f in fs do
        match FromCore.func core f.name with
        | .ok (_, some k) => defs := defs + 1; nodes := nodes + k.2.sizeUpTo FromCore.maxSize
        | .ok (_, none) => defs := defs + 1
        | .error _ => pure ()
      for l in core.laws do
        if let .ok kl := FromCore.law core l then
          defs := defs + 1; nodes := nodes + kl.claim.sizeUpTo FromCore.maxSize
      let tt ← usSince t0
      IO.println s!"translate {file} defs {defs} of {fs.length + core.laws.length} nodes {nodes} us {tt}"
      for l in core.laws do
        let .ok (.clever [.bv timeout]) := Kernel.route l.proof | continue
        let t1 ← IO.monoNanosNow
        let .ok kl := FromCore.law core l
          | IO.println s!"law {file} {l.name} FAILED not in the kernel fragment"; bad := true
        let n := kl.claim.sizeUpTo FromCore.maxSize
        let ttr ← usSince t1
        let t2 ← IO.monoNanosNow
        let (v, c) := cnfSize (Proof.Tactic.dimacsOf kl.claim)
        let tcnf ← usSince t2
        let t3 ← IO.monoNanosNow
        let r ← Proof.Tactic.solve kl.claim timeout
        let tsolve ← usSince t3
        match r with
        | .cert cert =>
          let t4 ← IO.monoNanosNow
          let ok := (checkLaw [] kl.claim (.bv kl.claim cert)).isOk
          let tk ← usSince t4
          let verdict := if ok then "proven" else "REJECTED"
          if !ok then bad := true
          IO.println s!"law {file} {l.name} {verdict} nodes {n} vars {v} clauses {c} lrat_bytes {cert.utf8ByteSize} translate_us {ttr} cnf_us {tcnf} solve_us {tsolve} kernel_us {tk}"
        | _ =>
          bad := true
          IO.println s!"law {file} {l.name} FAILED solver did not refute nodes {n} vars {v} clauses {c} solve_us {tsolve}"
  return (if bad then 4 else 0)

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["kernel", "fragment", f] => some (cmdFragment f)
  | ["kernel", "diff", f] => some (cmdDiff f 40)
  | ["kernel", "diff", f, "--n", n] => some (cmdDiff f (n.toNat?.getD 40))
  | "kernel" :: "eval" :: f :: fn :: args => some (cmdEval f fn args)
  | ["kernel", "cnf", f, l] => some (cmdCnf f l none)
  | ["kernel", "cnf", f, l, "-o", o] => some (cmdCnf f l (some o))
  | ["kernel", "check", f, l, c] => some (cmdCheck f l c)
  | "kernel" :: "bench" :: fs@(_ :: _) => some (cmdBench fs)
  | "kernel" :: _ => some (do IO.eprintln s!"usage: {usage.headD ""}"; return 2)
  | _ => none

end Clever.Cli.Kernel
