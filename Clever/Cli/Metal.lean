import Clever.Driver
import Clever.Proof.Prove

/-!
# Clever.Cli.Metal — `clever metal` (SPEC-v1 §10.5)

    clever metal F [-o out.c] [--no-opt] [--use-proofs M]   host C with the launch stubs
    clever metal F --msl [-o out.metal] [--no-opt]          the MSL of every kernel

The C is the output of `clever c` with every `par(gpu) for` replaced by a call of its
launch stub, followed by the stubs (each embeds its kernel's MSL source). Build it with the
runtime:

    clang -O3 out.c runtime/clever_metal.m -fobjc-arc -framework Metal -framework Foundation

A program without `par(gpu) for` gives exactly the output of `clever c`.

Owner: Metal.
-/

namespace Clever.Cli.Metal

def usage : List String :=
  ["clever metal F [-o out.c] [--msl] [--no-opt] [--use-proofs M]"]

structure Opts where
  out : Option String := none
  msl : Bool := false
  optimize : Bool := true
  useProofs : Option String := none

def parse : List String → List String → Opts → List String × Opts
  | "-o" :: p :: rest, pos, o => parse rest pos { o with out := some p }
  | "--msl" :: rest, pos, o => parse rest pos { o with msl := true }
  | "--no-opt" :: rest, pos, o => parse rest pos { o with optimize := false }
  | "--use-proofs" :: m :: rest, pos, o => parse rest pos { o with useProofs := some m }
  | a :: rest, pos, o => parse rest (pos ++ [a]) o
  | [], pos, o => (pos, o)

def run (file : String) (o : Opts) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return 2
  let proven ← match o.useProofs with
    | none => pure []
    | some m =>
      match Driver.frontend src with
      | .error e => IO.eprintln (Driver.formatError file e); return 1
      | .ok core =>
        try pure (← Proof.loadProven core m).1
        catch e => IO.eprintln s!"clever: cannot use {m}: {e}"; return 1
  let r := if o.msl then Driver.compileMSL src o.optimize proven
    else Driver.compileMetal src o.optimize proven
  match r with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok text =>
    match o.out with
    | some p => IO.FS.writeFile p text
    | none => IO.print text
    return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "metal" :: rest =>
    match parse rest [] {} with
    | ([file], o) => some (run file o)
    | _ => none
  | _ => none

end Clever.Cli.Metal
