import Clever.Tools.Test

/-!
# Clever.Cli.Tools — the law tools (SPEC-v1 §11.1–§11.3)

    clever test F.clv [--law NAME] [--n 1000] [--seed S] [--json]

`Main.lean` asks `dispatch` about a command line before the compiler commands.
Exit codes (§11): 0 success; 1 compile error; 2 usage or I/O error; 4 counterexample;
5 surviving mutants; 6 unknown.

Owner: tooling.
-/

namespace Clever.Cli.Tools

def usage : List String :=
  ["clever test F [--law NAME] [--n 1000] [--seed S] [--json]"]

/-- Options of a tool command: `--name value` pairs, `--flag`s and positional arguments. -/
structure Args where
  opts  : List (String × String) := []
  flags : List String := []
  pos   : List String := []

/-- Split `argv` given the names of the options that take a value and of the flags.
`none` on an unknown `--option` or a missing value. -/
def parseArgs (valued flags : List String) : List String → Option Args
  | [] => some {}
  | a :: rest =>
    if valued.contains a then
      match rest with
      | v :: rest => (parseArgs valued flags rest).map fun r => { r with opts := (a, v) :: r.opts }
      | [] => none
    else if flags.contains a then
      (parseArgs valued flags rest).map fun r => { r with flags := a :: r.flags }
    else if a.startsWith "--" then none
    else (parseArgs valued flags rest).map fun r => { r with pos := a :: r.pos }

def Args.opt (a : Args) (name : String) : Option String := a.opts.lookup name
def Args.flag (a : Args) (name : String) : Bool := a.flags.contains name

/-- A numeric option: `default` when absent, `none` when it is not a number. -/
def Args.nat (a : Args) (name : String) (default : Nat) : Option Nat :=
  match a.opt name with
  | none => some default
  | some s => s.toNat?

def usageError (line : String) : IO UInt32 := do
  IO.eprintln s!"usage: {line}"
  return 2

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "test" :: rest => some <|
    match parseArgs ["--law", "--n", "--seed"] ["--json"] rest with
    | some a =>
      match a.pos, a.nat "--n" 1000, a.nat "--seed" 1 with
      | [file], some n, some seed => Tools.cmdTest file (a.opt "--law") n seed (a.flag "--json")
      | _, _, _ => usageError (usage.headD "")
    | none => usageError (usage.headD "")
  | _ => none

end Clever.Cli.Tools
