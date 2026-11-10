import Clever.Driver
import Clever.Fmt.Format

/-!
# Clever.Cli.Script — the commands of the `script` stream (SPEC-v3 §7)

    clever fmt [--check | --stdout] F...   the canonical layout (§7.5)

Owner: `script`.
-/

namespace Clever.Cli.Script

def usage : List String :=
  ["clever fmt [--check | --stdout] F..."]

/-- `clever fmt`: rewrite each file in place; `--check` exits 1 if any file would change
(and names it); `--stdout` prints the formatted text instead. -/
def cmdFmt (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let stdout := args.contains "--stdout"
  let files := args.filter (fun a => !a.startsWith "--")
  if files.isEmpty then
    IO.eprintln "usage: clever fmt [--check | --stdout] F..."
    return 2
  let mut code : UInt32 := 0
  for f in files do
    let src ← try IO.FS.readFile f catch e =>
      IO.eprintln s!"clever: cannot read {f}: {e}"; return 2
    match Fmt.format src with
    | .error e =>
      IO.eprintln (Driver.formatError f e)
      code := max code 1
    | .ok out =>
      if stdout then IO.print out
      else if check then
        if out != src then
          IO.println s!"{f}: not formatted"
          code := max code 1
      else if out != src then
        IO.FS.writeFile f out
  return code

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "fmt" :: rest => some (cmdFmt rest)
  | _ => none

end Clever.Cli.Script
