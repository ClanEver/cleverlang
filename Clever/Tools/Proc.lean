/-!
# Clever.Tools.Proc — child processes with a time limit

`clever equiv` and `clever prove --timeout` run Lean, which may not come back. `runAll`
starts a few commands at once, each writing to its own file, and kills what is still
running at the deadline. Output goes to a file, not a pipe, so that a child can never block
on a full pipe while the parent sleeps.

Owner: tooling.
-/

namespace Clever.Tools

/-- A command to run: `cmd args` in `cwd`, stdout and stderr to the file `out`. -/
structure Job where
  cmd  : String
  args : Array String
  cwd  : Option System.FilePath := none
  out  : System.FilePath

/-- How a job ended. -/
inductive JobEnd where
  | exited (code : UInt32)
  | timedOut
  /-- Killed because the caller no longer needed it. -/
  | cancelled
  deriving Inhabited, BEq, Repr

/-- No pipes: a child reads nothing and writes to its file. -/
def quiet : IO.Process.StdioConfig := { stdin := .null, stdout := .null, stderr := .null }

/-- Run `jobs` concurrently, each for at most `timeoutMs`. `stopAfter` is asked after every
change with the results so far (`none`: still running) and may return `true` to cancel
the rest. Returns one result per job. -/
def runAll (jobs : Array Job) (timeoutMs : Nat)
    (stopAfter : Array (Option JobEnd) → IO Bool := fun _ => pure false) :
    IO (Array JobEnd) := do
  let start ← IO.monoMsNow
  let mut children : Array (IO.Process.Child quiet) := #[]
  for j in jobs do
    -- `exec` so that the child we hold is the command itself; `setsid` so that `kill`
    -- reaches what it started in turn (bv_decide runs a SAT solver)
    let c : IO.Process.Child quiet ← IO.Process.spawn {
      toStdioConfig := quiet
      cmd := "/bin/sh"
      args := #["-c", "exec \"$@\" > \"$0\" 2>&1", j.out.toString, j.cmd] ++ j.args
      cwd := j.cwd, setsid := true }
    children := children.push c
  let mut done : Array (Option JobEnd) := jobs.map fun _ => none
  let mut stop := false
  while done.any (·.isNone) do
    let mut changed := false
    for (c, i) in children.zipIdx do
      if done[i]!.isNone then
        if let some code ← c.tryWait then
          done := done.set! i (some (.exited code))
          changed := true
    if changed then stop := stop || (← stopAfter done)
    let late := (← IO.monoMsNow) - start ≥ timeoutMs
    if stop || late then
      for (c, i) in children.zipIdx do
        if done[i]!.isNone then
          try c.kill catch _ => pure ()
          let _ ← c.wait
          done := done.set! i (some (if late then .timedOut else .cancelled))
    else if done.any (·.isNone) then IO.sleep 20
  pure (done.map (·.getD .timedOut))

/-- Run one command with a time limit; its output is read back from a file in `dir`. -/
def runOne (cmd : String) (args : Array String) (cwd : System.FilePath) (timeoutMs : Nat) :
    IO (JobEnd × String) := do
  let out := cwd / "clever-proc-output.txt"
  let r ← runAll #[{ cmd, args, cwd := some cwd, out }] timeoutMs
  let text ← try IO.FS.readFile out catch _ => pure ""
  pure (r[0]!, text)

end Clever.Tools
