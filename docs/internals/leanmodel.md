# leanmodel: notes for the integrator

Component files: `Clever/Backend/LeanModel.lean`, `Clever/Tests/LeanModel.lean`,
`tests/leanmodel/` (generated models + `check.sh`). No shared file was changed.

## API (all in `Clever.Backend.LeanModel`)
- `emitLeanModel (p : Core.Program) (moduleName : String) : Except String String` is the
  entry point the Driver already calls. The encoding is described in the module doc.
- `emitEvalCall p moduleName fn (args : List Value)` gives
  `open M in #eval IO.println (M.fn.run …)`, which prints exactly the `clever run` output
  (`Interp.RunResult.render`). `emitGuardCall … expected` gives the matching `#guard`.
- `unprovedLaws p : List String` and `proofStatus p moduleName : String` (a
  `docs/guides/PROOF_STATUS.md`-style table). Laws with no proof (or a blank one) are emitted `by sorry`.

## Requests (optional, nothing is blocked)
1. **tests/run.sh, step 5 (lean)** (done: `clever lean --calls`, the runner's `lean`
   target): for each `>>> fn args` line, parse the args with
   `Driver.parseValue` (types come from the Core params), append
   `LeanModel.emitEvalCall core "Model" fn vals` lines to `out/NAME/Model.lean`, run
   `lake env lean out/NAME/Model.lean` and compare its stdout with the `.expect` blocks.
   (`lean` on its own works too: the model imports only `Std.Tactic.BVDecide`, which ships
   with Lean.)
2. **Driver / `clever lean`**: you could also write `LeanModel.proofStatus core stem` next to
   the `-o` file (e.g. `docs/guides/PROOF_STATUS.md`) so `sorry` laws are always listed, as `proofs/check.sh` requires.
   Suggested change in `Main.lean`, `["lean", file]` case: after writing the model, if `-o`
   is given, write `(System.FilePath.mk p).withFileName "docs/guides/PROOF_STATUS.md"`.

## Limitations / assumptions
- Recursive functions are rejected (`LeanModel: recursive function … is not supported`). v0
  functions are total; recursion would need a termination proof.
- Externs are `opaque … := .error .unreachable`: uninterpreted in proofs, and `#eval` of
  anything that calls one prints `trap: unreachable`.
- The `.expect` strings in `Clever/Tests/LeanModel.lean` were worked out by hand from the
  semantics in Core.lean/IR.lean, because the interpreter was not written yet when this was
  done. Once Interp exists, the differential runner (request 1) covers this.
- The proof helpers in the emitted prelude are `@[simp]`. `simp [f]` unfolds a function
  and every checked op, and `Except` bind/pure. Pure functions with only `let`/`if`/`return`
  are emitted as plain terms (no `Id.run`), so `simp [f]; bv_decide` works on them. Avoid
  `simp` lemmas that rewrite `Id.run (ite …)`: one I tried made the kernel fail with "deep
  recursion" on Goldilocks-sized literals, so the prelude leaves it out.
