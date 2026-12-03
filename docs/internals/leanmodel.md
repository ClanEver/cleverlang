# The Lean model (`clever lean`)

`Clever/Backend/LeanModel.lean` turns the elaborated Core of a program into a Lean 4 file:
one definition per function, with every checked operation returning `Except Trap`, and one
`theorem` per law. `clever prove` and the proofs under `proofs/` are about this model, and
`tests/run.sh --targets lean` runs the test vectors on it to check that it agrees with the
interpreter.

## Entry points (`Clever.Backend.LeanModel`)

- `emitLeanModel p moduleName` writes the model; the driver calls it for `clever lean`.
- `emitEvalCall p moduleName fn args` gives an `#eval` line that prints exactly what
  `clever run` prints; `emitGuardCall … expected` gives the matching `#guard`. `clever lean
  --calls CALLS` appends these for a calls file.
- `unprovedLaws p` and `proofStatus p moduleName` list the laws with no proof. Those are
  emitted `by sorry`, and `proofs/check.sh` compares them with the rows marked **sorry** in
  `docs/guides/PROOF_STATUS.md`.

## What to know

- A recursive group of functions is emitted together; a function in one returns
  `Except Trap` and traps when its measure does not decrease. Recursion among types or
  constants is rejected with the cycle in the message.
- Externs are opaque (`.error .unreachable`): uninterpreted in proofs, and an `#eval` that
  reaches one prints `trap: unreachable`.
- Laws that Clever's kernel proved appear as axioms `kernel.L`. A Lean proof may use them;
  `clever prove` then requires the kernel to have proved each one it uses.
- The proof helpers in the emitted prelude are `@[simp]`: `simp [f]` unfolds a function, every
  checked operation and `Except` bind and pure. Functions with only `let`, `if` and `return`
  are emitted as plain terms, so `simp [f]; bv_decide` works on them. A `simp` lemma that
  rewrites `Id.run (ite …)` is left out on purpose: it made the kernel fail with "deep
  recursion" on Goldilocks-sized literals.
- The unit models of the backend's own tests are `tests/leanmodel/*.lean`, with their status
  in `tests/leanmodel/<Name>.PROOF_STATUS.md`.
