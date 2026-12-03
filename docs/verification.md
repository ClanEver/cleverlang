# Verification

What is proven in this repository, about what, and how to check it again. The trusted base
(Lean's kernel, the unproven compiler passes, clang, the runtime) is listed in
[SECURITY.md](../SECURITY.md). The per-law ledger is [guides/PROOF_STATUS.md](guides/PROOF_STATUS.md).

## Two checkers

- **Lean** checks `proof by lean:` laws against the model `clever lean` emits from the
  elaborated Core of the source, and every hand-written proof under `proofs/`. Core Lean 4.34.0,
  no Mathlib. Audits accept only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Clever's kernel** (`Clever/Kernel/`) checks `proof by bv` (bit-blasting, with an LRAT
  certificate checked by Lean's verified checker) and proof scripts (`simp`, `decide`, `cases`,
  `induction`, `rewrite`). Its soundness and consistency are Lean theorems
  (`lake env lean --run tests/kernel/audit.lean`). For laws over words and Booleans, the
  translation from Core is proven against `CoreSem`; `CoreSem` itself and the translation of
  laws over data are tested against the interpreter (`clever kernel diff`, `clever kernel rec-diff`).

Every proof about a program is about its model. That the model, the interpreter and the
generated C, wasm and JS agree is the compiler's job: the proofs below, translation validation,
and differential tests on every target.

## Cryptography

| What | Statement | Hypotheses and gaps | Details |
|---|---|---|---|
| X25519 (`lib/crypto/x25519.clvr`) | the exported function is RFC 7748 X25519 for all inputs, and never traps | one hypothesis: safegcd's inversion is z^(p−2) (its 590-divstep bound is not formalized) | [proofs/curve25519](../proofs/curve25519/README.md) |
| Ed25519 (`lib/crypto/ed25519.clvr`) | field arithmetic on the secret path, the complete addition law, the scalar-multiplication invariant | the verification path and [k]P are not stated | [proofs/curve25519](../proofs/curve25519/README.md) |
| ChaCha20-Poly1305 (`lib/crypto/chacha20poly1305.clvr`) | seal and open are RFC 8439 §2.8, round trip, forgeries rejected, no traps | length bounds from the source's `requires` | [proofs/aead_sha256](../proofs/aead_sha256/README.md) |
| SHA-256 (`lib/crypto/sha256.clvr`) | the one-shot export is FIPS 180-4 for every message below 2^61 bytes | the Arm SHA-256 instructions are assumed to compute their reference bodies (tested) | [proofs/aead_sha256](../proofs/aead_sha256/README.md) |
| Constant time (`Secret<T>`) | no secret-dependent branch, index, division or trap in the source; `clever secrets --verify-bin` checks the AArch64 code of a build | not a proof about clang or the CPU | [SECURITY.md](../SECURITY.md) |

Laws written in the sources (`lib/crypto`, `lib/std`, `examples`) are listed one by one, with
how each is discharged, in [PROOF_STATUS.md](guides/PROOF_STATUS.md).

## The compiler

| Part | Theorem | Audit | Not proven |
|---|---|---|---|
| Optimizer's translation validator (`Clever/Flow/Validate.lean`) | `checkFunc_sound`: an accepted output refines its input, for scalar code, branches and joins | `proofs/validate_audit.lean` | blocks, loops, memory, calls; those parts of the walker stay trusted |
| Scheduler's validator (`Clever/Flow/SchedCheck.lean`) | `checkFunc_sound`: an accepted schedule ends exactly as the original does | `proofs/sched_audit.lean` | that `SchedSem` matches the interpreter (by inspection, tested) |
| Range analysis in `Elab` | elided checks cannot fail and compute the same value | `proofs/range_audit.lean` | that the fragment relation transcribes `Eval.evalE` |
| Core → Flow lowering (`Clever/Flow/Lower.lean`) | the emission schemes and a fuel-bounded reference lowering are sound against `CoreSem` | `proofs/lower_audit.lean` | `Lower`'s own recursion, memory and aggregates |
| Limb legalization for wasm and 32-bit targets | `legInsts_sim`: the emitted code simulates the original | `proofs/legalize_audit.lean` | the division helper, the setup of the representation map, memory and vectors |
| Direct wasm emitter (`clever wasm --direct`) | stackification, local coalescing, peephole rewrites and instruction selection refine their input; `emitWasm_sound` end to end on its fragment | `proofs/wasm_audit.lean` | floats are not emitted on this route; the default `clever wasm` goes through clang |
| Clever's kernel | soundness and consistency of the word and data kernels | `tests/kernel/audit.lean` | the compiled kernel runs on Lean's compiler and runtime |

Each audit fails at elaboration time on a missing theorem, an extra axiom or a `partial`
definition among those it lists. The full statements and what each rests on are in the last
section of [PROOF_STATUS.md](guides/PROOF_STATUS.md).

## Checking it again

```sh
lake build
proofs/check.sh                   # models, the PROOF_STATUS ledger, the compiler audits, planted mutants
proofs/check.sh --no-mutants      # the same without the mutant runs
lake env lean --run proofs/wasm_audit.lean
lake env lean --run tests/kernel/audit.lean   # also run by tests/kernel/run.sh
proofs/curve25519/check.sh        # about 1 minute
proofs/aead_sha256/check.sh       # about 6.5 minutes
```

`proofs/check.sh` fails if the model's `sorry` laws differ from the rows marked **sorry** in
PROOF_STATUS.md, if a row marked **kernel** is not `proven (clever kernel)`, if a law has no row,
or if a proved law depends on an axiom outside the allowed set. How to write a law, and what to
do when a proof gets stuck, is in [proofs/README.md](../proofs/README.md).
