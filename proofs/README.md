# Proofs

Laws are claims written next to Clever code. A law has one of two kinds of proof
(SPEC-v3 §9):

* `proof by bv`, or a Clever proof script (SPEC-v3 §9.3): checked by **Clever's kernel**
  (`Clever/Kernel/`). The claim, with every function it calls unfolded from the elaborated
  Core, is bit-blasted; CaDiCaL refutes its negation and the kernel checks the LRAT
  certificate with Lean's verified checker. A script combines `bv` with laws used as lemmas
  (`use L(args)`, `rewrite L`, `simp [L, ..]`, `exact L`), `cases e`, `induction x` and
  `decide`; every rule is proved sound in Lean. The kernel's soundness and consistency are
  Lean theorems (`tests/kernel/audit.lean`). `clever prove` reports `proven (clever kernel)`.
  The Lean model states such a law as the axiom `kernel.L`, so a Lean proof can use it too.
* `proof by lean: …`: Lean tactic text. `clever lean` turns the law into a Lean `theorem`
  about the generated model of the program, with that text as its proof.

This directory holds the workflow for checking them. The status of every law is in
`../docs/guides/PROOF_STATUS.md`.

Current targets, all proven with no `sorry` (the Lean model states the kernel laws with
`sorry`, since they are not Lean proofs; `proofs/check.sh` requires `clever prove` to report
them proven by the kernel), every Lean proof checked by the Lean kernel using only
`propext`, `Classical.choice` and `Quot.sound`:

* `examples/goldilocks_laws.clvr` — ten laws about the canonical Goldilocks field code
  (`canon`, `add`, `sub`, `mulHi`, `reduce128`, `mul`), eight by the Clever kernel;
* `examples/poseidon2_lazy.clvr` — laws written in the kernel's own source: every
  noncanonical word operation (`canon`, `addRaw`, `addRoundConstant`, `reduceRaw`, `mulRaw`,
  `exp7Raw`) is congruent mod p to the exact result for all inputs, and so is every lane of
  the external and internal linear layers, which sum exactly in U128 and reduce once (18
  laws). No copy, so no drift check is needed.
* `proofs/poseidon2_loops.lean` — the whole lazy permutation against the canonical one
  (`Poseidon2.permute_equiv`: for every canonical state both succeed through all 4 + 22 + 4
  rounds and every lazy lane is congruent mod p to the canonical lane), against the models of
  `examples/poseidon2.clvr` and `examples/poseidon2_lazy.clvr`; `proofs/check_poseidon2_loops.sh`.

## Check

```
proofs/check.sh               # ~20 s: build, drift check, model check, axiom audit, mutants
proofs/check.sh --no-mutants  # ~6 s
SKIP_BUILD=1 proofs/check.sh  # reuse .lake/build/bin/clever
```

What it does (generated files go to `out/proofs/`, git-ignored):

1. **Drift check.** v0 has no imports, so `examples/goldilocks_laws.clvr` carries a copy of
   the `// BEGIN FIELD` … `// END FIELD` block of `examples/goldilocks.clvr`. The script
   fails unless the two blocks are byte-identical, so the laws are about the code that
   ships (and that `examples/poseidon2.clvr` copies).
2. **Model.** `clever lean examples/goldilocks_laws.clvr -o out/proofs/GoldilocksLaws.lean`,
   then `lake env lean` on it: no errors allowed. The laws the model proves by `sorry` (its
   header lists them) must be exactly the rows marked **sorry** in the
   `examples/goldilocks_laws.clvr` table of `docs/guides/PROOF_STATUS.md`, and every law needs a row.
3. **Axiom audit.** `#print axioms` for every law. Anything beyond `propext`,
   `Classical.choice`, `Quot.sound` fails the check: that rules out `sorryAx` hidden in a
   proof and the per-call axioms `bv_decide` adds when it uses its native-code SAT
   checker. (`bv_decide` is fine where its preprocessing closes the goal, as in
   `mulHi_spec`.)
4. **Mutants.** Four one-token bugs are planted in copies of the field code (`canon` with
   `>` instead of `>=`, an off-by-one in the carry of `add` and the borrow of `sub`,
   `reduce128` without the `- hiHi` term). Each copy's model must fail to check; the script
   prints which law caught it. This guards against laws that are vacuous or proofs that
   do not depend on the code.

The same file also runs through `tests/run.sh` (interpreter and Lean model on every call in
`examples/goldilocks_laws.expect`; its `.expect` values come from plain `% p` arithmetic,
not from the code), so a model that checked but computed something else would show up there.

## Writing a law

```
law add_spec(a: U64, b: U64): a >= P || b >= P || add(a, b).toU128() == (a.toU128() + b.toU128()) % P.toU128()
  proof by bv

law reduce128_spec(lo: U64, hi: U64): reduce128(lo, hi).toU128() == ...
  proof by lean:
    intro lo hi
    ...
```

Try `bv` first: it works for claims a SAT solver can refute (bitwise identities, carries,
comparisons, reduction by a constant at 64 bits); `bv(timeout = N)` allows `N` seconds.
Wide multiplications compared with `%` at 128 bits (`reduce128_spec`, `mul_spec`) are out of
its reach and keep Lean proofs.

* The claim is a Clever `Bool` expression over the law's parameters. Preconditions are
  written `!pre || claim` (or `x >= P || …`): `||` short-circuits, so the claim — including
  "this call does not trap" — is only required where the precondition holds.
* Nat statements are written in U128 when no operand can wrap there; the proof translates to
  `Nat` with `BitVec.toNat`.
* A Lean proof text is the rest of the `proof by lean:` line plus the lines indented deeper
  than `law`, verbatim Lean (`--` comments are fine). A proof can use any other law of the
  file as a lemma (`have h := reduce128_spec lo hi`): laws are emitted so that every law a
  proof names comes first (otherwise in source order), and the front end rejects a cycle.
  A law proven by Clever's kernel is the axiom `kernel.L` in the model; `clever prove`
  accepts a Lean proof that uses it only if the kernel proved `L` in the same run.
* To see the goal, generate the model and look at the `theorem`:
  `clever lean examples/goldilocks_laws.clvr -o out/proofs/GoldilocksLaws.lean`. Iterate on
  the generated file (add `trace_state`), then copy the proof back into the `.clvr`.

### Whole functions: loops

A `for` over constant bounds is `loopNat` in the model; when its body never breaks,
`loopNat_yield` turns it into the fold `foldNat i n b F` (`simp only [hf, Range64.forIn_eq,
loopNat_yield, pure_bind, ite_pure_yield]`, with `hf : forIn r b f = r.forIn b f := rfl`).
Reason about `foldNat` with the prelude lemmas, never by unfolding a long fold symbolically (the terms grow exponentially). `foldNat_sim` proves that n passes of one
loop do what k·n steps of another do, from an invariant checked one pass at a time (a pass
on symbolic state is small); `foldNat_writeOnce` gives the recurrence of a loop that writes
element t from elements below t (a message schedule); `foldNat_succ`/`foldNat_zero` unroll a
short fold, `idxU_vset` reads through writes. Abstract a big subterm *before* the `simp` that
creates the goal (`obtain ⟨W, hW⟩ : ∃ W, <fold> = W := ⟨_, rfl⟩`, then `simp only [.., hW]`):
`generalize`/`obtain` on a goal that is already large take tens of seconds. Such a proof needs
more than the default heartbeat budget: start the text with `set_option maxHeartbeats N in`
(the model moves it in front of the theorem). Unfold the model's functions with `unfold f`, not
`simp only [f]`: simp makes Lean generate the equation lemma `f.eq_1` inside the proof, and
`clever prove` refuses proof text that adds a declaration (the prelude's `Range64.forIn_eq`
exists for this reason). `compress_spec` in `lib/crypto/sha256.clvr` is the
worked example.

### Shape of the model

A function that can trap returns `Except Trap α` and is a `do` block; checked operations
are `U64.addC` / `U64.subC` (`if overflow then .error .overflow else .ok r`). A law over
trapping code is `(do … pure claim) = Except.ok true`. Constants are plain `def`s
(`def P : UInt64 := 18446744069414584321`).

### Recipe used for the field laws

```
intro a b
have hP : P.toNat = 18446744069414584321 := rfl        -- facts about constants, by rfl
have ha := a.toNat_lt
unfold add canon U64.subC U64.addC                      -- expose every branch
dsimp only                                              -- drop the do-notation `have`s
repeat' (first | split | rw [except_ok_bind] | rw [except_error_bind] | rw [except_pure_ok])
all_goals simp only [Except.ok.injEq, reduceCtorEq, beq_iff_eq, ← BitVec.toNat_inj,
  decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, hP,
  BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_add, Nat.reducePow, …] at *
all_goals
  -- resolve every `% 2^64` with the branch facts, then close with omega
  try simp (disch := omega) only [hm1, hm2, hm3]
  first | omega | exact hfin _ 0 (by omega) (by omega) | exact hfin _ 1 (by omega) (by omega)
```

Each leaf is one path through the code: trap leaves (`.error … = .ok true`) must be
contradictory, value leaves become linear Nat (in)equalities with `% 2^64` wraps and one
`% p`.

### Pitfalls met (and the workaround in the proofs)

* **`omega` is incomplete with huge coefficients.** It gave "possible counterexample"s
  for true goals mixing `% 2^64` wraps and `% p`. Two fixes: (1) rewrite each
  `x % 2^64` to `x` or `x - 2^64` in the *goal* using the branch hypotheses
  (`simp (disch := omega) only [hm1, hm2, hm3]`; doing it `at *` loses the facts that
  justify it); (2) never ask omega to find the quotient of a `% p`: `hfin` takes the
  quotient `m` as an explicit witness and the proof tries `m = 0, 1, …`. In
  `reduce128_spec` the identity `hi·2^64 + lo + p = (lo + hiLo·ε + p − hiHi) +
  p·(hiHi·(2^32+1) + hiLo)` (2^96 ≡ −1) is given to omega the same way, and `hiLo·ε` is
  generalized to one variable.
* **Kernel time-outs from `simp` on 128-bit terms containing `P`.** `simp only
  [BitVec.toNat_umod]` (or `toNat_add`) on a term like `setWidth 128 (P - b).toBitVec % Q`
  elaborates instantly but makes the kernel run for minutes (`(kernel) deterministic
  timeout`); with a variable or a small literal in place of `P` it is instant, and
  `generalize P = p` does not help. The same rewrite with `rw` is instant, so `sub_spec`
  converts the 128-bit `==`, `%` and `+` with `rw [← BitVec.toNat_inj, BitVec.toNat_umod,
  BitVec.toNat_add]` before the big `simp`. Use `set_option maxHeartbeats N in` before the
  `theorem` in the generated file to turn a hang into an error while bisecting.
* **`simp [canon, P]`** (unfolding `P` under an `if`) produced a goal that was not
  type-correct (`x.decLt P : Decidable (x < 18446…)`). Keep `P` folded and use
  `P.toNat = … := rfl` facts instead.
* **`simp only [except_ok_bind, …]` on the whole of `reduce128`** did not finish (elaboration
  or kernel time-outs);
  the `repeat' (first | split | rw …)` loop keeps terms small. `rw [except_pure_ok]` can fail
  when the first `pure` it finds is under a binder; for tiny functions `simp only
  [except_pure_ok, except_ok_bind, except_error_bind]` inside the loop is fine.
* **`bv_decide`** proves the 64-bit canonicity facts in a second, but adds a native-code
  axiom per call; the first version of these laws used it, the current one uses `omega`
  so that the axiom audit passes with kernel-only proofs.

## Gate 0 model

`proofs/gate0/` holds the Lean model behind [docs/spec/GATE0.md](../docs/spec/GATE0.md): a small logic
with a kernel whose consistency is proved once for every sound evaluator, an accelerated
evaluator (binary `Nat`, `UInt64` words, `ByteArray` buffers) proved equal to the reference
one, the fragment rules and state-passing elaboration of `&mut`. `proofs/gate0/check.sh`
builds it (`lake build Gate0`), audits the axioms of every theorem and runs eight mutants;
`proofs/check.sh` runs it with the rest, `tests/run.sh` without the mutants.
