# Clever: thesis

One page. Every design decision in this repository is judged against it.

## The problem

AI writes code faster than people can review it. For critical software (cryptography,
consensus, kernels) the review is the bottleneck and the risk: a person reads thousands of
lines and still misses the carry that is dropped once in 2^64 inputs.

## The thesis

**A human reads only the specification. The machine checks the rest.**

A Clever program is code plus *laws*: short statements of what the code must do, written next
to it. A person reads the laws, the contracts on exported functions, and a short list of what
is assumed. Everything else (the implementation, its optimizations, the generated C, wasm and
GPU code) is either proven against the laws, checked at run time, or reported as trusted.
Nothing is called verified without saying what that word rests on.

Three consequences follow, and each one is a rule:

1. **Proofs must pay rent in speed.** Every arithmetic, bounds and shift check is on by
   default. A check goes away only when the compiler proves it cannot fire or a proven law
   discharges it, and the removal is recorded. The safe build and the fast build are the same
   build; a proof that removes nothing is still worth having, but a design that makes proven
   code slower than unproven code is wrong.
2. **One source, every target.** The same file runs on CPU (C through LLVM), in wasm, and
   where the shape allows on a GPU, with one reference semantics
   (`Clever/Flow/Interp.lean`) that every backend must match bit for bit, traps included.
3. **Trust is itemized.** Each build can print, per function, what is *proven* (a kernel-checked
   theorem), what is *checked* (a run-time trap), what is only *tested*, and what is *assumed*.
   The trusted base (Lean's kernel, the unproven compiler passes, clang, the CPU) is listed,
   not implied.

## The north-star metric

> **Lines a human must read to trust a program.**

For a program P and a build of it, `clever trust --lines` counts:

| Counted | Why a person must read it |
|---|---|
| Laws and `requires` / `ensures` clauses (statements only, not proofs) | This is the specification |
| Signatures of `export` and `extern` functions | The boundary with the outside world |
| Every *assumed* item: `extern` contracts, `declassify` sites, hardware instructions taken to match their reference | Nothing checks these |
| The body of every function that is not *pinned* | The specification does not determine it, so the code is the only description |

A function is *pinned* when every law about it is proven and no behavior-changing mutant of
it survives its laws (`clever spec-mutate`). Proof text, pinned bodies, generated code and the
compiler are not counted; the fixed trusted base is printed beside the number, once.

The metric is reported as `must-read lines / total lines`. It goes down in exactly two ways:
write a law that pins more code, or delete an assumption. It cannot be gamed by weak laws,
because a law that kills no mutant pins nothing. Performance is reported next to it, measured
against the best Rust in the same run; a faster program that needs more lines read is not an
improvement by this metric, and we say so.

## What Clever refuses

- **Speed from switched-off checks.** No flag disables traps and generated code is never
  patched. `--use-proofs` removes a check only with a manifest entry whose hash matches the
  code being compiled.
- **"Verified" without a trust report.** A claim names what was proven, about which model,
  with which axioms, and what links the model to the machine code (today: differential
  tests, not proofs).
- **Undefined behavior and unspecified results.** Evaluation order, overflow, shifts,
  division, out-of-bounds access and trap behavior are all defined. There are no data races:
  the parallel construct means its sequential loop.
- **Silent fallbacks.** A GPU kernel that does not fit the kernel profile is a compile error,
  not a CPU run. A hardware intrinsic that would fall back to variable-time code on secret
  data is an error unless the build says otherwise, and then the report records it.
- **Secret-dependent branches, indices, divisions and traps.** The type checker rejects them;
  the one way out is an explicit `declassify`, listed in the report.
- **Stored references, lifetimes, exceptions, inheritance, reflection, ambient authority.**
  Borrows are passed down and never stored or returned.
- **Benchmarks without a baseline in the same run.** Losses and ties are reported as plainly
  as wins, with the machine's noise stated.
- **Features that need search to elaborate.** Each construct elaborates locally, in
  near-linear time.

## Where this stands

Read [PERF.md](../perf/PERF.md) and [../PROOF_STATUS.md](../guides/PROOF_STATUS.md) before quoting any
claim. Today the compiler passes are tested and not proven, no proven law removes a check
yet, and native code ties Rust at best. [SPEC-v1.md](../spec/SPEC-v1.md) is the contract for the
features that are meant to change that.
