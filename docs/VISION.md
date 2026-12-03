# Vision

Why Clever exists and the rules its design is judged against. How to use the language is in
the [book](book/README.md); what is proven today is in [verification.md](verification.md);
measured results are in [BENCHMARKS.md](../BENCHMARKS.md).

## The problem

AI writes code faster than people can review it. For critical software (cryptography,
consensus, servers, compilers) review is the bottleneck and the risk: a person reads thousands
of lines and still misses the carry that is dropped once in 2^64 inputs.

## The thesis

A human reads only the specification. The machine checks the rest.

A Clever program is code plus laws: short statements of what the code must do, written next to
it. A person reads the laws, the contracts on exported functions and a short list of what is
assumed. Everything else (the implementation, its optimizations, the generated C, wasm, JS and
GPU code) is either proven against the laws, checked at run time, or reported as trusted.
Nothing is called verified without saying what that word rests on.

Three rules follow.

1. **Proofs pay rent in speed.** Every arithmetic, bounds and shift check is on by default. A
   check goes away only when the compiler proves it cannot fire or a proven law discharges it,
   and the removal is recorded. The safe build and the fast build are the same build.
2. **One source, every target.** The same file compiles to native code through C, to wasm, to
   JS and, where the shape allows, to Metal, CUDA or WGSL, with one reference semantics
   (`Clever/Flow/Interp.lean`) that every backend must match bit for bit, traps included.
3. **Trust is itemized.** Each build can say, per function, what is proven, what is checked at
   run time, what is only tested and what is assumed (`clever trust`). The trusted base is
   listed, not implied.

The measure we steer by is the number of lines a human must read to trust a program: laws and
contracts, the signatures of `export` and `extern` functions, every assumption, and the body of
every function its laws do not pin down (a function is pinned when its laws are proven and no
behaviour-changing mutant survives them, `clever spec-mutate`). It goes down only by writing a
law that pins more code or by removing an assumption. It is not yet printed by a command.

## What Clever refuses

- Speed from switched-off checks. No flag disables traps; `--use-proofs` removes a check only
  with a manifest entry whose hash matches the code being compiled.
- Undefined behaviour and unspecified results. Evaluation order, overflow, shifts, division,
  out-of-bounds access and traps are defined. A parallel loop means its sequential loop.
- Silent fallbacks. A GPU kernel that does not fit the kernel profile is a compile error, not a
  CPU run. A hardware intrinsic never falls back to variable-time code.
- Secret-dependent branches, indices, divisions and traps. The type checker rejects them; the
  one way out is an explicit `declassify`, which the trust report lists.
- Stored references, lifetimes, exceptions, inheritance, reflection and ambient authority.
- Features that need search to elaborate. Each construct elaborates locally, in near-linear time.
- Benchmarks without a baseline in the same run. Losses and ties are reported as plainly as wins.

## The design in brief

- **Ownership without lifetimes.** Values have one owner. `&T` and `&mut T` exist only as
  parameters: they are never stored or returned, and `f(&mut x)` means `x = f'(x)`, so a proof
  sees ordinary state passing. Reference counting appears only for values that are shared.
- **Define, accelerate, represent.** Machine integers and byte strings are defined simply in the
  logic (bit vectors, lists of bytes), computed fast by the checker with a proof that the fast
  version agrees, and represented as machine words and buffers in generated code. Proofs talk
  about the simple definitions; programs run on the fast layouts.
- **Two fragments.** Total functions and laws are visible to proofs; `partial`, `suspend` and
  effectful code is visible only through its contracts. Programs may call logic; logic never
  calls programs. I/O, time, randomness and the network are capability values passed down from
  `main`, so a library that is not given one cannot use it.
- **A compiler written in Lean 4.** Surface → Core (checked) → Flow (structured SSA) → targets.
  Lean's kernel is the trust root. Clever's own kernel, whose soundness is proven in Lean, checks
  most laws quickly; Lean checks the rest.
- **Supply chain.** No install scripts (`comptime` runs with no capabilities), and a lockfile that
  records each dependency's trust surface, so a change in what a dependency assumes or may do
  blocks the build until someone reviews it.

## Where Rust stays better

- Raw-memory systems code: OS kernels, drivers, allocators and intrusive data structures fit a
  model without stored references poorly.
- Reference-heavy designs: graphs of objects pointing at each other, long-lived borrows.
- Ecosystem and maturity: crates, tooling and a decade of production use.
- Laws cost effort. Code without laws is no better than Rust, only better labelled.

## Where it came from

Clever grew out of porting a Zcash node to Bend 2 (about 710k lines, 343 laws rechecked in Lean,
392,806 of 392,806 Halo 2 bundles agreeing with the reference). That showed AI could rewrite a
large critical system and match the original; it also hit walls that made it slow: no machine
integers, bytes as linked lists, a checker that blew up on long `let` chains, and generated code
too large to compile. Clever keeps what worked (laws beside code, a small checked kernel,
primitives specified before they are made fast) and removes those walls by design.
