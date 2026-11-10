import Clever.Core.Walk

/-!
# Clever.Core.Kernel — the kernel profile at `kernel fun` declarations (SPEC-v3 §5.2)

A `kernel fun` is an ordinary logic function: CPU code may call it, and there it means what
it says. What the keyword adds is a promise checked **at the declaration**, not only at a
launch: the function and everything it calls can run as GPU code. The profile has two
halves.

* **Core rules** (`check`, here, on elaborated Core before `Caps.run`): no `extern`
  (reached through any call), no `partial fun`, no recursion, no heap value and no
  capability in the signature of the function or of anything it calls.
* **Flow rules** (`Flow.GpuKernel.checkKernelFuns`, run by `Driver.frontend` on the
  unoptimized lowering): the profile `par(gpu) for` bodies are held to (SPEC-v1 §10.5: no
  `par for`, `Vec`, hardware intrinsic, pointer kept in memory or chosen at run time
  between arrays) plus no heap allocation.

Errors read `line:col: kernel fun f: <rule>`, at the declaration of `f` (the offending
callee is named in the rule).

Owner: `gpu`.
-/

namespace Clever.Core.Kernel

open Clever (Pos)

/-- Is `t` a capability type of `p` (before `Caps.run` substitutes the models)? -/
partial def isCapTy (p : Program) : Ty → Bool
  | .record n => p.caps.any (·.1 == n)
  | .array e _ | .slice e => isCapTy p e
  | .tuple ts => ts.any (isCapTy p)
  | _ => false

def err {α : Type} (f : Func) (rule : String) : Except String α :=
  throw (f.pos.errorAt s!"kernel fun {f.name}: {rule}")

/-- The Core half of the profile, for every `kernel fun` of `p`. -/
def check (p : Program) : Except String Unit := do
  for f in p.funcs do
    unless f.isKernel do continue
    if f.isExtern then err f "a `kernel fun` needs a body"
    for n in p.reach [f.name] do
      let some g := p.findFunc? n | continue
      if g.isExtern then
        err f s!"calls the extern function `{g.name}`, which cannot run on the GPU"
      if g.isPartial || g.eff.partial then
        err f s!"`{g.name}` is a `partial fun`; GPU code is total"
      unless g.recGroup.isEmpty do
        err f s!"`{g.name}` is recursive; GPU code has no call stack for recursion"
      for q in g.params do
        if q.ty.isHeap then
          err f s!"parameter `{q.name}` of `{g.name}` is a heap value ({q.ty}); GPU code cannot allocate or free"
        if isCapTy p q.ty then
          err f s!"parameter `{q.name}` of `{g.name}` is a capability; GPU code has no host to act on"
      if g.ret.isHeap then
        err f s!"`{g.name}` returns a heap value ({g.ret}); GPU code cannot allocate or free"

end Clever.Core.Kernel
