import Clever.Core.Core
import Clever.Core.Walk
import Clever.Core.Caps
import Clever.Core.Recursion

/-!
# Clever.Core.Native — native alternatives (`@native(g)`, SPEC-v1 §8.5)

`@native(g) fun f(..): T { reference }` keeps `f`'s body as the reference and names `g`, an
ordinary function of the program with `f`'s signature. The interpreter, the Lean model, the
kernel, the JS target and both wasm routes run the reference: for them the attribute means
nothing. The optimized C build (`clever c`, `--exe`, the host of `clever metal`) calls `g`
wherever the program calls `f` (`apply`, from `Driver.buildFlow` / `buildMetal`), so `g` can
be written for what only that target runs well (vectors). The wasm routes keep the
reference because a module whose source holds no `Vec` is promised to be wasm MVP plus
multi-value (SPEC-v1 §7.4): calling a vector alternative there would make every program
that checks UTF-8 a SIMD module.

"`g` computes what `f` computes" is **assumed**: it is a law of the library that states
`g(x) == f(x)`, tested by `clever test` (the interpreter runs both bodies there) and by
every differential test (the interpreter, wasm and JS run `f`, C runs `g`), and listed by
`clever trust` (`Trust.Report`). Nothing proves it.

`check` (in `Driver.checkAstWith`, after `Effects.run`) makes the pair well formed. The
attribute is accepted only in the compiler's prelude and in package `std`
(`Driver.finishParse`, `Pkg.resolve`).

Owner: `utf8-native`.
-/

namespace Clever.Core.Native

/-- The pairs `(reference, alternative)` of a program, in source order. -/
def pairs (p : Program) : List (String × String) :=
  p.funcs.filterMap fun f => f.native.map (f.name, ·)

/-- The functions `f` calls: in its body and in its `requires` clauses (both run). -/
def callees (f : Func) : List String :=
  (((f.body.map Recursion.callsOf).getD []) ++ f.requires.flatMap (Recursion.callsOf ·.clause)).map (·.1)

/-- Can `src` reach `dst` through calls (zero or more)? -/
def reaches (p : Program) (src dst : String) : Bool := Id.run do
  let mut seen : List String := []
  let mut work := [src]
  while !work.isEmpty do
    let n := work.head!
    work := work.tail
    if n == dst then return true
    if seen.contains n then continue
    seen := n :: seen
    if let some f := p.findFunc? n then work := callees f ++ work
  return false

/-- Every `@native(g) fun f` of the program is a well-formed pair:

* `g` is a function of the program, not `f` itself, and a plain one: not `extern`,
  `export`, `partial`, `suspend`, `kernel`, generic, an intrinsic or itself `@native`, with
  no `requires` (the call sites of `f` check `f`'s contract, which is empty too: Elab);
* the two have the same parameters (mode, type, secrecy labels) and result;
* `g` has no effect `f` lacks: it is logic like `f`, and it has a trap site only if `f` has
  one, so "no trap" claims about callers of `f` stay claims about the native build;
* `f` is not recursive and `g` does not reach `f`: the rewrite turns every call of `f`,
  also the ones under `g`, into a call of `g`, and so it adds no cycle to the call graph
  (`Recursion.check` ran before it). -/
def check (p : Program) : Except String Unit := do
  for f in p.funcs do
    let some g := f.native | continue
    let err (m : String) : Except String Unit :=
      throw (f.pos.errorAt s!"`@native({g}) fun {f.name}`: {m} (SPEC-v1 §8.5)")
    if g == f.name then err "a function cannot be its own alternative"
    let some gf := p.findFunc? g
      | err s!"the alternative `{g}` is not a function of this program"
    if gf.isExtern || gf.isExport || gf.isPartial || gf.isSuspend || gf.isKernel || gf.hw.isSome ||
        gf.native.isSome || !gf.tparams.isEmpty || gf.instOf.isSome || !gf.requires.isEmpty then
      err s!"the alternative `{g}` must be a plain `fun` (no `export`, `extern`, `partial`, `suspend`, `kernel`, `@hw`, `@native`, type parameters or `requires`)"
    let sig (h : Func) := (h.params.map fun q => (q.mode, q.ty, q.labels), h.ret, h.retLabels)
    if sig f != sig gf then
      let show_ (h : Func) :=
        "(" ++ ", ".intercalate (h.params.map fun q => q.mode.toString ++ toString q.ty) ++ s!"): {h.ret}"
      err s!"signature mismatch: `{f.name}` is {show_ f} and `{g}` is {show_ gf}"
    if gf.eff.partial || gf.eff.suspend then
      err s!"the alternative `{g}` must be logic (it is partial or suspends)"
    if gf.eff.abort && !f.eff.abort then
      err s!"the alternative `{g}` can trap and `{f.name}` cannot"
    if !f.recGroup.isEmpty then err "the reference is recursive"
    if reaches p g f.name then
      err s!"the alternative `{g}` calls `{f.name}` (directly or through its callees): on a native target that call would be a call of `{g}`"

/-- The program the optimized C build compiles: every call of a function with an alternative is
a call of the alternative. The reference keeps its body (it is no longer called, unless
the host calls it). A program with no `@native` function is unchanged. -/
def apply (p : Program) : Program :=
  let ps := pairs p
  if ps.isEmpty then p else
  let callee : String → String := fun n => (ps.lookup n).getD n
  { p with funcs := p.funcs.map (Caps.substFunc id callee id id) }

end Clever.Core.Native
