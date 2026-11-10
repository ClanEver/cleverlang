import Clever.Core.Walk
import Clever.Proof.Sha256
import Clever.Pkg.Resolve

/-!
# Clever.Pkg.Lock — definition hashes and the trust surface in `clever.lock` (SPEC-v3 §8.3, §8.4)

Owner: `packages`. Pure: from the checked Core of a package build (every file of the root
package is a root, the laws of dependencies that mention a used definition are kept,
`Resolve.Options.depLaws`) it computes, **per dependency**, the lines `clever.lock` records,
and compares two such sets.

What a dependency contributes is only what the build **uses** (the definitions reachable
from the root package, §8.3), so an update that changes nothing used is no change. Per
dependency, sorted:

```
def <name> <kind> code=sha256:… spec=sha256:… [sig=(T1, &T2): R]   every used definition
requires <fn>#<k> <text>  /  ensures <fn>#<k> <text>                its contracts, as written
extern <symbol> pure=<b> models=<g|-> sig=(..): R                    every extern it declares
cap <class> models <model>                                           every capability class
intrinsic <name>                                                     hardware intrinsics and
                                                                     primitive families used
law <name> <proven|tested> <statement>                               its laws about used code
```

`proven` means the law carries a proof, which `clever prove` checks (and `clever update
--review` re-runs); `tested` that it has none. `unsafe` blocks, comptime, macros, floats and
`@fast` (§8.4) are added by the streams that build them (§15).

**Hashes.** Until the trust stream's canonical hash (§6.4, `clever hash`) is on `main`, a
definition's code hash is SHA-256 of its elaborated Core printed by `repr`, with every source
position and the source text of clauses removed, and with references by name; its spec hash
covers `ensures` and proofs. Because every used definition is listed, a change in a callee
shows as that callee's line even without a Merkle hash. Replacing `defHashes` by the §6.4
hash changes the lock's hash values, not its shape.
-/

namespace Clever.Pkg

open Clever.Core

/-- `repr` text without source positions (`{ line := l, col := c }`). -/
def stripPositions (s : String) : String :=
  match s.splitOn "{ line := " with
  | [] => s
  | first :: rest => rest.foldl (fun acc part =>
      -- part = "<l>, col := <c> }<more>"
      match part.splitOn " }" with
      | p :: more => if (p.splitOn ", col := ").length == 2 then acc ++ "_" ++ " }".intercalate more
                     else acc ++ "{ line := " ++ part
      | [] => acc ++ "{ line := " ++ part) first

def sha (s : String) : String := "sha256:" ++ Proof.Sha256.hexOfString s

def codeHashOf {α} [Repr α] (x : α) : String := sha (stripPositions (reprStr x))

/-- The parts of a function that run (body, contracts that are checked, the flags that change
code) and the parts that do not (laws about it). -/
def funcCode (f : Func) : Func :=
  { f with pos := {}, ensures := [], noabort := false, noabortStrict := false,
           requires := f.requires.map fun r => { r with text := "" }, eff := {} }

def funcSpec (f : Func) : List Ensures × Bool × Bool :=
  (f.ensures.map fun e => { e with text := "" }, f.noabort, f.noabortStrict)

/-- `(name, kind, code, spec)` for every definition of a program. -/
def defHashes (p : Program) : List (String × String × String × String) :=
  let fs := (p.funcs ++ p.generics).map fun f =>
    (f.name, (if f.isExtern then "extern" else if f.tparams.isEmpty then "fun" else "generic"),
     codeHashOf (funcCode f), codeHashOf (funcSpec f))
  let cs := p.consts.map fun c => (c.name, "const", codeHashOf { c with pos := {} }, codeHashOf ())
  let ds := p.datas.map fun d => (d.name, "data", codeHashOf d, codeHashOf ())
  let ls := p.laws.map fun l => (l.name, "law", codeHashOf ({ l with pos := {}, proof := none, proofPos := {} }),
    codeHashOf l.proof)
  fs ++ cs ++ ds ++ ls

/-- `(T1, &T2, &mut T3): R` -/
def sigOf (f : Func) : String :=
  let ps := f.params.map fun q =>
    (match q.mode with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ toString q.ty
  s!"({", ".intercalate ps}): {f.ret}"

/-- One line of the lock: its key (the first two words) and the rest. -/
structure Item where
  kind : String
  name : String
  rest : String
  deriving Repr, BEq, Inhabited

def Item.render (i : Item) : String :=
  s!"  {i.kind} {i.name}" ++ (if i.rest.isEmpty then "" else " " ++ i.rest)

/-- The package a gname belongs to: `a/b::x` is package `a.b`; anything else (an extern, a
prelude function, the root package's own names) is looked up in `owner`. -/
def pkgOf (owner : List (String × String)) (n : String) : Option String :=
  match n.splitOn "::" with
  | p :: _ :: _ => some (p.replace "/" ".")
  | _ => (owner.find? (·.1 == n)).map (·.2)

/-- One line, flattened (a statement spanning lines becomes one). -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != ""))

/-- The surface of every dependency used by the root package (see the module doc). -/
def surface (r : Resolved) (p : Program) : List (String × List Item) := Id.run do
  let owner := r.owner
  let dep (n : String) : Option String :=
    match pkgOf owner n with
    | some k => if k == r.rootPkg || k == "" then none else some k
    | none => none
  let hashes := defHashes p
  let hwFns := p.funcs.filterMap fun f => f.hw.map fun h => (f.name, h)
  let mut items : List (String × Item) := []
  for (n, kind, code, spec) in hashes do
    let some k := dep n | continue
    if kind == "law" then continue
    let sig := match (p.funcs ++ p.generics).find? (·.name == n) with
      | some f => " sig=" ++ sigOf f
      | none => ""
    items := items ++ [(k, { kind := "def", name := n, rest := s!"{kind} code={code} spec={spec}{sig}" })]
  for f in p.funcs ++ p.generics do
    let some k := dep f.name | continue
    for (rq, i) in f.requires.zipIdx do
      items := items ++ [(k, { kind := "requires", name := s!"{f.name}#{i + 1}", rest := oneLine rq.text })]
    for (en, i) in f.ensures.zipIdx do
      items := items ++ [(k, { kind := "ensures", name := s!"{f.name}#{i + 1}", rest := oneLine en.text })]
    if f.isExtern then
      let mo := f.models.getD "-"
      let rest := s!"pure={f.isPure} models={mo} sig={sigOf f}"
      items := items ++ [(k, { kind := "extern", name := f.name, rest })]
    -- hardware intrinsics and primitive families its code uses
    let mut used : List String := []
    for e in f.codeExprs do
      used := foldExpr (fun s e => match e with
        | .call _ _ c _ => match hwFns.find? (·.1 == c) with
          | some (_, h) => if s.contains h then s else s ++ [h]
          | none => s
        | .intrinsic _ op _ => let t := (reprStr op).replace "Clever.Core.Intrinsic." ""
                               if s.contains t then s else s ++ [t]
        | .prim _ op _ =>
          -- the primitive family: the constructor, without its operands
          let t := "prim." ++ (((reprStr op).replace "Clever.Prim." "").splitOn " ").headD ""
          if s.contains t then s else s ++ [t]
        | _ => s) used e
    for u in used do
      items := items ++ [(k, { kind := "intrinsic", name := oneLine u, rest := "" })]
  for (c, m) in p.caps do
    let some k := dep c | continue
    items := items ++ [(k, { kind := "cap", name := c, rest := s!"models {m}" })]
  for l in p.laws do
    let some k := dep l.name | continue
    let text := ((r.lawText.find? (·.1 == l.name)).map (·.2)).getD ""
    let st := if l.proof.isSome then "proven" else "tested"
    let rest := s!"{st} {oneLine text}"
    items := items ++ [(k, { kind := "law", name := l.name, rest })]
  let pkgs := (items.map (·.1)).eraseDups.mergeSort (· ≤ ·)
  return pkgs.map fun k =>
    let its := (items.filter (·.1 == k)).map (·.2) |>.eraseDups
    (k, its.mergeSort fun a b => a.kind < b.kind || (a.kind == b.kind && a.name ≤ b.name))

/-- The whole lock file. -/
structure LockFile where
  toolchain : List (String × String) := []
  deps : List (String × List Item) := []
  deriving Inhabited

def LockFile.render (l : LockFile) : String :=
  let head := "# clever.lock (SPEC-v3 §8.4): the trust surface of every dependency this package\n" ++
    "# uses. Written by `clever lock --accept`; `clever build` fails when it differs.\nversion 1\n"
  let tc := String.join (l.toolchain.map fun (k, v) => s!"toolchain {k} {v}\n")
  let ds := String.join (l.deps.map fun (k, its) =>
    s!"dep {k}\n" ++ String.join (its.map (·.render ++ "\n")))
  head ++ tc ++ ds

def parseLock (text : String) : Except String LockFile := do
  let mut l : LockFile := {}
  let mut cur : Option String := none
  let mut ln := 0
  for raw in text.splitOn "\n" do
    ln := ln + 1
    if raw.startsWith "#" || raw.trimAscii.isEmpty then continue
    if raw.startsWith "version " then
      unless raw == "version 1" do throw s!"clever.lock:{ln}: unknown version"
      continue
    if raw.startsWith "toolchain " then
      match ((raw.drop 10).toString.splitOn " ") with
      | k :: rest => l := { l with toolchain := l.toolchain ++ [(k, " ".intercalate rest)] }
      | [] => throw s!"clever.lock:{ln}: bad toolchain line"
      continue
    if raw.startsWith "dep " then
      let k := (raw.drop 4).toString
      cur := some k
      l := { l with deps := l.deps ++ [(k, [])] }
      continue
    if raw.startsWith "  " then
      let some k := cur | throw s!"clever.lock:{ln}: an item outside a `dep`"
      match ((raw.drop 2).toString.splitOn " ") with
      | kind :: name :: rest =>
        let it : Item := { kind, name, rest := " ".intercalate rest }
        l := { l with deps := l.deps.map fun (k', its) => if k' == k then (k', its ++ [it]) else (k', its) }
      | _ => throw s!"clever.lock:{ln}: bad item"
      continue
    throw s!"clever.lock:{ln}: unexpected line"
  return l

private def statusOf (i : Item) : String := (i.rest.splitOn " ").headD ""

private def describe (i : Item) : String :=
  match i.kind with
  | "def" => s!"definition {i.name}"
  | "extern" => s!"extern {i.name}"
  | "law" => s!"law {i.name}"
  | "cap" => s!"capability class {i.name}"
  | "intrinsic" => s!"intrinsic {i.name}"
  | "requires" => s!"requires {i.name}"
  | "ensures" => s!"ensures {i.name}"
  | k => s!"{k} {i.name}"

/-- What changed from `old` to `new`, one line per change (`crypto: new extern ext_foo`). -/
def diff (old new : LockFile) : List String := Id.run do
  let mut out : List String := []
  for (k, v) in new.toolchain do
    match old.toolchain.find? (·.1 == k) with
    | some (_, v0) => if v0 != v then out := out ++ [s!"toolchain: {k} changed from {v0} to {v}"]
    | none => out := out ++ [s!"toolchain: new {k} {v}"]
  for (k, v) in old.toolchain do
    unless new.toolchain.any (·.1 == k) do out := out ++ [s!"toolchain: {k} {v} no longer used"]
  let pkgs := ((old.deps ++ new.deps).map (·.1)).eraseDups.mergeSort (· ≤ ·)
  for k in pkgs do
    let o := ((old.deps.find? (·.1 == k)).map (·.2)).getD []
    let n := ((new.deps.find? (·.1 == k)).map (·.2)).getD []
    if o.isEmpty && !n.isEmpty then out := out ++ [s!"{k}: new dependency"]
    if n.isEmpty && !o.isEmpty then out := out ++ [s!"{k}: no longer used"]
    for i in n do
      match o.find? (fun j => j.kind == i.kind && j.name == i.name) with
      | none => out := out ++ [s!"{k}: new {describe i}"]
      | some j =>
        if j.rest == i.rest then continue
        let msg := match i.kind with
          | "law" =>
            if statusOf j != statusOf i then s!"law {i.name} changed from {statusOf j} to {statusOf i}"
            else s!"law {i.name} changed: {i.rest}"
          | "def" =>
            let part (r : String) (p : String) := ((r.splitOn s!"{p}=").drop 1).headD "" |>.splitOn " " |>.headD ""
            let what := (if part j.rest "code" != part i.rest "code" then ["code"] else []) ++
              (if part j.rest "spec" != part i.rest "spec" then ["spec"] else [])
            let sigOf (r : String) := ((r.splitOn " sig=").drop 1).headD ""
            let sd := if sigOf j.rest != sigOf i.rest then s!"; signature {sigOf j.rest} -> {sigOf i.rest}" else ""
            s!"definition {i.name} changed ({", ".intercalate what}){sd}"
          | _ => s!"{describe i} changed: {j.rest} -> {i.rest}"
        out := out ++ [s!"{k}: {msg}"]
    for j in o do
      unless n.any (fun i => j.kind == i.kind && j.name == i.name) do
        out := out ++ [s!"{k}: {describe j} removed"]
  return out

end Clever.Pkg
