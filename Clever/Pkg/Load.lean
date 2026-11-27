import Clever.Syntax.Lexer
import Clever.Syntax.Parse.Packages
import Clever.Proof.Sha256
import Clever.Pkg.Manifest
import Clever.Pkg.Resolve

/-!
# Clever.Pkg.Load — finding the packages of a build (SPEC-v3 §8.1–§8.3, §8.5)

Owner: `packages`. The IO half of package loading: it reads manifests, finds every package
of the build and builds the combined source that `Pkg.Resolve` reads (see there).

* A file whose first line is `package a.b` belongs to the package whose `clever.toml` is in
  the **same directory** and says `name = "a.b"`; every `.clv` file of that directory is in
  the package (each must start with the same header).
* A file without a header that has `import` lines is a single-file program; its imports
  name the dependencies of the nearest `clever.toml` in its directory or above (a
  workspace manifest, which has `[deps]` and no `[package]`, or a package manifest, whose
  own package is then importable too).
* A file with neither is an ordinary single-file program, read as it is.

Dependencies are found through `[deps]`: `path` (relative to the manifest) or, when only
`hash` is given, the store entry `<store>/sha256-<hex>` written by `clever fetch`. When a
`hash` is given it is checked against the package's **content hash**: SHA-256 over its
`clever.toml`, its `.clv` files and the C files its `[link] objects` lists (paths inside
the package), sorted by relative path, each as `path NUL size NUL bytes`. The store
is `$CLEVER_CACHE/store`, else `~/.clever/store`.

A build reads nothing else: no environment variable other than `CLEVER_CACHE` (here) and
`HOME` (to find `~/.clever`), no clock, no network (§8.5).

The old textual `import "file.clv"` is an error that names the package import to write.
-/

namespace Clever.Pkg

open System (FilePath)

/-- A package of the build. -/
structure PkgInfo where
  name : String
  dir : FilePath
  manifest : Manifest
  /-- The `.clv` files directly in `dir`, sorted. -/
  files : List FilePath
  deriving Inhabited

def manifestFile : String := "clever.toml"

/-- `p` relative to the working directory when it is below it (paths in messages). -/
def display (p : FilePath) : IO String := do
  let cwd ← IO.currentDir
  let real ← try IO.FS.realPath p catch _ => pure p
  let c := cwd.toString ++ "/"
  if real.toString.startsWith c then return (real.toString.drop c.length).toString
  return p.toString

/-- Is `name` a Clever source file (`.clvr` canonical, `.clv` legacy alias)? -/
def isSourceFile (name : String) : Bool :=
  name.endsWith ".clvr" || name.endsWith ".clv"

/-- The `.clvr`/`.clv` files of a directory, sorted by name. -/
def clvFiles (dir : FilePath) : IO (List FilePath) := do
  let es ← dir.readDir
  let fs := es.toList.filter (fun e => isSourceFile e.fileName) |>.map (·.path)
  return fs.mergeSort (fun a b => a.toString ≤ b.toString)

/-- The files that make up a package: `clever.toml`, the `.clvr`/`.clv` files of its directory and
the `[link] objects` its manifest lists, as paths relative to the directory, sorted. -/
def packageFiles (dir : FilePath) : IO (List String) := do
  let es ← dir.readDir
  let mut names := (es.toList.map (·.fileName)).filter (fun n => isSourceFile n || n == manifestFile)
  if names.contains manifestFile then
    if let .ok m := parseManifest manifestFile (← IO.FS.readFile (dir / manifestFile)) then
      for o in m.objects do
        if o.startsWith "/" || (o.splitOn "/").contains ".." then
          throw (IO.userError s!"{← display (dir / manifestFile)}: a [link] object is a path inside the package, not `{o}`")
        names := names ++ [o]
  return names.eraseDups.mergeSort (· ≤ ·)

/-- The content hash of a package directory (see the module doc), `sha256:<hex>`. -/
def contentHash (dir : FilePath) : IO String := do
  let mut buf : ByteArray := .empty
  for n in ← packageFiles dir do
    let bytes ← IO.FS.readBinFile (dir / n)
    buf := buf ++ n.toUTF8 ++ ByteArray.mk #[0] ++ (toString bytes.size).toUTF8 ++ ByteArray.mk #[0] ++ bytes
  return "sha256:" ++ Proof.Sha256.hex buf

def storeRoot : IO FilePath := do
  if let some c ← IO.getEnv "CLEVER_CACHE" then return (c : FilePath) / "store"
  let home := (← IO.getEnv "HOME").getD "."
  return (home : FilePath) / ".clever" / "store"

def storeDir (hash : String) : IO FilePath := do
  return (← storeRoot) / ("sha256-" ++ (hash.drop 7).toString)

def readManifest (dir : FilePath) : IO Manifest := do
  let f := dir / manifestFile
  let shown ← display f
  unless ← f.pathExists do throw (IO.userError s!"{shown}: no such file")
  match parseManifest shown (← IO.FS.readFile f) with
  | .ok m => pure m
  | .error e => throw (IO.userError e)

/-- The nearest directory at or above `dir` that has a `clever.toml`. -/
partial def findManifestUp (dir : FilePath) : IO (Option FilePath) := do
  let real ← try IO.FS.realPath dir catch _ => pure dir
  if ← (real / manifestFile).pathExists then return some real
  match real.parent with
  | some p => if p == real then return none else findManifestUp p
  | none => return none

/-- Where a dependency of the package in `fromDir` lives, its hash checked. -/
def depDir (fromDir : FilePath) (d : Dep) : IO FilePath := do
  let dir ← match d.path with
    | some p => pure (fromDir / p)
    | none =>
      let s ← storeDir (d.hash.getD "")
      unless ← (s / manifestFile).pathExists do
        throw (IO.userError s!"dependency `{d.name}` ({d.hash.getD ""}) is not in the store; run `clever fetch`")
      pure s
  unless ← (dir / manifestFile).pathExists do
    throw (IO.userError s!"dependency `{d.name}`: no {manifestFile} in {← display dir}")
  if let some h := d.hash then
    let got ← contentHash dir
    if got != h then
      throw (IO.userError s!"dependency `{d.name}` in {← display dir} has content hash {got}, but the manifest pins {h}")
  try IO.FS.realPath dir catch _ => pure dir

/-- Every package reachable through `[deps]` from a manifest (in `dir`), the manifest's own
package (if it has one) first. -/
partial def collect (dir : FilePath) (m : Manifest)
    (override : List (String × FilePath) := []) : IO (List PkgInfo) := do
  let mut out : Array PkgInfo := #[]
  if let some n := m.name then
    out := out.push { name := n, dir, manifest := m, files := ← clvFiles dir }
  let mut queue : List (FilePath × Dep) := m.deps.map (dir, ·)
  while !queue.isEmpty do
    let (from_, d) := queue.head!
    queue := queue.tail
    let ddir ← match override.find? (·.1 == d.name) with
      | some (_, p) => pure p
      | none => depDir from_ d
    if let some o := out.find? (·.name == d.name) then
      if o.dir != ddir then
        throw (IO.userError s!"package `{d.name}` is found in two places: {← display o.dir} and {← display ddir}")
      continue
    let dm ← readManifest ddir
    unless dm.name == some d.name do
      throw (IO.userError s!"dependency `{d.name}`: {← display (ddir / manifestFile)} declares package `{dm.name.getD "(none)"}`")
    out := out.push { name := d.name, dir := ddir, manifest := dm, files := ← clvFiles ddir }
    queue := queue ++ dm.deps.map (ddir, ·)
  return out.toList

/-- A textual `import "path"` line (SPEC-v1), if `line` is one. -/
def textualImport (line : String) : Option String :=
  let t := line.trimAscii.toString
  if !t.startsWith "import \"" then none else
  match (t.drop 8).toString.splitOn "\"" with
  | path :: _ :: [] => if path != "" then some path else none
  | _ => none

/-- The header of a source text (`package`, imports), if it lexes. -/
def headerOf (text : String) : Syntax.Parse.Packages.Header :=
  match Syntax.Lexer.tokenize text with
  | .ok toks => match Syntax.Parse.Packages.splitHeader toks with
    | .ok (h, _) => h
    | .error _ => {}
  | .error _ => {}

/-- Refuse textual imports, naming the package import to write. -/
def refuseTextual (file : FilePath) (text : String) : IO Unit := do
  let mut ln := 0
  for line in text.splitOn "\n" do
    ln := ln + 1
    let some rel := textualImport line | continue
    let target := (file.parent.getD ".") / rel
    let hint ← try
        let h := headerOf (← IO.FS.readFile target)
        match h.pkg with
        | some (_, p) => pure s!"write `import {p}.*` or `import {p}.{"{"}names}` and list `{p}` in [deps] of clever.toml"
        | none => pure s!"put {rel} in a package (a directory with clever.toml whose files start with `package <name>`) and import it"
      catch _ => pure "put the file in a package and import it"
    throw (IO.userError s!"{← display file}:{ln}:1: textual `import \"{rel}\"` was replaced by package imports (SPEC-v3 §8.1): {hint}")

/-- The files of a build as a combined source (`Pkg.Resolve`). `entry` is the program's
first file; `rootPkg` its package (`""` for a single file); `pkgs` every package. -/
def combine (entry : FilePath) (rootPkg : String) (rootDeps : List String) (mode : String)
    (pkgs : List PkgInfo) : IO String := do
  let entryReal ← try IO.FS.realPath entry catch _ => pure entry
  let mut out := ← IO.FS.readFile entry
  refuseTextual entry out
  for p in pkgs do
    for f in p.files do
      let real ← try IO.FS.realPath f catch _ => pure f
      if real == entryReal then continue
      let text ← IO.FS.readFile f
      refuseTextual f text
      out := out ++ "\n" ++ fileMarker p.name (p.manifest.deps.map (·.name)) (← display f) ++ "\n" ++ text
  out := out ++ "\n" ++ entryMarker rootPkg rootDeps mode (← display entry) ++ "\n"
  return out

/-- Read the program rooted at `file`: the file itself when it uses no package, else the
combined source of its build. `override` replaces dependency directories (update review). -/
def loadSource (file : String) (override : List (String × FilePath) := []) : IO String := do
  let path : FilePath := file
  let text ← IO.FS.readFile path
  let h := headerOf text
  if h.pkg.isNone && h.imports.isEmpty then
    refuseTextual path text
    return text
  let dir := path.parent.getD "."
  match h.pkg with
  | some (_, name) =>
    unless ← (dir / manifestFile).pathExists do
      throw (IO.userError s!"{← display path}: `package {name}` needs a {manifestFile} with `name = \"{name}\"` in {← display dir}")
    let m ← readManifest dir
    unless m.name == some name do
      throw (IO.userError s!"{← display path}: the file says `package {name}` but {← display (dir / manifestFile)} is package `{m.name.getD "(none)"}`")
    let pkgs ← collect dir m override
    combine path name (m.deps.map (·.name)) "file" pkgs
  | none =>
    let some mdir ← findManifestUp dir
      | throw (IO.userError s!"{← display path}: `import` needs a {manifestFile} with [deps] in this directory or above")
    let m ← readManifest mdir
    let pkgs ← collect mdir m override
    let deps := m.deps.map (·.name) ++ (m.name.map ([·])).getD []
    combine path "" deps "file" pkgs

/-- The combined source of a whole package (`clever build`, `clever lock`): every file of
the package in `dir` is a root. -/
def loadPackage (dir : FilePath) (override : List (String × FilePath) := []) :
    IO (String × Manifest × List PkgInfo) := do
  let m ← readManifest dir
  let some name := m.name
    | throw (IO.userError s!"{← display (dir / manifestFile)} has no [package]: a workspace manifest is not built as a package")
  let real ← try IO.FS.realPath dir catch _ => pure dir
  let pkgs ← collect real m override
  let some first := (pkgs.headD default).files.head?
    | throw (IO.userError s!"package `{name}` in {← display dir} has no .clvr file")
  let src ← combine first name (m.deps.map (·.name)) "package" pkgs
  return (src, m, pkgs)

end Clever.Pkg
