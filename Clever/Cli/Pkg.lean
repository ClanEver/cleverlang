import Clever.Driver
import Clever.Pkg.Load
import Clever.Pkg.Lock
import Clever.Proof.Prove
import Clever.Cli.Core

/-!
# Clever.Cli.Pkg — `clever build`, `lock`, `fetch`, `update` (SPEC-v3 §8.3–§8.6)

Owner: `packages`.

    clever build [DIR] [-o OUT] [--target c|wasm-c]
        build the package in DIR (default `.`): every file is a root and every file's
        `export`s are exports. Fails when the trust surface of the dependencies differs from
        DIR/clever.lock (§8.4), printing each difference. Writes OUT/<name>.c (or .wasm.c)
        and compiles each `[link] objects` C file of the build's packages to
        OUT/<package>-<stem>.o with $CLEVER_CC (else clang) and fixed flags, in the package's
        directory; OUT defaults to DIR/build.
    clever lock [DIR] [--accept]
        compare the surface with clever.lock (exit 1 when they differ); with --accept write
        it. The only command that writes the lock.
    clever fetch [DIR]
        copy every dependency into the store (`$CLEVER_CACHE/store`, else ~/.clever/store)
        under its content hash, checking a pinned `hash`; `git = .., rev = ..` sources are
        cloned with `git`. The only command that may use the network.
    clever update DEP --to PATH [--dir DIR] [--review] [--accept]
        the dependency DEP replaced by the package at PATH: print every change of the
        surface (signatures, contracts, laws and their status, externs, capabilities,
        intrinsics) and, with --review, re-prove the new version's laws with `clever prove`.
        --accept writes the lock and points DEP in DIR/clever.toml at PATH (with its hash).

Hermetic (§8.5): a build reads the package, its dependencies' directories or the store, and
the toolchain; of the environment only `CLEVER_CC`, `CLEVER_CACHE`, `HOME` (for the
default store) and `PATH`. The toolchain's identity (the compiler binary's hash, and the C
compiler's version and hash when `[link]` objects exist) is part of the lock.
-/

namespace Clever.Cli.Pkg

open System (FilePath)
open Clever.Pkg

def usage : List String :=
  ["clever build [DIR] [-o OUT] [--target c|wasm-c]",
   "clever lock [DIR] [--accept]",
   "clever fetch [DIR]",
   "clever update DEP --to PATH [--dir DIR] [--review] [--accept]"]

def hashFile (p : FilePath) : IO String := do
  return "sha256:" ++ Proof.Sha256.hex (← IO.FS.readBinFile p)

/-- `CLEVER_CC`, else `clang` on `PATH`. -/
def ccCmd : IO String := do return (← IO.getEnv "CLEVER_CC").getD "clang"

/-- The binary a command name resolves to on `PATH`. -/
def which (cmd : String) : IO (Option FilePath) := do
  if cmd.contains '/' then return some cmd
  for d in ((← IO.getEnv "PATH").getD "").splitOn ":" do
    if d.isEmpty then continue
    let p : FilePath := (d : FilePath) / cmd
    if ← p.pathExists then return some p
  return none

/-- The toolchain lines of the lock. -/
def toolchain (pkgs : List PkgInfo) : IO (List (String × String)) := do
  let mut out : List (String × String) := [("clever", ← hashFile (← IO.appPath))]
  if pkgs.any (!·.manifest.objects.isEmpty) then
    let cc ← ccCmd
    let some bin ← which cc | throw (IO.userError s!"C compiler `{cc}` not found on PATH")
    let v ← IO.Process.output { cmd := cc, args := #["--version"] }
    let line := ((v.stdout.splitOn "\n").headD "").trimAscii.toString
    out := out ++ [("cc", s!"{← hashFile bin} {line}")]
  return out

/-- Checked Core of a package build with the laws of its dependencies (the surface). -/
def surfaceOf (src : String) : Except String (Resolved × Core.Program) := do
  let r ← (Pkg.resolve src { depLaws := true }).mapError (Pkg.relocate src)
  let ast ← (Driver.finishParse r.prog src).mapError (Pkg.relocate src)
  let core ← (Driver.checkAst ast).mapError (Pkg.relocate src)
  return (r, core)

/-- The lock a package in `dir` would have now. -/
def computeLock (dir : FilePath) (override : List (String × FilePath) := []) :
    IO (LockFile × Manifest × List PkgInfo × String) := do
  let (src, m, pkgs) ← loadPackage dir override
  match surfaceOf src with
  | .error e => throw (IO.userError (Driver.formatError (← display dir) e))
  | .ok (r, core) =>
    return ({ toolchain := ← toolchain pkgs, deps := surface r core }, m, pkgs, src)

def lockPath (dir : FilePath) : FilePath := dir / "clever.lock"

def readLock (dir : FilePath) : IO (Option LockFile) := do
  let p := lockPath dir
  unless ← p.pathExists do return none
  match parseLock (← IO.FS.readFile p) with
  | .ok l => return some l
  | .error e => throw (IO.userError s!"{← display dir}/{e}")

def withErrors (act : IO UInt32) : IO UInt32 := do
  try act catch e => IO.eprintln s!"clever: {e}"; return 1

def cmdLock (dir : FilePath) (accept : Bool) : IO UInt32 := withErrors do
  let (new, _, _, _) ← computeLock dir
  if accept then
    IO.FS.writeFile (lockPath dir) new.render
    let n := new.deps.foldl (fun a (_, is) => a + is.length) 0
    IO.println s!"wrote {← display (lockPath dir)}: {new.deps.length} dependencies, {n} items"
    return 0
  match ← readLock dir with
  | none =>
    IO.print new.render
    IO.eprintln s!"clever lock: no {← display (lockPath dir)}; the surface above is what `clever lock --accept` records"
    return 1
  | some old =>
    let d := diff old new
    if d.isEmpty then IO.println s!"{← display (lockPath dir)} is up to date"; return 0
    for l in d do IO.println l
    return 1

/-- Compile `[link]` objects with fixed flags, in the package directory (relative paths, so
the object does not depend on where the package is). -/
def compileObjects (out : FilePath) (pkgs : List PkgInfo) : IO (List FilePath) := do
  let mut made : List FilePath := []
  for p in pkgs do
    for o in p.manifest.objects do
      let stem := (o : FilePath).fileStem.getD o
      let outAbs ← IO.FS.realPath out
      let obj := outAbs / (p.name.replace "." "_" ++ "-" ++ stem ++ ".o")
      let cc ← ccCmd
      let args := #["-O2", "-std=c11", "-ffreestanding", "-fno-ident", "-c", o, "-o", obj.toString]
      let r ← IO.Process.output { cmd := cc, cwd := some p.dir, args }
      if r.exitCode != 0 then
        throw (IO.userError s!"compiling {o} of package `{p.name}`: {r.stderr}")
      made := made ++ [obj]
  return made

def cmdBuild (dir : FilePath) (out : Option String) (target : String) : IO UInt32 := withErrors do
  let (new, m, pkgs, src) ← computeLock dir
  let some old ← readLock dir
    | throw (IO.userError s!"no {← display (lockPath dir)}: review the surface with `clever lock` and record it with `clever lock --accept`")
  let d := diff old new
  unless d.isEmpty do
    for l in d do IO.eprintln l
    IO.eprintln s!"clever build: the trust surface differs from {← display (lockPath dir)}; review it and run `clever lock --accept`"
    return 1
  let outDir : FilePath := (out.map (· : String → FilePath)).getD (dir / "build")
  IO.FS.createDirAll outDir
  let name := (m.name.getD "pkg").replace "." "_"
  let text ← match target with
    | "c" => pure (Driver.compileC src)
    | "wasm-c" => pure (Driver.compileWasmC src)
    | t => throw (IO.userError s!"clever build: unknown target {t} (c, wasm-c)")
  match text with
  | .error e => IO.eprintln (Driver.formatError (← display dir) (Pkg.relocate src e)); return 1
  | .ok c =>
    let f := outDir / (name ++ (if target == "c" then ".c" else ".wasm.c"))
    IO.FS.writeFile f c
    let objs ← compileObjects outDir pkgs
    let more := if objs.isEmpty then "" else s!" and {objs.length} object(s)"
    IO.println s!"built {m.name.getD ""}: {← display f}{more}"
    return 0

/-- Copy a package's manifest and sources into the store. -/
def storePackage (src : FilePath) (h : String) : IO FilePath := do
  let dst ← storeDir h
  IO.FS.createDirAll dst
  for n in ← packageFiles src do
    if let some d := (dst / n).parent then IO.FS.createDirAll d
    IO.FS.writeBinFile (dst / n) (← IO.FS.readBinFile (src / n))
  let got ← contentHash dst
  unless got == h do throw (IO.userError s!"store entry {dst} has hash {got}, expected {h}")
  return dst

def cmdFetch (dir : FilePath) : IO UInt32 := withErrors do
  let m ← readManifest dir
  let mut queue : List (FilePath × Dep) := m.deps.map (dir, ·)
  let mut seen : List String := []
  while !queue.isEmpty do
    let (from_, d) := queue.head!
    queue := queue.tail
    if seen.contains d.name then continue
    seen := seen ++ [d.name]
    let pdir ← match d.path, d.git with
      | some p, _ => pure (from_ / p)
      | none, some url =>
        let tmp ← IO.FS.createTempDir
        let c ← IO.Process.output { cmd := "git", args := #["clone", "--quiet", url, tmp.toString] }
        if c.exitCode != 0 then throw (IO.userError s!"git clone {url}: {c.stderr}")
        if let some rev := d.rev then
          let r ← IO.Process.output { cmd := "git", args := #["-C", tmp.toString, "checkout", "--quiet", rev] }
          if r.exitCode != 0 then throw (IO.userError s!"git checkout {rev}: {r.stderr}")
        pure tmp
      | none, none =>
        if d.url.isSome then throw (IO.userError s!"dependency `{d.name}`: not implemented yet: fetching a tarball `url`")
        -- only a hash: it must already be in the store
        let s ← storeDir (d.hash.getD "")
        unless ← (s / manifestFile).pathExists do
          throw (IO.userError s!"dependency `{d.name}` ({d.hash.getD ""}) has no source to fetch from and is not in the store")
        pure s
    let h ← contentHash pdir
    if let some want := d.hash then
      unless want == h do throw (IO.userError s!"dependency `{d.name}`: fetched content has hash {h}, the manifest pins {want}")
    let dst ← storePackage pdir h
    IO.println s!"fetched {d.name} {h}"
    let dm ← readManifest dst
    queue := queue ++ dm.deps.map (pdir, ·)
    let _ := dst
  return 0

/-- Point dependency `dep` of the manifest text at `path` with `hash`. -/
def rewriteDep (text dep path hash : String) : Except String String := do
  let lines := text.splitOn "\n"
  let mut inDeps := false
  let mut out : Array String := #[]
  let mut done := false
  for l in lines do
    let t := l.trimAscii.toString
    if t.startsWith "[" then inDeps := t == "[deps]"
    if inDeps && !done && (t.startsWith (dep ++ " ") || t.startsWith (dep ++ "=") ||
        t.startsWith ("\"" ++ dep ++ "\"")) then
      let key := if dep.contains '.' then "\"" ++ dep ++ "\"" else dep
      out := out.push s!"{key} = {"{"} path = \"{path}\", hash = \"{hash}\" }"
      done := true
    else out := out.push l
  unless done do throw s!"clever.toml has no dependency `{dep}` in [deps]"
  return "\n".intercalate out.toList

/-- The relative path from directory `base` to `target` (both absolute). -/
def relPath (base target : FilePath) : String := Id.run do
  let bs := base.components.filter (· != "")
  let ts := target.components.filter (· != "")
  let mut i := 0
  while i < bs.length && i < ts.length && bs[i]! == ts[i]! do i := i + 1
  let ups := List.replicate (bs.length - i) ".."
  let rest := ts.drop i
  let parts := ups ++ rest
  return if parts.isEmpty then "." else "/".intercalate parts

def cmdUpdate (dir : FilePath) (dep : String) (to : FilePath) (review accept : Bool) :
    IO UInt32 := withErrors do
  let some old ← readLock dir
    | throw (IO.userError s!"no {← display (lockPath dir)}: run `clever lock --accept` first")
  let toReal ← IO.FS.realPath to
  let (new, m, pkgs, _) ← computeLock dir [(dep, toReal)]
  unless m.deps.any (·.name == dep) || pkgs.any (·.name == dep) do
    throw (IO.userError s!"`{dep}` is not a dependency of package `{m.name.getD ""}`")
  IO.println s!"update {dep} -> {← display to}"
  let d := (diff old new).filter fun l => l.startsWith (dep ++ ":") || l.startsWith "toolchain:"
  if d.isEmpty then IO.println "  no change to what this package uses"
  for l in d do IO.println s!"  {l}"
  let mut ok := true
  if review then
    -- the laws of the new version are re-proven here, not trusted from its publisher
    IO.println s!"re-proving the laws of {dep} (clever prove):"
    let some p := pkgs.find? (·.name == dep) | throw (IO.userError s!"`{dep}` was not loaded")
    let cacheDir ← IO.FS.createTempDir
    for f in p.files do
      let src ← Pkg.loadSource f.toString
      match Driver.frontend src with
      | .error e => IO.println s!"  {← display f}: does not check: {Driver.formatError (← display f) e}"; ok := false
      | .ok core =>
        if core.laws.isEmpty && !(core.funcs.any (·.ensures.any (·.proof.isSome))) then continue
        let (_, entries, _) ← Proof.checkLaws core cacheDir true
        for e in entries do
          IO.println s!"  {e.status}  {e.name}  ({← display f})"
          if e.status == "failed" then ok := false
  if accept then
    if !ok then throw (IO.userError "not accepted: a law of the new version failed")
    let h ← contentHash toReal
    let mpath := dir / manifestFile
    match rewriteDep (← IO.FS.readFile mpath) dep (relPath (← IO.FS.realPath dir) toReal) h with
    | .error e => throw (IO.userError e)
    | .ok t => IO.FS.writeFile mpath t
    IO.FS.writeFile (lockPath dir) new.render
    IO.println s!"accepted: {← display mpath} points `{dep}` at {← display to} ({h}); {← display (lockPath dir)} written"
  else
    IO.println "lock unchanged (--accept records it)"
  return (if ok then 0 else 4)

def dispatch (argv : List String) : Option (IO UInt32) :=
  let flag (f : String) (xs : List String) := (xs.contains f, xs.filter (· != f))
  match argv with
  | "build" :: rest =>
    let (out, rest) := Cli.Core.takeOpt "-o" rest
    let (t, rest) := Cli.Core.takeOpt "--target" rest
    match rest with
    | [] => some (cmdBuild "." out (t.getD "c"))
    | [d] => some (cmdBuild d out (t.getD "c"))
    | _ => none
  | "lock" :: rest =>
    let (acc, rest) := flag "--accept" rest
    match rest with
    | [] => some (cmdLock "." acc)
    | [d] => some (cmdLock d acc)
    | _ => none
  | "fetch" :: rest =>
    match rest with
    | [] => some (cmdFetch ".")
    | [d] => some (cmdFetch d)
    | _ => none
  | "update" :: rest =>
    let (to, rest) := Cli.Core.takeOpt "--to" rest
    let (dir, rest) := Cli.Core.takeOpt "--dir" rest
    let (review, rest) := flag "--review" rest
    let (accept, rest) := flag "--accept" rest
    match rest, to with
    | [dep], some p => some (cmdUpdate (dir.getD ".") dep p review accept)
    | _, _ => none
  | _ => none

end Clever.Cli.Pkg
