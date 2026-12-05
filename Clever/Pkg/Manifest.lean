/-!
# Clever.Pkg.Manifest — `clever.toml` (SPEC-v3 §8.2)

Owner: `packages`. A small TOML subset, enough for the manifest of §8.2 and nothing more:

* `# comments`, blank lines, `[section]` headers (`[package]`, `[deps]`, `[link]`, `[build]`);
* `key = value` with a bare (`[A-Za-z0-9_-]+`) or `"quoted"` key (dotted package names in
  `[deps]` are quoted: `"crypto.sha" = { path = "../sha" }`);
* values: `"strings"` (escapes `\"` and `\\`), integers, `true`/`false`, one-line arrays
  `[v, ...]` and one-line inline tables `{ k = v, ... }`.

Anything else is an error with its line number. Unknown sections and keys are errors too:
a manifest is a build input, and a misspelt key must not be silently ignored.

```toml
[package]
name = "ledger.balances"
[deps]
std   = { hash = "sha256:…" }                       # the content hash pins it
codec = { path = "../codec", hash = "sha256:…" }
[link]
objects = ["c/blake2b.c"]
[build]
limits = { heap = "64 MiB", stack = "1 MiB" }
budget = { code = "200 KiB" }
consensus = true
```

A manifest without `[package]` is a **workspace manifest**: it only lists `[deps]`, for files
that have no `package` header (single-file programs that import packages).

The build system (`Clever/Pkg/Build.lean`, `clever build`) adds, all declarative (no build
scripts, nothing runs at build time but the compiler and the C compiler):

```toml
[workspace]                       # `clever build/lock/fetch` act on every member
members = ["packages/wire", "packages/node"]

[deps]
json = { path = "../json", caps = [] }        # capability budget: may use no capability,
http = { path = "../http", caps = ["Net"] }   # extern or unsafe code beyond the list

[override]                        # root manifest only: every reference to `crypto`, at any
crypto = { path = "../crypto-v2", hash = "sha256:…" }   # depth, uses this one

[[bin]]                           # executables (`main(io: Io)`); without any, main.clvr
name = "node"
entry = "main.clvr"

[[test]]                          # `clever test-pkg` / `clever build --tests`
name = "unit"
entry = "tests/unit.clvr"

[profile.release]                 # only: opt-level, lto, debug, tv, require-noabort
opt-level = 2
```

`[[name]]` is the only TOML table-array form read; each one adds a table.
-/

namespace Clever.Pkg

inductive TVal where
  | str (s : String)
  | int (n : Nat)
  | bool (b : Bool)
  | arr (xs : List TVal)
  | table (kvs : List (String × TVal))
  deriving Repr, BEq, Inhabited

/-- One dependency: `name = { path = "..", hash = "sha256:.." }`. -/
structure Dep where
  name : String
  path : Option String := none
  hash : Option String := none
  /-- `git = "url", rev = "commit"` or `url = "...tar"`: fetched by `clever fetch` only. -/
  git  : Option String := none
  rev  : Option String := none
  url  : Option String := none
  /-- `caps = ["Net", ...]`: the capability budget of the dependency (and of everything it
  depends on): the capability classes, and `extern` / `unsafe`, it may use. `none`: no budget. -/
  caps : Option (List String) := none
  deriving Repr, BEq, Inhabited

/-- A `[[bin]]` or `[[test]]` target: an executable whose entry file has `main(io: Io)`. -/
structure Target where
  name  : String
  entry : String
  /-- `sandbox = true` (`[[bin]]` only): the executable installs the kernel sandbox of the
  capabilities it can exercise before `main` runs (`clever build --sandbox` for every target;
  `Backend.Sandbox`). -/
  sandbox : Bool := false
  deriving Repr, BEq, Inhabited

structure Manifest where
  /-- `[package] name`; `none` for a workspace manifest. -/
  name : Option String := none
  deps : List Dep := []
  objects : List String := []
  heap : Option String := none
  stack : Option String := none
  codeBudget : Option String := none
  consensus : Bool := false
  /-- `[workspace] members = [..]`: directories of member packages (relative). -/
  members : List String := []
  /-- The manifest has a `[workspace]` section. -/
  workspace : Bool := false
  bins : List Target := []
  tests : List Target := []
  /-- `[profile.NAME]` overrides, as `key ↦ value` text (`Pkg.Build.withOverrides`). -/
  profiles : List (String × List (String × String)) := []
  /-- `[override]`: every reference to the package, transitively, uses this one. -/
  overrides : List Dep := []
  deriving Repr, Inhabited

private def isBare (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-'

private partial def skipWs (cs : List Char) : List Char :=
  match cs with
  | c :: r => if c == ' ' || c == '\t' || c == '\r' then skipWs r else cs
  | [] => []

/-- A string body after the opening quote: the string and the rest after the closing one. -/
private partial def strBody (cs : List Char) (acc : String) : Except String (String × List Char) :=
  match cs with
  | '\\' :: c :: r =>
    if c == '"' || c == '\\' then strBody r (acc.push c) else .error s!"unknown escape `\\{c}`"
  | '"' :: r => .ok (acc, r)
  | c :: r => strBody r (acc.push c)
  | [] => .error "unterminated string"

private def key (cs : List Char) : Except String (String × List Char) := do
  let cs := skipWs cs
  match cs with
  | '"' :: r => strBody r ""
  | _ =>
    let k := cs.takeWhile isBare
    if k.isEmpty then throw "expected a key"
    pure (String.ofList k, cs.drop k.length)

mutual
private partial def value (cs : List Char) : Except String (TVal × List Char) := do
  let cs := skipWs cs
  match cs with
  | '"' :: r => let (s, r) ← strBody r ""; pure (.str s, r)
  | '[' :: r => arrItems (skipWs r) []
  | '{' :: r => tblItems (skipWs r) []
  | _ =>
    let w := cs.takeWhile isBare
    let rest := cs.drop w.length
    match String.ofList w with
    | "true" => pure (.bool true, rest)
    | "false" => pure (.bool false, rest)
    | s =>
      match s.toNat? with
      | some n => pure (.int n, rest)
      | none => throw s!"expected a value, got `{s}`"

private partial def arrItems (cs : List Char) (acc : List TVal) : Except String (TVal × List Char) := do
  match cs with
  | ']' :: r => pure (.arr acc, r)
  | _ =>
    let (v, r) ← value cs
    match skipWs r with
    | ',' :: r => arrItems (skipWs r) (acc ++ [v])
    | ']' :: r => pure (.arr (acc ++ [v]), r)
    | _ => throw "expected `,` or `]` in an array"

private partial def tblItems (cs : List Char) (acc : List (String × TVal)) :
    Except String (TVal × List Char) := do
  match cs with
  | '}' :: r => pure (.table acc, r)
  | _ =>
    let (k, r) ← key cs
    let r := skipWs r
    let '=' :: r := r | throw s!"expected `=` after `{k}`"
    let (v, r) ← value r
    if acc.any (·.1 == k) then throw s!"`{k}` is set twice"
    match skipWs r with
    | ',' :: r => tblItems (skipWs r) (acc ++ [(k, v)])
    | '}' :: r => pure (.table (acc ++ [(k, v)]), r)
    | _ => throw "expected `,` or `}` in an inline table"
end

/-- The line without a trailing `# comment` (a `#` inside a string stays). -/
private def uncomment (l : String) : String := Id.run do
  let mut out : String := ""
  let mut inStr := false
  let mut esc := false
  for c in l.toList do
    if !inStr && c == '#' then break
    if inStr && !esc && c == '"' then inStr := false
    else if !inStr && c == '"' then inStr := true
    esc := inStr && !esc && c == '\\'
    out := out.push c
  return out

/-- Sections in order, each with its keys in order. -/
def parseToml (text : String) : Except String (List (String × List (String × TVal))) := do
  let mut secs : Array (String × List (String × TVal)) := #[("", [])]
  let mut ln := 0
  for raw in text.splitOn "\n" do
    ln := ln + 1
    let l := (uncomment raw).trimAscii.toString
    if l.isEmpty then continue
    let fail {α} (m : String) : Except String α := .error s!"line {ln}: {m}"
    if l.startsWith "[[" then
      unless l.endsWith "]]" do fail "expected `]]` to close the table array header"
      let name := ((l.drop 2).dropEnd 2).trimAscii.toString
      if name.isEmpty || !(name.all fun c => isBare c || c == '.') then
        fail s!"bad table array name `{name}`"
      -- each `[[name]]` is one more table of the array `name`
      secs := secs.push ("[[" ++ name ++ "]]", [])
      continue
    if l.startsWith "[" then
      unless l.endsWith "]" do fail "expected `]` to close the section header"
      let name := ((l.drop 1).dropEnd 1).trimAscii.toString
      if name.isEmpty || !(name.all fun c => isBare c || c == '.') then
        fail s!"bad section name `{name}`"
      if secs.any (·.1 == name) then fail s!"section `[{name}]` appears twice"
      secs := secs.push (name, [])
      continue
    let (k, r) ← (key l.toList).mapError (s!"line {ln}: " ++ ·)
    let r := skipWs r
    let '=' :: r := r | fail s!"expected `=` after `{k}`"
    let (v, r) ← (value r).mapError (s!"line {ln}: " ++ ·)
    unless (skipWs r).isEmpty do fail "unexpected text after the value"
    let (sn, kvs) := secs.back!
    if kvs.any (·.1 == k) then fail s!"`{k}` is set twice in `[{sn}]`"
    secs := secs.pop.push (sn, kvs ++ [(k, v)])
  return secs.toList

private def strOf (where_ k : String) : TVal → Except String String
  | .str s => .ok s
  | _ => .error s!"`{k}` in {where_} must be a string"

/-- One `name = { path = .., hash = .., caps = [..] }` of `[deps]` or `[override]`. -/
def parseDep (file k : String) (v : TVal) (isOverride : Bool) : Except String Dep := do
  let err {α} (m : String) : Except String α := .error s!"{file}: {m}"
  let what := if isOverride then "override" else "dependency"
  let .table fs := v | err s!"{what} `{k}` must be an inline table `{"{"} path = \"..\", hash = \"sha256:..\" }`"
  let mut d : Dep := { name := k }
  for (f, x) in fs do
    if f == "caps" then
      if isOverride then err s!"override `{k}`: `caps` belongs to the dependency in [deps]"
      let .arr xs := x | err s!"dependency `{k}`: `caps` must be an array of capability names"
      let cs ← xs.mapM fun c => (strOf s!"dependency `{k}`" f c).mapError (s!"{file}: " ++ ·)
      for c in cs do
        unless !c.isEmpty && c.all (fun ch => ch.isAlphanum || ch == '_') do
          err s!"dependency `{k}`: `{c}` is not a capability name"
      d := { d with caps := some cs }
      continue
    let s ← (strOf s!"{what} `{k}`" f x).mapError (s!"{file}: " ++ ·)
    match f with
    | "path" => d := { d with path := some s }
    | "hash" =>
      unless s.startsWith "sha256:" && s.length == 71 do
        err s!"{what} `{k}`: `hash` must be `sha256:` and 64 hex digits"
      d := { d with hash := some s }
    | "git" => d := { d with git := some s }
    | "rev" => d := { d with rev := some s }
    | "url" => d := { d with url := some s }
    | _ => err s!"{what} `{k}`: unknown key `{f}` (path, hash, git, rev, url{if isOverride then "" else ", caps"})"
  if d.path.isNone && d.hash.isNone then
    err s!"{what} `{k}` needs a `path` or a `hash`"
  if (d.git.isSome || d.url.isSome) && d.hash.isNone then
    err s!"{what} `{k}`: a git or url source must be pinned by `hash`"
  return d

/-- Parse and check a manifest. `file` is only used in messages. -/
def parseManifest (file text : String) : Except String Manifest := do
  let secs ← (parseToml text).mapError (s!"{file}: " ++ ·)
  let err {α} (m : String) : Except String α := .error s!"{file}: {m}"
  let mut m : Manifest := {}
  for (sn, kvs) in secs do
    match sn with
    | "" => unless kvs.isEmpty do err "keys must be inside a section (`[package]`, `[deps]`, ...)"
    | "package" =>
      for (k, v) in kvs do
        match k with
        | "name" =>
          let n ← (strOf "[package]" k v).mapError (s!"{file}: " ++ ·)
          let ok := !n.isEmpty && (n.splitOn ".").all fun s =>
            !s.isEmpty && s.all (fun c => c.isAlphanum || c == '_') && !(s.get 0).isDigit
          unless ok do err s!"package name `{n}` must be dotted identifiers (`a.b`)"
          if (n.splitOn ".").head? == some "self" then err s!"package name `{n}`: `self` is reserved (`import self.net..` names this package's own modules)"
          m := { m with name := some n }
        | _ => err s!"unknown key `{k}` in [package] (only `name`)"
      if m.name.isNone then err "[package] needs `name`"
    | "deps" =>
      for (k, v) in kvs do
        let d ← parseDep file k v false
        m := { m with deps := m.deps ++ [d] }
    | "override" =>
      for (k, v) in kvs do
        let d ← parseDep file k v true
        if m.overrides.any (·.name == k) then err s!"`{k}` is overridden twice"
        m := { m with overrides := m.overrides ++ [d] }
    | "workspace" =>
      for (k, v) in kvs do
        match k, v with
        | "members", .arr xs =>
          let ms ← xs.mapM fun x => (strOf "[workspace]" k x).mapError (s!"{file}: " ++ ·)
          for x in ms do
            if x.startsWith "/" then err s!"[workspace] member `{x}` must be a relative path"
          m := { m with members := ms }
        | _, _ => err s!"unknown key `{k}` in [workspace] (only `members = [\"..\"]`)"
      m := { m with workspace := true }
    | "[[bin]]" | "[[test]]" =>
      let mut name : Option String := none
      let mut entry : Option String := none
      let mut sandbox := false
      for (k, v) in kvs do
        if k == "sandbox" && sn == "[[bin]]" then
          match v with
          | .bool b => sandbox := b; continue
          | _ => err s!"{sn} `sandbox` is `true` or `false`"
        let x ← (strOf sn k v).mapError (s!"{file}: " ++ ·)
        match k with
        | "name" =>
          unless !x.isEmpty && x.all (fun c => c.isAlphanum || c == '_' || c == '-') do
            err s!"{sn} name `{x}` must be letters, digits, `_` and `-`"
          name := some x
        | "entry" =>
          if x.startsWith "/" || (x.splitOn "/").contains ".." then
            err s!"{sn} entry `{x}` must be a path inside the package"
          entry := some x
        | _ => err s!"unknown key `{k}` in {sn} (name, entry{if sn == "[[bin]]" then ", sandbox" else ""})"
      let some n := name | err s!"{sn} needs `name`"
      let some e := entry | err s!"{sn} `{n}` needs `entry`"
      let t : Target := { name := n, entry := e, sandbox }
      if sn == "[[bin]]" then
        if m.bins.any (·.name == n) then err s!"two [[bin]] targets are named `{n}`"
        m := { m with bins := m.bins ++ [t] }
      else
        if m.tests.any (·.name == n) then err s!"two [[test]] targets are named `{n}`"
        m := { m with tests := m.tests ++ [t] }
    | "link" =>
      for (k, v) in kvs do
        match k, v with
        | "objects", .arr xs =>
          let os ← xs.mapM fun x => (strOf "[link]" k x).mapError (s!"{file}: " ++ ·)
          m := { m with objects := os }
        | _, _ => err s!"unknown key `{k}` in [link] (only `objects = [\"..\"]`)"
    | "build" =>
      for (k, v) in kvs do
        match k, v with
        | "limits", .table fs =>
          for (f, x) in fs do
            let s ← (strOf "[build] limits" f x).mapError (s!"{file}: " ++ ·)
            match f with
            | "heap" => m := { m with heap := some s }
            | "stack" => m := { m with stack := some s }
            | _ => err s!"unknown limit `{f}` (heap, stack)"
        | "budget", .table fs =>
          for (f, x) in fs do
            let s ← (strOf "[build] budget" f x).mapError (s!"{file}: " ++ ·)
            match f with
            | "code" => m := { m with codeBudget := some s }
            | _ => err s!"unknown budget `{f}` (code)"
        | "consensus", .bool b => m := { m with consensus := b }
        | _, _ => err s!"unknown or ill-typed key `{k}` in [build] (limits, budget, consensus)"
    | s =>
      if s.startsWith "profile." then
        let pn := (s.drop 8).toString
        unless ["dev", "release", "asan", "freestanding"].contains pn do
          err s!"unknown profile `[{s}]` (profile.dev, profile.release, profile.asan, profile.freestanding)"
        let mut kv : List (String × String) := []
        for (k, v) in kvs do
          let t ← match k, v with
            | "opt-level", .int n => pure (toString n)
            | "opt-level", .str x => pure x
            | "lto", .bool b => pure (toString b)
            | "debug", .bool b => pure (toString b)
            | "require-noabort", .bool b => pure (toString b)
            | "tv", .str x => pure x
            | _, _ => err s!"unknown or ill-typed key `{k}` in [{s}] (opt-level, lto, debug, tv, require-noabort)"
          kv := kv ++ [(k, t)]
        m := { m with profiles := m.profiles ++ [(pn, kv)] }
      else err s!"unknown section `[{s}]` (package, deps, link, build, workspace, override, profile.*, [[bin]], [[test]])"
  -- a dependency is named by its package name; each once
  let names := m.deps.map (·.name)
  if names.eraseDups.length != names.length then err "a dependency is listed twice"
  if names.any (fun n => (n.splitOn ".").head? == some "self") then err "a dependency named `self`: `self` is reserved (`import self..` names this package's own modules)"
  return m

end Clever.Pkg
