import Clever.Backend.LeanModel
import Clever.Proof.Sha256

/-!
# Clever.Proof.Key — proof keys and the proof manifest (SPEC-v1 §11.4)

A **key** names exactly what a law's proof was checked against: the SHA-256 of the string
`clever-proof-key-v1`, the Lean version, the model prelude, the model text of the program's
records, constants and functions, the law's statement, its proof text, and the keys of the
earlier laws whose names occur in the proof text. The spec hashes only the declarations a
statement depends on; this implementation hashes all of them. That is coarser (a change
anywhere in the program invalidates every key) and never accepts more.

The **manifest** is the JSON file `clever prove` writes: one line per law. `accepted`
recomputes the keys from the source being compiled and keeps the `ensures` laws whose
entry has that exact key and `status: proven`; only those license an assumption (§6.4).
A `proven-native` entry never does.

Verdicts of Clever's kernel (`proven (clever kernel)`, SPEC-v3 §9.7) license assumptions
too, for `ensures` clauses and loop invariants, but only when the manifest's
`source_sha256` is the SHA-256 of the very source being compiled (the text `clever prove`
read, imports included): the kernel checks the Core program, which a model-text key does
not cover in every detail (the Lean model leaves out `suspend` functions, for one), so any
edit of the source drops every kernel verdict. An invariant also needs its start proven on
every path (`start` in the entry's message is not `where used`); its key covers the source,
the invariant's name and its scripts (`invariantKey`).
-/

namespace Clever.Proof

open Clever.Backend.LeanModel (ModelParts LawPart modelParts)

/-- The status word of a law checked by Clever's kernel (SPEC-v3 §9.6). -/
def kernelStatus : String := "proven (clever kernel)"

/-- The hash a manifest records of the source it was proven from (`source_sha256`). -/
def sourceHash (src : String) : String := "sha256:" ++ Sha256.hexOfString src

/-- The key of loop invariant `name` (`f.invariant.k`) of `src` with its `start` and `step`
scripts: any edit of the source changes it. -/
def invariantKey (src name : String) (start step : Option String) : String :=
  "sha256:" ++ Sha256.hexOfString ("\x00".intercalate
    ["clever-invariant-v1", src, name, start.getD "", step.getD ""])

/-- The marker of an invariant in the list `accepted` returns: `(f, k, invMark ++ key)` is
loop invariant `k` of `f` (`Func.loopInvs`), every other entry an `ensures` clause. -/
def invMark : String := "invariant "

/-- The module name every model is checked under (keys must not depend on a file name). -/
def modelName : String := "Model"

/-- One law with its key. -/
structure Keyed where
  law : LawPart
  key : String

/-- Keys of every law of the model, in emission order. -/
def keys (leanVersion : String) (m : ModelParts) : List Keyed :=
  m.laws.foldl (fun (acc : List Keyed) l =>
    let proof := "\n".intercalate l.proof
    -- keys of earlier laws the proof text names (it may use them as lemmas)
    let used := acc.filter fun k => (proof.splitOn k.law.lean).length > 1
    let text := "\x00".intercalate
      (["clever-proof-key-v1", leanVersion, m.prelude, m.decls, l.stmt, proof] ++ used.map (·.key))
    acc ++ [{ law := l, key := "sha256:" ++ Sha256.hexOfString text }]) []

/-- An entry of the manifest. -/
structure Entry where
  name    : String
  kind    : String := "law"
  function : Option String := none
  key     : String
  /-- `proven`, `proven-native`, `unproven` or `failed`. -/
  status  : String
  axioms  : List String := []
  message : String := ""
  deriving Repr, Inhabited

def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c.toNat < 32 then " " else c.toString) ++ "\""

def Entry.json (e : Entry) : String :=
  let fields := [s!"\"name\": {jsonStr e.name}", s!"\"kind\": {jsonStr e.kind}"] ++
    (e.function.map fun f => s!"\"function\": {jsonStr f}").toList ++
    [s!"\"key\": {jsonStr e.key}", s!"\"status\": {jsonStr e.status}"] ++
    (if e.status == "proven" || e.status == "proven-native" then
      [s!"\"axioms\": [{", ".intercalate (e.axioms.map jsonStr)}]",
       s!"\"native\": {if e.status == "proven-native" then "true" else "false"}"] else []) ++
    (if e.message.isEmpty then [] else [s!"\"message\": {jsonStr e.message}"])
  "{ " ++ ", ".intercalate fields ++ " }"

/-- The manifest file: one law per line (the reader relies on that). -/
def manifestText (leanVersion source : String) (es : List Entry) (srcHash : String := "") :
    String :=
  "{ \"version\": 1, \"lean\": " ++ jsonStr leanVersion ++ ", \"source\": " ++ jsonStr source ++
    (if srcHash.isEmpty then "" else ", \"source_sha256\": " ++ jsonStr srcHash) ++
    ",\n  \"laws\": [\n    " ++ ",\n    ".intercalate (es.map (·.json)) ++ " ] }\n"

/-- The string value of `"field": "value"` in one line of JSON. -/
def fieldOf (line field : String) : Option String :=
  match line.splitOn s!"\"{field}\": \"" with
  | _ :: rest :: _ => some ((rest.splitOn "\"").headD "")
  | _ => none

/-- `(lean version, entries)` of a manifest written by `manifestText`. Lines that do not
look like an entry are ignored, so a damaged manifest accepts nothing. -/
def parseManifest (text : String) : String × List Entry :=
  let lines := text.splitOn "\n"
  let lean := (lines.findSome? fun l => fieldOf l "lean").getD ""
  (lean, lines.filterMap fun l => do
    let name ← fieldOf l "name"
    let key ← fieldOf l "key"
    let status ← fieldOf l "status"
    pure { name, key, status, kind := (fieldOf l "kind").getD "law",
           function := fieldOf l "function" })

/-- The `ensures` clauses the manifest proves for **this** program: `(function, k, key)`
for every entry with `status: proven` whose key equals the key recomputed from `core`
under the manifest's Lean version. A stale, edited or foreign manifest matches nothing.

With `src` (the source `core` was elaborated from), also the verdicts of Clever's kernel,
if the manifest was written for exactly that source (`source_sha256`): `ensures` clauses
`proven (clever kernel)` with a matching key, and loop invariants `(f, k, invMark ++ key)`
whose key is `invariantKey` of this source and whose start was proven on every path. -/
def accepted (core : Core.Program) (manifest : String) (src : String := "") :
    Except String (List (String × Nat × String)) := do
  let (lean, entries) := parseManifest manifest
  let lines := manifest.splitOn "\n"
  let recorded := (lines.findSome? fun l => fieldOf l "source_sha256").getD ""
  let kernelOk := !src.isEmpty && !recorded.isEmpty && recorded == sourceHash src
  let parts ← modelParts core modelName
  let ens := (keys lean parts).filterMap fun k =>
    match k.law.function with
    | some f =>
      if k.law.kind == "ensures" &&
          entries.any (fun e => e.name == k.law.name && e.key == k.key &&
            (e.status == "proven" || (kernelOk && e.status == kernelStatus)))
      then some (f, k.law.index, k.key) else none
    | none => none
  if !kernelOk then return ens
  -- the invariants: the message is on the entry's line (`parseManifest` keeps only the fields
  -- it needs), so the line is looked up again
  let invLine (name key : String) : Option String := lines.find? fun l =>
    fieldOf l "name" == some name && fieldOf l "key" == some key &&
      fieldOf l "status" == some kernelStatus && fieldOf l "kind" == some "invariant"
  let invs := core.funcs.flatMap fun f => f.loopInvs.zipIdx.filterMap fun (li, k) =>
    let name := s!"{f.name}.invariant.{k}"
    let key := invariantKey src name li.start li.step
    match invLine name key with
    | some l =>
      let msg := (fieldOf l "message").getD ""
      if msg.startsWith "invariant (data)" && (msg.splitOn "start where used").length == 1 then
        some (f.name, k, invMark ++ key)
      else none
    | none => none
  return ens ++ invs

end Clever.Proof
