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
-/

namespace Clever.Proof

open Clever.Backend.LeanModel (ModelParts LawPart modelParts)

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
def manifestText (leanVersion source : String) (es : List Entry) : String :=
  "{ \"version\": 1, \"lean\": " ++ jsonStr leanVersion ++ ", \"source\": " ++ jsonStr source ++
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
under the manifest's Lean version. A stale, edited or foreign manifest matches nothing. -/
def accepted (core : Core.Program) (manifest : String) :
    Except String (List (String × Nat × String)) := do
  let (lean, entries) := parseManifest manifest
  let parts ← modelParts core modelName
  pure <| (keys lean parts).filterMap fun k =>
    match k.law.function with
    | some f =>
      if k.law.kind == "ensures" &&
          entries.any (fun e => e.name == k.law.name && e.key == k.key && e.status == "proven")
      then some (f, k.law.index, k.key) else none
    | none => none

end Clever.Proof
