/-!
# Clever.Trust.Json — the JSON of `clever trust --json` (SPEC-v3 §6.1)

A small value type and a deterministic printer: object keys in the order given, two-space
indentation, one array element per line, so that `diff` between two reports is readable.
Owner: `trust`.
-/

namespace Clever.Trust

inductive J where
  | null
  | bool (b : Bool)
  | num (n : Nat)
  | str (s : String)
  | arr (xs : List J)
  | obj (kvs : List (String × J))
  deriving Inhabited, BEq

def J.quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\t' then "\\t"
    else if c.toNat < 32 then
      let h := Nat.toDigits 16 c.toNat
      "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
    else c.toString) ++ "\""

/-- Is the value printed on one line? (scalars, and arrays/objects of scalars only) -/
def J.flat : J → Bool
  | .arr xs => xs.all fun | .arr _ | .obj _ => false | _ => true
  | .obj kvs => kvs.all fun | (_, .arr _) | (_, .obj _) => false | _ => true
  | _ => true

partial def J.render (ind : String := "") : J → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => J.quote s
  | .arr [] => "[]"
  | .obj [] => "{}"
  | j@(.arr xs) =>
    if j.flat && xs.length ≤ 8 then "[" ++ ", ".intercalate (xs.map (·.render ind)) ++ "]"
    else
      let ind' := ind ++ "  "
      "[\n" ++ ",\n".intercalate (xs.map fun x => ind' ++ x.render ind') ++ "\n" ++ ind ++ "]"
  | j@(.obj kvs) =>
    if j.flat && kvs.length ≤ 6 then
      "{" ++ ", ".intercalate (kvs.map fun (k, v) => J.quote k ++ ": " ++ v.render ind) ++ "}"
    else
      let ind' := ind ++ "  "
      "{\n" ++ ",\n".intercalate (kvs.map fun (k, v) => ind' ++ J.quote k ++ ": " ++ v.render ind') ++
        "\n" ++ ind ++ "}"

end Clever.Trust
