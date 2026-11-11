import Clever.Syntax.Token
import Clever.Core.Types

/-!
# Clever.Core.MapGen — `Map<K, V>` and `Set<K>` (SPEC-v3 §2.2, §2.9; owner `bytes`)

Map v3.0 is a sorted run of entries in one byte buffer (§2.9: "a sorted `Buf<Pair<K,V>>`
with binary search, O(n) insert"): each entry is the key's little-endian bytes followed by
the value's, `ES = KS + VS` bytes, in ascending key order, with no two equal keys. A `Set<K>`
is the same with no value (`VS = 0`). Elab types a map `Ty.adt "std$Map" [K, V]` (a set
`std$Set [K]`), so a map is never confused with its bytes, and `Core/Strings.lean` erases it
to `Bytes` like a `String`: moves, drops, `share()` and copy-on-write are those of `Bytes`.

The operations are ordinary Clever functions over the bytes, written below once per pair of
key and value types the program names (`Map<U64, U32>` makes `clvMap_U64_U32_find`, ...),
and appended to the program like the prelude (`Driver.withPrelude`). Elab's methods
(`get`, `set`, ...) call them. Keys: `U8`, `U16`, `U32`, `U64`, `Bool` (unsigned order,
`false < true`); values: those and nothing else yet.
-/

namespace Clever.Core.MapGen

/-- Byte size of a key or value type name; `none` if maps do not take it yet. -/
def sizeOf? : String → Option Nat
  | "Bool" | "U8" => some 1
  | "U16" => some 2
  | "U32" => some 4
  | "U64" => some 8
  | _ => none

/-- The prefix of the helpers of `Map<K, V>` (`v = none`: `Set<K>`). -/
def prefixOf (k : String) (v : Option String) : String :=
  match v with
  | some v => s!"clvMap_{k}_{v}_"
  | none => s!"clvSet_{k}_"

/-- An expression reading a `t` at byte offset `off` of the byte view `b`. -/
def load (t b off : String) : String :=
  match t with
  | "Bool" => s!"({b}[{off}] != 0u8)"
  | "U8" => s!"{b}[{off}]"
  | _ => s!"{b}.loadLe{(sizeOf? t).getD 8 * 8}({off})"

/-- A statement storing `x : t` at byte offset `off` of `b`. -/
def store (t b off x : String) : String :=
  match t with
  | "Bool" => s!"{b}[{off}] = if ({x}) \{ 1u8 } else \{ 0u8 }"
  | "U8" => s!"{b}[{off}] = {x}"
  | _ => s!"{b}.storeLe{(sizeOf? t).getD 8 * 8}({off}, {x})"

/-- `a < b` for keys of type `t` (`false < true` for `Bool`). -/
def less (t a b : String) : String :=
  if t == "Bool" then s!"(!{a} && {b})" else s!"({a} < {b})"

/-- The helper prefix and entry size of a map or set type (Elab's `std$Map` / `std$Set`). -/
def info? : Clever.Core.Ty → Option (String × Nat)
  | .adt "std$Map" [k, v] =>
    let ks := (sizeOf? (toString k)).getD 0
    let vs := (sizeOf? (toString v)).getD 0
    some (prefixOf (toString k) (some (toString v)), ks + vs)
  | .adt "std$Set" [k] =>
    some (prefixOf (toString k) none, (sizeOf? (toString k)).getD 0)
  | _ => none

/-- The Clever source of the helpers of `Map<k, v>` (`v = none`: `Set<k>`). -/
def source (k : String) (v : Option String) : String :=
  let ks := (sizeOf? k).getD 8
  let vs := (v.bind sizeOf?).getD 0
  let es := ks + vs
  let P := prefixOf k v
  let E := s!"{es}u64"
  let key (i : String) := load k "m" s!"{i} * {E}"
  let common := s!"
// the first entry index whose key is not below `k` (binary search)
fun {P}find(m: &Bytes, k: {k}): U64 \{
  var lo = 0u64
  var hi = m.len / {E}
  while (lo < hi) decreases (hi - lo) \{
    val mid = lo + (hi - lo) / 2u64
    if ({less k (key "mid") "k"}) \{ lo = mid + 1u64 } else \{ hi = mid }
  }
  lo
}

fun {P}len(m: &Bytes): U64 = m.len / {E}

fun {P}has(m: &Bytes, k: {k}): Bool \{
  val i = {P}find(m, k)
  i < m.len / {E} && {key "i"} == k
}

fun {P}key(m: &Bytes, i: U64): {k} = {key "i"}

fun {P}first(m: &Bytes): {k}? = if (m.len == 0u64) \{ null } else \{ Some({key "0u64"}) }

fun {P}last(m: &Bytes): {k}? = if (m.len == 0u64) \{ null } else \{ Some({key s!"(m.len / {E} - 1u64)"}) }

// move the bytes `[from, n)` of `s` up by one entry (backwards, 8 bytes at a time; the
// view is unique, so the writes need no reference-count check)
fun {P}up(s: &mut Bytes, from: U64, n: U64) \{
  var j = n
  while (j >= from + 8u64) decreases (j) \{
    j = j - 8u64
    s.storeLe64(j + {E}, s.loadLe64(j))
  }
  while (j > from) decreases (j) \{
    j = j - 1u64
    s[j + {E}] = s[j]
  }
}

// move the bytes `[to + ES, n)` of `s` down by one entry (forwards)
fun {P}down(s: &mut Bytes, to: U64, n: U64) \{
  var j = to
  while (j + 8u64 + {E} <= n) decreases (n - j) \{
    s.storeLe64(j, s.loadLe64(j + {E}))
    j = j + 8u64
  }
  while (j + {E} < n) decreases (n - j) \{
    s[j] = s[j + {E}]
    j = j + 1u64
  }
}

// a gap of one entry at index `i` (the entries from `i` on move up)
fun {P}open(m: &mut Buf<U8>, i: U64) \{
  val n = m.len
  m.resize(n + {E}, 0u8)
  {P}up(m, i * {E}, n)
}

// remove the entry at index `i` (the entries after it move down)
fun {P}close(m: &mut Buf<U8>, i: U64) \{
  val n = m.len
  {P}down(m, i * {E}, n)
  m.truncate(n - {E})
}
"
  match v with
  | none => common ++ s!"
// add `k`; false if it was there
fun {P}add(m: &mut Buf<U8>, k: {k}): Bool \{
  val i = {P}find(m, k)
  if (i < m.len / {E} && {key "i"} == k) \{
    false
  } else \{
    {P}open(m, i)
    {store k "m" s!"i * {E}" "k"}
    true
  }
}

// remove `k`; false if it was not there
fun {P}remove(m: &mut Buf<U8>, k: {k}): Bool \{
  val i = {P}find(m, k)
  if (i < m.len / {E} && {key "i"} == k) \{
    {P}close(m, i)
    true
  } else \{
    false
  }
}
"
  | some vt => common ++ s!"
fun {P}value(m: &Bytes, i: U64): {vt} = {load vt "m" s!"i * {E} + {ks}u64"}

fun {P}get(m: &Bytes, k: {k}): {vt}? \{
  val i = {P}find(m, k)
  if (i < m.len / {E} && {key "i"} == k) \{
    Some({load vt "m" s!"i * {E} + {ks}u64"})
  } else \{
    null
  }
}

// insert or replace
fun {P}set(m: &mut Buf<U8>, k: {k}, v: {vt}) \{
  val i = {P}find(m, k)
  if (i < m.len / {E} && {key "i"} == k) \{
    {store vt "m" s!"i * {E} + {ks}u64" "v"}
  } else \{
    {P}open(m, i)
    {store k "m" s!"i * {E}" "k"}
    {store vt "m" s!"i * {E} + {ks}u64" "v"}
  }
}

fun {P}remove(m: &mut Buf<U8>, k: {k}): {vt}? \{
  val i = {P}find(m, k)
  if (i < m.len / {E} && {key "i"} == k) \{
    val v = {load vt "m" s!"i * {E} + {ks}u64"}
    {P}close(m, i)
    Some(v)
  } else \{
    null
  }
}

// SPEC-v3 §2.8: lend the value at `k` to `f` as `&mut`, if present; whether it was
fun {P}update(m: &mut Buf<U8>, k: {k}, f: (&mut {vt}) -> Unit): Bool \{
  val i = {P}find(m, k)
  if (i < m.len / {E} && {key "i"} == k) \{
    var v = {load vt "m" s!"i * {E} + {ks}u64"}
    f(v)
    {store vt "m" s!"i * {E} + {ks}u64" "v"}
    true
  } else \{
    false
  }
}
"

/-- The map and set types a program names, from its tokens: `Map<K, V>` and `Set<K>` with
`K` and `V` simple type names (others are reported by Elab). -/
def instancesOf (toks : Array Syntax.Token) : List (String × Option String) := Id.run do
  let mut out : List (String × Option String) := []
  let t (i : Nat) : Syntax.Tok := (toks[i]?.map (·.tok)).getD .eof
  for i in [0:toks.size] do
    match t i, t (i + 1), t (i + 2), t (i + 3), t (i + 4), t (i + 5) with
    | .ident "Map", .lt, .ident k, .comma, .ident v, .gt =>
      if (sizeOf? k).isSome && (sizeOf? v).isSome && !out.contains (k, some v) then
        out := out ++ [(k, some v)]
    | .ident "Set", .lt, .ident k, .gt, _, _ =>
      if (sizeOf? k).isSome && !out.contains (k, none) then out := out ++ [(k, none)]
    | _, _, _, _, _, _ => pure ()
  out

end Clever.Core.MapGen
