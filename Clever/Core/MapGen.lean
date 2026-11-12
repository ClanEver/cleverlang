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

/-- Is `k` a byte-string key type (`Bytes`, `String`)? -/
def byteKey (k : String) : Bool := k == "Bytes" || k == "String"

/-- The Clever source of the helpers of `Map<K, v>` / `Set<K>` with byte-string keys
(`K` = `Bytes` or `String`, whose bytes are the key; SPEC-v3 §2.2). One byte buffer:
`[count: U64][count slots][key bytes]`; slot `i` is `[key offset: U32][key length: U32]`
followed by the value (`VS` bytes), in ascending key order (bytewise, a shorter prefix
first); a key offset is relative to the start of the key bytes, which follow the slots in
insertion order. Lookups are a binary search over the slots; insertion and removal move the
bytes after the slot, O(size). An empty map is the empty buffer. -/
def sourceBytes (k : String) (v : Option String) : String :=
  let vs := (v.bind sizeOf?).getD 0
  let ss := 8 + vs
  let P := prefixOf k v
  let S := s!"{ss}u64"
  -- a `String` key's bytes are valid UTF-8 (they came from a `String`)
  let wrap (e : String) : String := if k == "String" then s!"String({e})" else e
  let common := s!"
fun {P}count(m: &Bytes): U64 = if (m.len == 0u64) \{ 0u64 } else \{ m.loadLe64(0u64) }

fun {P}len(m: &Bytes): U64 = {P}count(m)

// the absolute offset and the length of key `i`
fun {P}koff(m: &Bytes, i: U64): U64 =
  8u64 + {P}count(m) * {S} + m.loadLe32(8u64 + i * {S}).toU64()

fun {P}klen(m: &Bytes, i: U64): U64 = m.loadLe32(8u64 + i * {S} + 4u64).toU64()

// key `i` against `k`, bytewise: -1, 0 or 1
fun {P}cmp(m: &Bytes, i: U64, k: &Bytes): I32 \{
  val o = {P}koff(m, i)
  val n = {P}klen(m, i)
  val l = if (n < k.len) \{ n } else \{ k.len }
  var r = 0i32
  var j = 0u64
  while (j < l) decreases (l - j) \{
    if (m[o + j] != k[j]) \{
      r = if (m[o + j] < k[j]) \{ -1i32 } else \{ 1i32 }
      j = l
    } else \{
      j = j + 1u64
    }
  }
  if (r == 0i32) \{
    r = if (n < k.len) \{ -1i32 } else \{ if (n > k.len) \{ 1i32 } else \{ 0i32 } }
  }
  r
}

// the first slot whose key is not below `k` (binary search)
fun {P}find(m: &Bytes, k: &Bytes): U64 \{
  var lo = 0u64
  var hi = {P}count(m)
  while (lo < hi) decreases (hi - lo) \{
    val mid = lo + (hi - lo) / 2u64
    if ({P}cmp(m, mid, k) < 0i32) \{ lo = mid + 1u64 } else \{ hi = mid }
  }
  lo
}

fun {P}has(m: &Bytes, k: &Bytes): Bool \{
  val i = {P}find(m, k)
  i < {P}count(m) && {P}cmp(m, i, k) == 0i32
}

// a copy of key `i`
fun {P}key(m: &Bytes, i: U64): Bytes \{
  val o = {P}koff(m, i)
  val n = {P}klen(m, i)
  var b = Bytes.withCapacity(n)
  for (j in 0u64 until n) \{ b.push(m[o + j]) }
  b
}

// the least and the greatest key (SPEC-v3 §2.12: an optional heap value), a copy
fun {P}first(m: &Bytes): {k}? = if ({P}count(m) == 0u64) \{ null } else \{ Some({wrap s!"{P}key(m, 0u64)"}) }

fun {P}last(m: &Bytes): {k}? =
  if ({P}count(m) == 0u64) \{ null } else \{ Some({wrap s!"{P}key(m, {P}count(m) - 1u64)"}) }

// move the bytes `[from, n)` of `s` up by `d` (backwards)
fun {P}up(s: &mut Bytes, from: U64, n: U64, d: U64) \{
  var j = n
  while (j > from) decreases (j) \{
    j = j - 1u64
    s[j + d] = s[j]
  }
}

// move the bytes `[to + d, n)` of `s` down to `to` (forwards)
fun {P}down(s: &mut Bytes, to: U64, n: U64, d: U64) \{
  var j = to
  while (j + d < n) decreases (n - j) \{
    s[j] = s[j + d]
    j = j + 1u64
  }
}

// a new slot `i` for the key `k` (its value bytes zero)
fun {P}insert(m: &mut Buf<U8>, i: U64, k: &Bytes) \{
  if (m.len == 0u64) \{ m.resize(8u64, 0u8) }
  val c = m.loadLe64(0u64)
  val n = m.len
  val kl = k.len
  m.resize(n + {S} + kl, 0u8)
  {P}up(m, 8u64 + i * {S}, n, {S})
  for (j in 0u64 until {S}) \{ m[8u64 + i * {S} + j] = 0u8 }
  m.storeLe32(8u64 + i * {S}, (n - 8u64 - c * {S}).truncU32())
  m.storeLe32(8u64 + i * {S} + 4u64, kl.truncU32())
  for (j in 0u64 until kl) \{ m[n + {S} + j] = k[j] }
  m.storeLe64(0u64, c + 1u64)
}

// remove slot `i` and its key bytes
fun {P}erase(m: &mut Buf<U8>, i: U64) \{
  val c = m.loadLe64(0u64)
  if (c == 1u64) \{
    m.truncate(0u64)
  } else \{
    val n = m.len
    val rel = m.loadLe32(8u64 + i * {S})
    val kl = {P}klen(m, i)
    val ko = {P}koff(m, i)
    for (j in 0u64 until c) \{
      val r = m.loadLe32(8u64 + j * {S})
      if (r > rel) \{ m.storeLe32(8u64 + j * {S}, r - kl.truncU32()) }
    }
    {P}down(m, ko, n, kl)
    {P}down(m, 8u64 + i * {S}, n - kl, {S})
    m.truncate(n - kl - {S})
    m.storeLe64(0u64, c - 1u64)
  }
}
"
  match v with
  | none => common ++ s!"
// add `k`; false if it was there
fun {P}add(m: &mut Buf<U8>, k: &Bytes): Bool \{
  val i = {P}find(m, k)
  if (i < {P}count(m) && {P}cmp(m, i, k) == 0i32) \{
    false
  } else \{
    {P}insert(m, i, k)
    true
  }
}

// remove `k`; false if it was not there
fun {P}remove(m: &mut Buf<U8>, k: &Bytes): Bool \{
  val i = {P}find(m, k)
  if (i < {P}count(m) && {P}cmp(m, i, k) == 0i32) \{
    {P}erase(m, i)
    true
  } else \{
    false
  }
}
"
  | some vt =>
    let at_ (i : String) : String := s!"8u64 + {i} * {S} + 8u64"
    common ++ s!"
fun {P}value(m: &Bytes, i: U64): {vt} = {load vt "m" (at_ "i")}

fun {P}get(m: &Bytes, k: &Bytes): {vt}? \{
  val i = {P}find(m, k)
  if (i < {P}count(m) && {P}cmp(m, i, k) == 0i32) \{
    Some({load vt "m" (at_ "i")})
  } else \{
    null
  }
}

// insert or replace
fun {P}set(m: &mut Buf<U8>, k: &Bytes, v: {vt}) \{
  val i = {P}find(m, k)
  if (!(i < {P}count(m) && {P}cmp(m, i, k) == 0i32)) \{
    {P}insert(m, i, k)
  }
  {store vt "m" (at_ "i") "v"}
}

fun {P}remove(m: &mut Buf<U8>, k: &Bytes): {vt}? \{
  val i = {P}find(m, k)
  if (i < {P}count(m) && {P}cmp(m, i, k) == 0i32) \{
    val v = {load vt "m" (at_ "i")}
    {P}erase(m, i)
    Some(v)
  } else \{
    null
  }
}

// SPEC-v3 §2.8: lend the value at `k` to `f` as `&mut`, if present; whether it was
// (`k` is a `&Buf<U8>`: a template's arguments are matched without the view conversion)
fun {P}update(m: &mut Buf<U8>, k: &Buf<U8>, f: (&mut {vt}) -> Unit): Bool \{
  val i = {P}find(m, k)
  if (i < {P}count(m) && {P}cmp(m, i, k) == 0i32) \{
    var v = {load vt "m" (at_ "i")}
    f(v)
    {store vt "m" (at_ "i") "v"}
    true
  } else \{
    false
  }
}
"

/-- The Clever source of the helpers of `Map<k, v>` (`v = none`: `Set<k>`). -/
def source (k : String) (v : Option String) : String :=
  if byteKey k then sourceBytes k v else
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
      if ((sizeOf? k).isSome || byteKey k) && (sizeOf? v).isSome && !out.contains (k, some v) then
        out := out ++ [(k, some v)]
    | .ident "Set", .lt, .ident k, .gt, _, _ =>
      if ((sizeOf? k).isSome || byteKey k) && !out.contains (k, none) then out := out ++ [(k, none)]
    | _, _, _, _, _, _ => pure ()
  out

end Clever.Core.MapGen
