import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Trust.WasmScan — imports and `unreachable` of a wasm binary

`clever gate` reads the module `clever wasm` made, whichever route made it. The reader
covers the WebAssembly 2.0 binary format (MVP, multi-value, sign extension, saturating
conversions, bulk memory, reference types, `simd128`) and tail calls; any other instruction
is an error, never skipped.

**Reachability** is decided from the structure alone, so it errs on the side of reachable:

* a function is reachable from the exports, the start function, the element segments and the
  globals' initializers, through direct calls and `ref.func`;
* in a body, code after `unreachable`, `return`, `br`, `br_table` or a tail call is dead up
  to the matching `else` or `end`; after the `end` it is live again if the body can fall
  through or a live branch targets it. Conditions are never evaluated, and a call is taken
  to return.

An `unreachable` that is live in a reachable function is counted even if its condition
can never hold.

Owner: `gate`.
-/

namespace Clever.Trust.WasmScan

/-- An `unreachable`: the function, the byte offset in the module, and whether it is live
code of a reachable function. -/
structure Unreachable where
  func      : Nat
  offset    : Nat
  reachable : Bool
  deriving Repr, Inhabited

structure Report where
  /-- `module.name` and the kind of each import. -/
  imports     : List (String × String) := []
  unreachable : List Unreachable := []
  /-- The name of a function: its export's, else the name section's, else `func[k]`. -/
  names       : Std.HashMap Nat String := {}
  functions   : Nat := 0
  reachable   : Nat := 0
  deriving Inhabited

def Report.nameOf (r : Report) (k : Nat) : String := (r.names.get? k).getD s!"func[{k}]"

/-- The module's bytes, and the place in them. -/
abbrev R := ReaderT ByteArray (StateT Nat (Except String))

def fail {α} (m : String) : R α := do throw s!"byte {← get}: {m}"

def byte : R Nat := do
  let i ← get
  let b ← read
  if h : i < b.size then
    set (i + 1)
    return (b[i]).toNat
  else fail "unexpected end of the module"

/-- An unsigned LEB128 number of at most `n` bytes. -/
def lebN : Nat → Nat → R Nat
  | 0, _ => fail "a number is too long"
  | n + 1, sh => do
    let x ← byte
    let v := (x % 128) * 2 ^ sh
    if x < 128 then return v
    return v + (← lebN n (sh + 7))

def u32 : R Nat := lebN 5 0
/-- A signed number: only its length matters here. -/
def sleb : R Unit := do discard <| lebN 10 0

def skip (n : Nat) : R Unit := do
  let i ← get
  if i + n > (← read).size then fail "unexpected end of the module"
  set (i + n)

def name : R String := do
  let n ← u32
  let i ← get
  skip n
  match String.fromUTF8? ((← read).extract i (i + n)) with
  | some s => return s
  | none => fail "a name is not UTF-8"

def times {α} (n : Nat) (k : R α) : R (Array α) := do
  -- every element takes a byte at least
  if n > (← read).size then fail "a count is larger than the module"
  let mut out := #[]
  for _ in [0:n] do out := out.push (← k)
  return out

def vec {α} (k : R α) : R (Array α) := do times (← u32) k

def limits : R Unit := do
  let f ← byte
  discard <| lebN 10 0
  if f % 2 == 1 then discard <| lebN 10 0

def tableType : R Unit := do discard <| byte; limits

/-- A constant expression (up to its `end`); the functions it names by `ref.func`. -/
def constExprN : Nat → R (List Nat)
  | 0 => fail "a constant expression is too long"
  | n + 1 => do
    match ← byte with
    | 0x0B => return []
    | 0x41 | 0x42 => sleb
    | 0x43 => skip 4
    | 0x44 => skip 8
    | 0x23 | 0xD0 => discard <| lebN 5 0
    | 0xD2 =>
      let f ← u32
      return f :: (← constExprN n)
    | 0xFD =>
      if (← u32) != 12 then fail "a vector instruction in a constant expression"
      skip 16
    | 0x6A | 0x6B | 0x6C | 0x7C | 0x7D | 0x7E => pure ()
    | op => fail s!"opcode {op} in a constant expression"
    constExprN n

def constExpr : R (List Nat) := constExprN 1000

/-- An open block: is its entry live, did a live branch target its end, and (`if`) whether
the `then` branch falls through and an `else` was seen. -/
structure Frame where
  loop     : Bool := false
  isIf     : Bool := false
  hasElse  : Bool := false
  entry    : Bool
  branched : Bool := false
  thenLive : Bool := false
  deriving Inhabited

/-- What one body does. -/
structure Body where
  calls    : List Nat := []
  /-- Functions named by `ref.func`. -/
  refs     : List Nat := []
  /-- Offsets of `unreachable`, and whether each is live. -/
  traps    : List (Nat × Bool) := []
  deriving Inhabited

def memarg : R Unit := do
  let a ← u32
  if a ≥ 64 then discard <| u32  -- a memory index (multi-memory)
  discard <| lebN 10 0

def blockType : R Unit := sleb

/-- Read the body of a function up to offset `stop`. -/
def body (stop : Nat) : R Body := do
  let mut frames : List Frame := [{ entry := true }]
  let mut live := true
  let mut acc : Body := {}
  -- each instruction takes a byte at least
  for _ in [0:stop + 1] do
    if frames.isEmpty then break
    let off ← get
    if off ≥ stop then fail "a body without its `end`"
    let mark (fs : List Frame) (d : Nat) (on : Bool) : List Frame :=
      if !on then fs else fs.modify d fun f => { f with branched := true }
    let depth (d : Nat) : R Unit := do if d ≥ frames.length then fail "a branch out of the function"
    let op ← byte
    match op with
    | 0x00 =>
      acc := { acc with traps := (off, live) :: acc.traps }
      live := false
    | 0x01 | 0x1A | 0x1B | 0xD1 => pure ()
    | 0x02 => blockType; frames := { entry := live } :: frames
    | 0x03 => blockType; frames := { entry := live, loop := true } :: frames
    | 0x04 => blockType; frames := { entry := live, isIf := true } :: frames
    | 0x05 =>
      match frames with
      | f :: fs =>
        unless f.isIf && !f.hasElse do fail "`else` without `if`"
        frames := { f with hasElse := true, thenLive := live } :: fs
        live := f.entry
      | [] => fail "`else` without `if`"
    | 0x0B =>
      match frames with
      | f :: fs =>
        let skipped := f.isIf && !f.hasElse && f.entry
        live := live || f.thenLive || skipped || (f.branched && !f.loop)
        frames := fs
      | [] => fail "`end` without a block"
    | 0x0C => let d ← u32; depth d; frames := mark frames d live; live := false
    | 0x0D => let d ← u32; depth d; frames := mark frames d live
    | 0x0E =>
      for d in (← vec u32) do depth d; frames := mark frames d live
      let d ← u32
      depth d
      frames := mark frames d live
      live := false
    | 0x0F => live := false
    | 0x10 => let f ← u32; if live then acc := { acc with calls := f :: acc.calls }
    | 0x11 => discard <| u32; discard <| u32
    | 0x12 => let f ← u32; if live then acc := { acc with calls := f :: acc.calls }; live := false
    | 0x13 => discard <| u32; discard <| u32; live := false
    | 0x1C => discard <| vec (lebN 5 0)
    | 0xD0 => discard <| lebN 5 0
    | 0xD2 => let f ← u32; acc := { acc with refs := f :: acc.refs }
    | 0x3F | 0x40 => discard <| u32
    | 0x41 | 0x42 => sleb
    | 0x43 => skip 4
    | 0x44 => skip 8
    | 0xFC =>
      let k ← u32
      if k ≤ 7 then pure ()
      else if k == 8 || k == 10 || k == 12 || k == 14 then discard <| u32; discard <| u32
      else if k == 9 || k == 11 || k == 13 || (15 ≤ k && k ≤ 17) then discard <| u32
      else fail s!"instruction 0xFC {k} is not known"
    | 0xFD =>
      let k ← u32
      if k ≤ 11 || k == 92 || k == 93 then memarg
      else if k == 12 || k == 13 then skip 16
      else if 21 ≤ k && k ≤ 34 then skip 1
      else if 84 ≤ k && k ≤ 91 then memarg; skip 1
      else if k ≤ 275 then pure ()
      else fail s!"instruction 0xFD {k} is not known"
    | _ =>
      if 0x20 ≤ op && op ≤ 0x26 then discard <| u32
      else if 0x28 ≤ op && op ≤ 0x3E then memarg
      else if 0x45 ≤ op && op ≤ 0xC4 then pure ()
      else fail s!"opcode {op} is not known"
  unless frames.isEmpty do fail "a body without its `end`"
  if (← get) != stop then fail "code after the end of a body"
  return acc

/-- The function names of a custom section that is the `name` section. -/
def nameSection (stop : Nat) : R (Array (Nat × String)) := do
  if (← name) != "name" then return #[]
  let mut out := #[]
  for _ in [0:stop] do
    if (← get) ≥ stop then break
    let sub ← byte
    let n ← u32
    let e := (← get) + n
    if sub == 1 then out ← vec do pure (← u32, ← name)
    set e
  return out

/-- Read a module. -/
def readModule : R Report := do
  let size := (← read).size
  for m in [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] do
    if (← byte) != m then fail "not a wasm module of version 1"
  let mut imports : Array (String × String) := #[]
  let mut nImp := 0
  let mut nFun := 0
  let mut exports : Array (String × Nat) := #[]
  let mut start : List Nat := []
  let mut elems : List Nat := []
  let mut bodies : Array Body := #[]
  let mut names : Std.HashMap Nat String := {}
  for _ in [0:size] do
    if (← get) ≥ size then break
    let id ← byte
    let len ← u32
    let stop := (← get) + len
    if stop > size then fail "a section past the end of the module"
    match id with
    | 2 =>
      for (m, n, k) in (← vec do
          let m ← name
          let n ← name
          let k ← byte
          match k with
          | 0 => discard <| u32
          | 1 => tableType
          | 2 => limits
          | 3 => skip 2
          | 4 => skip 1; discard <| u32
          | _ => fail s!"import kind {k} is not known"
          pure (m, n, k)) do
        imports := imports.push (s!"{m}.{n}", (["function", "table", "memory", "global", "tag"][k]?).getD "?")
        if k == 0 then nImp := nImp + 1
    | 3 => nFun := (← vec u32).size
    | 7 =>
      for (n, k, i) in (← vec do pure (← name, ← byte, ← u32)) do
        if k == 0 then exports := exports.push (n, i)
    | 8 => start := [← u32]
    | 6 =>
      let inits ← vec do
        skip 2
        constExpr
      elems := inits.toList.flatten ++ elems
    | 9 =>
      let segs ← vec do
        let f ← u32
        if f > 7 then fail "an element segment of an unknown form"
        if f % 2 == 0 then
          if f / 2 % 2 == 1 then discard <| u32
          discard <| constExpr
        -- the element kind or type, except in the forms 0 and 4
        if f % 4 != 0 then discard <| byte
        if f < 4 then pure (← vec u32).toList
        else pure ((← vec constExpr).toList.flatten)
      elems := segs.toList.flatten ++ elems
    | 10 =>
      bodies ← vec do
        let n ← u32
        let e := (← get) + n
        if e > stop then fail "a body past the end of the code section"
        discard <| vec do
          discard <| u32
          lebN 5 0
        body e
    | 0 =>
      -- the function names of the `name` section; anything odd in it is ignored
      let here ← get
      let got ← tryCatch (nameSection stop) fun _ => pure #[]
      for (i, n) in got do names := names.insert i n
      set here
    | _ => pure ()
    set stop
  -- functions no body was given
  if bodies.size != nFun then fail "the function and code sections differ in length"
  let mut reach : Std.HashSet Nat := {}
  let mut todo := start ++ (exports.map (·.2)).toList ++ elems
  while !todo.isEmpty do
    let f := todo.head!
    todo := todo.tail
    if reach.contains f then continue
    reach := reach.insert f
    if f < nImp then continue
    let some b := bodies[f - nImp]? | fail "a call of a function that does not exist"
    todo := b.calls ++ b.refs ++ todo
  let mut un : Array Unreachable := #[]
  for (b, k) in bodies.zipIdx do
    let f := nImp + k
    for (off, l) in b.traps.reverse do
      un := un.push { func := f, offset := off, reachable := l && reach.contains f }
  for (n, i) in exports do names := names.insert i n
  return { imports := imports.toList, unreachable := un.toList, names, functions := nFun
           reachable := ((List.range nFun).filter fun k => reach.contains (nImp + k)).length }

def scan (b : ByteArray) : Except String Report := (·.1) <$> (readModule.run b |>.run 0)

end Clever.Trust.WasmScan
