import Clever.Flow.IR

/-!
# Clever.Flow.Heap — the heap helpers of SPEC-v3 §2.4 (owner `bytes`)

Reference counting, copy-on-write and growth of `Buf<T>` are ordinary Flow code: the
functions below, which Lower adds to every module that uses heap values. Backends only
need `Inst.halloc` / `Inst.hfree` and pointer slots in memory.

## Heap blocks
Every block starts with the 32-byte header `{rc, len, cap, flags : U64}` (offsets 0, 8,
16, 24); the elements follow at offset 32, `esz` bytes each (the element type's
`Ty.sizeOf`). A block whose `rc ≥ 2^62` is *immortal* (a data segment): sharing and
dropping it do nothing, and writing through it always copies first. The empty buffer of
every element type is the immortal block `clv$empty` (`len = cap = 0`); a moved-out
variable holds it too, so its drop at the end of its scope is a no-op.

## The rules (normative; `tests/models/expects/bytes.py` reimplements them)
* `alloc(cap, len)`: `cap = 0` gives `clv$empty`; `cap ≥ 2^40` traps `out of memory`
  (no heap limit is that large, so `halloc` would trap too, and `cap · esz` cannot
  overflow); otherwise one block of `32 + cap · esz` bytes with `rc = 1`: zero-filled
  (`halloc`) when `len > 0`, its contents unspecified (`hrealloc` of nothing) when `len = 0`.
  `allocu(cap, len)` is the same with unspecified contents whatever `len`; its caller
  writes the `len` elements.
* `reserve(h, need)` returns a unique block with room for `need` elements and the same
  contents: `h` itself if `rc = 1` and `need ≤ cap`, or if `len = 0` and `need = 0`;
  otherwise, with `newCap = cap` if `need ≤ cap` (a copy for uniqueness keeps the
  capacity) and `max(need, 2 · cap, ⌈32 / esz⌉)` otherwise (growth): when `rc = 1`,
  `hrealloc(h, 32 + newCap · esz)` and `cap := newCap` (the block resized, in place when the
  allocator can; counted and trapping exactly as the copy below); else `allocu(newCap, len)`,
  a copy of the `len` elements, then `drop(h)`.
* `drop(h)`: nothing if `rc ≥ 2^62`; `hfree` if `rc = 1`; else `rc - 1`.
* `share(h)`: `rc + 1` unless `rc ≥ 2^62`.
-/

namespace Clever.Flow.Heap

/-- `rc` at and above this value marks an immortal block. -/
def immortal : Nat := 2 ^ 62

/-- Header offsets and the element offset. -/
def offRc : Nat := 0
def offLen : Nat := 8
def offCap : Nat := 16
def offData : Nat := 32

/-- The largest capacity `alloc` accepts (exclusive). -/
def maxCap : Nat := 2 ^ 40

/-- Names of the helper functions and of the shared empty block. -/
def emptySeg : String := "clv$empty"
def allocFn : String := "clv$buf$alloc"
def allocUFn : String := "clv$buf$allocu"
def reserveFn : String := "clv$buf$reserve"
def dropFn : String := "clv$buf$drop"
def shareFn : String := "clv$buf$share"

/-- `⌈32 / esz⌉`: the smallest capacity growth gives (SPEC-v3 §2.4). -/
def minCap (esz : Nat) : Nat := (32 + esz - 1) / max esz 1

/-- The 32-byte header of an immortal block of `len` elements. -/
def immortalHeader (len : Nat) : Array UInt8 :=
  let le (n : Nat) : List UInt8 := (List.range 8).map fun k => UInt8.ofNat ((n >>> (8 * k)) % 256)
  (le immortal ++ le len ++ le len ++ le 0).toArray

/-- The shared empty block. -/
def emptyData : DataSeg := { name := emptySeg, bytes := immortalHeader 0, align := 16 }

/-- A static `Bytes` literal (`b"…"`, `x"…"`): an immortal block holding `bytes`. -/
def litData (name : String) (bytes : List Nat) : DataSeg :=
  { name, bytes := immortalHeader bytes.length ++ (bytes.map UInt8.ofNat).toArray, align := 16 }

/-! ## A small builder for the helpers -/

structure B where
  locals : Array Local := #[]
  code   : Array Inst := #[]
  labels : Nat := 0

abbrev BM := StateM B

def fresh (ty : VTy) (name : String := "t") (mutable : Bool := false) : BM LocalId := do
  let s ← get
  let id := s.locals.size
  set { s with locals := s.locals.push { id, name, ty, mutable } }
  pure id

def emit (i : Inst) : BM Unit := modify fun s => { s with code := s.code.push i }

def collect (k : BM Unit) : BM (List Inst) := do
  let saved := (← get).code
  modify fun s => { s with code := #[] }
  k
  let body := (← get).code
  modify fun s => { s with code := saved }
  pure body.toList

def bin (op : BinOp) (w : W) (a b : Operand) : BM Operand := do
  let d ← fresh (if op.isComparison then .bv .w1 else .bv w)
  emit (.bin d op w a b)
  pure (.local d)

def ld (p : Operand) (off : Nat) (name : String := "h") : BM Operand := do
  let d ← fresh (.bv .w64) name
  emit (.load d .w64 { base := p, offset := off })
  pure (.local d)

def st (p : Operand) (off : Nat) (v : Operand) : BM Unit :=
  emit (.store .w64 { base := p, offset := off } v)

def i64 (n : Nat) : Operand := .imm .w64 n

/-- A function from its parameters' types and a body builder. -/
def mkFunc (name : String) (params : List (String × VTy)) (results : List VTy)
    (body : List Operand → BM Unit) (export_ : Option String := none) : Func :=
  let act : BM (List LocalId) := do
    let ps ← params.mapM fun (n, t) => fresh t n
    body (ps.map Operand.local)
    pure ps
  let (ps, s) := act.run {}
  { name, params := ps, results, locals := s.locals.toList, body := s.code.toList, export_,
    aliased := ps }

/-! ## The helpers -/

/-- `drop(h)`. -/
def dropFunc : Func := mkFunc dropFn [("h", .ptr)] [] fun
  | [h] => do
    let rc ← ld h offRc "rc"
    let imm ← bin .uge .w64 rc (i64 immortal)
    let one ← bin .eq .w64 rc (i64 1)
    let dec ← collect do
      let r1 ← bin .sub .w64 rc (i64 1)
      st h offRc r1
    emit (.ite imm [] [.ite one [.hfree h] dec])
  | _ => pure ()

/-- `share(h)`. -/
def shareFunc : Func := mkFunc shareFn [("h", .ptr)] [] fun
  | [h] => do
    let rc ← ld h offRc "rc"
    let imm ← bin .uge .w64 rc (i64 immortal)
    let inc ← collect do
      let r1 ← bin .add .w64 rc (i64 1)
      st h offRc r1
    emit (.ite imm [] inc)
  | _ => pure ()

/-- `alloc(cap, len, esz) -> ptr` (`zero = true`) and `allocu(cap, len, esz) -> ptr`
(`zero = false`). `site` is the trap site of `cap ≥ 2^40`.

**Zero-filling** (SPEC-v3 §2.4, "Uninitialized capacity"). Only the elements `0 .. len` of
a `Buf` block are ever read: every reader (an index, a view, `==`/`compareTo`, hashing,
`toBuf`, the drop and share of heap elements, a host's `clv_bytes_data`) is bounded by
`len`, and every operation that raises `len` (`push`, `pushLe*`, `append`, `resize`,
`reserve`'s copy) writes the new elements first. So `alloc` zero-fills a block only when
`len > 0` (`zeros(n)`, `toBuf()`, `clv_bytes_new`: `halloc`, which is `calloc`), and a block
whose elements are all spare capacity (`withCapacity(n)`, `allocu`, whose caller copies the
`len` elements in, and growth) comes from `hrealloc` (`malloc`/`realloc`, never cleared).
A `CLEVER_HEAP_POISON` build fills such bytes with `0xA5`; the differential tests run
under it, so a reader of unwritten memory shows up as a difference. -/
def allocFunc (site : Nat) (zero : Bool := true) : Func :=
  mkFunc (if zero then allocFn else allocUFn)
    [("cap", .bv .w64), ("len", .bv .w64), ("esz", .bv .w64)] [.ptr] fun
  | [cap, len, esz] => do
    let isZero ← bin .eq .w64 cap (i64 0)
    let e ← fresh .ptr "empty"
    emit (.ite isZero [.dataAddr e emptySeg, .ret [.local e]] [])
    let big ← bin .uge .w64 cap (i64 maxCap)
    emit (.ite big [.trap .outOfMemory site] [])
    let bytes ← bin .mul .w64 cap esz
    let size ← bin .add .w64 bytes (i64 offData)
    let p ← fresh .ptr "blk" (mutable := true)
    if zero then
      let none_ ← bin .eq .w64 len (i64 0)
      emit (.ite none_ [.hrealloc p none size] [.halloc p size 16])
    else emit (.hrealloc p none size)
    st (.local p) offRc (i64 1)
    st (.local p) offLen len
    st (.local p) offCap cap
    st (.local p) 24 (i64 0)
    emit (.ret [.local p])
  | _ => pure ()

/-- `reserve(h, need, esz, minCap) -> ptr`. Growth of a unique block (`rc = 1`, so not
immortal) resizes it in place with `hrealloc`, which counts and traps exactly as the
`alloc`, copy and `drop` it replaces (the new size is counted while the old block still
is); a shared block is copied. `site` is `alloc`'s trap site. -/
def reserveFunc (site : Nat) : Func := mkFunc reserveFn
    [("h", .ptr), ("need", .bv .w64), ("esz", .bv .w64), ("mincap", .bv .w64)] [.ptr] fun
  | [h, need, esz, mc] => do
    let rc ← ld h offRc "rc"
    let len ← ld h offLen "len"
    let cap ← ld h offCap "cap"
    -- unique and big enough: in place
    let uniq ← bin .eq .w64 rc (i64 1)
    let fits ← bin .ule .w64 need cap
    let ok ← bin .and .w1 uniq fits
    emit (.ite ok [.ret [h]] [])
    -- nothing to copy and nothing to make room for
    let e0 ← bin .eq .w64 len (i64 0)
    let n0 ← bin .eq .w64 need (i64 0)
    let both ← bin .and .w1 e0 n0
    emit (.ite both [.ret [h]] [])
    let nc ← fresh (.bv .w64) "newcap" (mutable := true)
    emit (.mov nc cap)
    let grow ← collect do
      let twice ← bin .shl .w64 cap (i64 1)
      let gt ← bin .ugt .w64 need twice
      let a ← fresh (.bv .w64) "a"
      emit (.select a (.bv .w64) gt need twice)
      let gt2 ← bin .ugt .w64 mc (.local a)
      emit (.select nc (.bv .w64) gt2 mc (.local a))
    let growing ← bin .ugt .w64 need cap
    emit (.ite growing grow [])
    -- unique, so growing (`need > cap`): resize in place
    let inplace ← collect do
      let big ← bin .uge .w64 (.local nc) (i64 maxCap)
      emit (.ite big [.trap .outOfMemory site] [])
      let bytes ← bin .mul .w64 (.local nc) esz
      let size ← bin .add .w64 bytes (i64 offData)
      let r ← fresh .ptr "rb"
      emit (.hrealloc r (some h) size)
      st (.local r) offCap (.local nc)
      emit (.ret [.local r])
    emit (.ite uniq inplace [])
    let n ← fresh .ptr "nb"
    emit (.call .direct [n] allocUFn [.local nc, len, esz])
    let nbytes ← bin .mul .w64 len esz
    emit (.copyBytes { base := .local n, offset := offData } { base := h, offset := offData } nbytes)
    emit (.call .direct [] dropFn [h])
    emit (.ret [.local n])
  | _ => pure ()

/-! ## Host ABI (SPEC-v3 §2.4): exported when an export passes or returns heap values -/

def abiFuncs : List Func :=
  [ mkFunc "clv$abi$bytes_new" [("len", .bv .w64)] [.ptr] (export_ := some "clv_bytes_new") fun
      | [len] => do
        let p ← fresh .ptr "p"
        emit (.call .direct [p] allocFn [len, len, i64 1])
        emit (.ret [.local p])
      | _ => pure (),
    mkFunc "clv$abi$bytes_data" [("p", .ptr)] [.ptr] (export_ := some "clv_bytes_data") fun
      | [p] => do
        let d ← fresh .ptr "d"
        emit (.addr d { base := p, offset := offData })
        emit (.ret [.local d])
      | _ => pure (),
    mkFunc "clv$abi$bytes_len" [("p", .ptr)] [.bv .w64] (export_ := some "clv_bytes_len") fun
      | [p] => do
        let n ← ld p offLen "len"
        emit (.ret [n])
      | _ => pure (),
    mkFunc "clv$abi$drop" [("p", .ptr)] [] (export_ := some "clv_drop") fun
      | [p] => emit (.call .direct [] dropFn [p])
      | _ => pure () ]

def cloneFn : String := "clv$buf$clone"
def uniqueFn : String := "clv$buf$unique"

/-- `clone(h, esz) -> ptr`: a new block with `h`'s elements (`cap = len`), or `h` itself if
it is immortal; `h`'s count is not touched, so tasks may clone one block at once (SPEC-v3
§10.11: the result of a task, cloned by each `await`). -/
def cloneFunc : Func := mkFunc cloneFn [("h", .ptr), ("esz", .bv .w64)] [.ptr] fun
  | [h, esz] => do
    let rc ← ld h offRc "rc"
    let imm ← bin .uge .w64 rc (i64 immortal)
    emit (.ite imm [.ret [h]] [])
    let len ← ld h offLen "len"
    let n ← fresh .ptr "nb"
    emit (.call .direct [n] allocUFn [len, len, esz])
    let nbytes ← bin .mul .w64 len esz
    emit (.copyBytes { base := .local n, offset := offData } { base := h, offset := offData } nbytes)
    emit (.ret [.local n])
  | _ => pure ()

/-- `unique(h, esz) -> ptr`: `h` if its count is 1 or it is immortal, else `clone(h, esz)`
and `drop(h)`. A value sent to another task goes through it (SPEC-v3 §10.11), so no block
is referenced from two tasks. -/
def uniqueFunc : Func := mkFunc uniqueFn [("h", .ptr), ("esz", .bv .w64)] [.ptr] fun
  | [h, esz] => do
    let rc ← ld h offRc "rc"
    let one ← bin .eq .w64 rc (i64 1)
    let imm ← bin .uge .w64 rc (i64 immortal)
    let keep ← bin .or .w1 one imm
    emit (.ite keep [.ret [h]] [])
    let n ← fresh .ptr "nb"
    emit (.call .direct [n] cloneFn [h, esz])
    emit (.call .direct [] dropFn [h])
    emit (.ret [.local n])
  | _ => pure ()

/-- The helpers, given the trap site for `alloc`'s capacity check. -/
def helpers (site : Nat) : List Func :=
  [allocFunc site, allocFunc site (zero := false), reserveFunc site, dropFunc, shareFunc]

/-- The helpers that move heap values between tasks (SPEC-v3 §10.11). -/
def taskHelpers : List Func := [cloneFunc, uniqueFunc]

end Clever.Flow.Heap
