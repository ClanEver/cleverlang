import Clever.Flow.Heap

/-!
# Clever.Flow.Executor — the seeded task scheduler (SPEC-v3 §10.3, owner `concurrency`)

The scheduler is ordinary Flow code that `Flow.Coro` adds to every module with a `suspend`
function, so the interpreter, C and wasm run the same schedule for the same seed: the
interpreter *is* the reference scheduler of §10.3, and wasm and `-DCLEVER_SIM` C builds
are deterministic simulations of it. A native C build otherwise replaces `runFn` by the
multi-core executor of `runtime/clever_rt.c` (§10.11): the helpers stay, every access to
shared state is between `lockFn` and `unlockFn`, and `waitIdFn` / `sigIdFn` name what a
blocked task waits on and what changed (no-ops here).

## State (`s`, one heap block of 40 bytes)
`{rng, n, cap : U64, tbl : ptr, scopes : U64}` at offsets 0, 8, 16, 24, 32. `tbl` holds `cap`
task entries of 32 bytes, `n` of them used: `{frame : ptr, fn : U64, scope : U64,
status : U64}`. A task's id is its index; entries are never reused within a run. Status:
0 runnable, 1 blocked (polled without progress since the last progress of any task),
2 done, 3 done and its frame freed (at the end of its scope).

## The run loop (`clv$sched$run`)
While task 0 (the entry) is not done: count the runnable tasks (none: trap `deadlock`),
take `splitmix64(rng) mod count` among them in id order, and poll it (`clv$dispatch`, a
chain over the module's task functions). The poll returns 0 (done), 1 (it made progress and
is pending) or 2 (pending without progress). After 0 or 1 every blocked task becomes
runnable again (something it waits for may have changed); after 2 the task is blocked.

`splitmix64`: `rng += 0x9e3779b97f4a7c15; z = rng; z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
z = (z ^ (z >> 27)) * 0x94d049bb133111eb; z ^ (z >> 31)` (all modulo 2^64).
-/

namespace Clever.Flow.Executor

open Clever.Flow.Heap (B BM fresh emit collect bin ld st i64 mkFunc)

def newFn : String := "clv$sched$new"
def freeFn : String := "clv$sched$free"
def addFn : String := "clv$sched$add"
def randFn : String := "clv$sched$rand"
def runFn : String := "clv$sched$run"
def dispatchFn : String := "clv$dispatch"
def scopeBeginFn : String := "clv$scope$begin"
def scopeDoneFn : String := "clv$scope$done"
def scopeEndFn : String := "clv$scope$end"
def taskDoneFn : String := "clv$task$done"
def taskFrameFn : String := "clv$task$frame"
def postFn : String := "clv$actor$post"
def chanNewFn : String := "clv$chan$new"
def lockFn : String := "clv$sched$lock"
def unlockFn : String := "clv$sched$unlock"
def waitIdFn : String := "clv$sched$waitid"
def waitPtrFn : String := "clv$sched$waitptr"
def sigIdFn : String := "clv$sched$sigid"
def sigPtrFn : String := "clv$sched$sigptr"

/-- Wait keys (`waitIdFn`, `sigIdFn`): a task's id, a scope's id and a channel's id, tagged. -/
def keyTask : Nat := 1 <<< 60
def keyScope : Nat := 2 <<< 60
def keyChan : Nat := 3 <<< 60

def offRng : Nat := 0
def offN : Nat := 8
def offCap : Nat := 16
def offTbl : Nat := 24
def offScopes : Nat := 32
def stateSize : Nat := 40
def entrySize : Nat := 32
def initCap : Nat := 8

/-- Frame header: the resume state at 0, 1 at 8 when the result is a heap value (§10.11),
the result at 16 (16 bytes); saves from 32. -/
def frState : Nat := 0
def frHeapResult : Nat := 8
def frResult : Nat := 16
def frHeader : Nat := 32

/-- Address of field `off` of entry `i` of the table at `tbl`. -/
def ent (tbl i : Operand) (off : Nat) : Addr := { base := tbl, index := some i, scale := entrySize, offset := off }

def ldp (p : Operand) (off : Nat) (name : String) : BM Operand := do
  let d ← fresh .ptr name
  emit (.load d .w64 { base := p, offset := off })
  pure (.local d)

def ldA (a : Addr) (name : String) (ty : VTy := .bv .w64) : BM Operand := do
  let d ← fresh ty name
  emit (.load d .w64 a)
  pure (.local d)

/-- `for (i in 0 until n) body i`, `i` a mutable local. -/
def forN (n : Operand) (lab : String) (body : Operand → BM Unit) : BM Unit := do
  let i ← fresh (.bv .w64) "i" true
  emit (.mov i (i64 0))
  let b ← collect do
    let done ← bin .uge .w64 (.local i) n
    emit (.brIf done (lab ++ "_end"))
    body (.local i)
    emit (.bin i .add .w64 (.local i) (i64 1))
    emit (.br lab)
  emit (.block (lab ++ "_end") [.loop lab b])

/-- `new(seed) -> s`. -/
def newFunc : Func := mkFunc newFn [("seed", .bv .w64)] [.ptr] fun
  | [seed] => do
    let s ← fresh .ptr "s"
    emit (.halloc s (i64 stateSize) 16)
    let t ← fresh .ptr "tbl"
    emit (.halloc t (i64 (initCap * entrySize)) 16)
    st (.local s) offRng seed
    st (.local s) offCap (i64 initCap)
    emit (.store .w64 { base := .local s, offset := offTbl } (.local t))
    emit (.ret [.local s])
  | _ => pure ()

/-- `free(s)`: the blocks of the actors (status 0 or 1 once the entry is done) and of the
channels (status 4), the table and the state; task frames are freed by their scopes. -/
def freeFunc (heap : Bool) : Func := mkFunc freeFn [("s", .ptr)] [] fun
  | [s] => do
    let t ← ldp s offTbl "tbl"
    let n ← ld s offN "n"
    forN n "objs" fun i => do
      let stt ← ldA (ent t i 24) "st"
      let live ← bin .ult .w64 stt (i64 2)
      let obj ← bin .eq .w64 stt (i64 4)
      let both ← bin .or .w1 live obj
      let fr ← fresh .ptr "fr"
      -- a channel of heap values drops the elements nobody received (SPEC-v3 §10.11)
      let leftovers ← if heap then collect do
          let hv ← ldA { base := .local fr, offset := 24 } "heapch"
          let isCh ← bin .eq .w64 stt (i64 4)
          let isH ← bin .eq .w64 hv (i64 1)
          let both2 ← bin .and .w1 isCh isH
          let body ← collect do
            let cap ← ldA { base := .local fr, offset := 0 } "cap"
            let len ← ldA { base := .local fr, offset := 8 } "len"
            let hd ← ldA { base := .local fr, offset := 16 } "head"
            forN len "left" fun j => do
              let sum ← bin .add .w64 hd j
              let pos ← bin .urem .w64 sum cap
              let e ← fresh .ptr "elem"
              emit (.load e .w64 { base := .local fr, index := some pos, scale := 16, offset := 32 })
              emit (.call .direct [] Heap.dropFn [.local e])
          emit (.ite both2 body [])
        else pure []
      emit (.ite both ([.load fr .w64 (ent t i 0)] ++ leftovers ++ [.hfree (.local fr)]) [])
    emit (.hfree t)
    emit (.hfree s)
  | _ => pure ()

/-- `add(s, frame, fn, scope) -> id`: a new runnable task. -/
def addFunc : Func := mkFunc addFn
    [("s", .ptr), ("fr", .ptr), ("fn", .bv .w64), ("scope", .bv .w64)] [.bv .w64] fun
  | [s, fr, fnid, scope] => do
    let n ← ld s offN "n"
    let cap ← ld s offCap "cap"
    let full ← bin .eq .w64 n cap
    let grow ← collect do
      let old ← ldp s offTbl "old"
      let nc ← bin .shl .w64 cap (i64 1)
      let bytes ← bin .mul .w64 nc (i64 entrySize)
      let t ← fresh .ptr "nt"
      emit (.halloc t bytes 16)
      forN n "copy" fun i => do
        let f ← ldA (ent old i 0) "f" .ptr
        emit (.store .w64 (ent (.local t) i 0) f)
        for off in [8, 16, 24] do
          let v ← ldA (ent old i off) "v"
          emit (.store .w64 (ent (.local t) i off) v)
      emit (.hfree old)
      emit (.store .w64 { base := s, offset := offTbl } (.local t))
      st s offCap nc
    emit (.ite full grow [])
    let t ← ldp s offTbl "tbl"
    emit (.store .w64 (ent t n 0) fr)
    emit (.store .w64 (ent t n 8) fnid)
    emit (.store .w64 (ent t n 16) scope)
    emit (.store .w64 (ent t n 24) (i64 0))
    let n1 ← bin .add .w64 n (i64 1)
    st s offN n1
    emit (.ret [n])
  | _ => pure ()

/-- `rand(s) -> U64`: splitmix64. -/
def randFunc : Func := mkFunc randFn [("s", .ptr)] [.bv .w64] fun
  | [s] => do
    let r ← ld s offRng "rng"
    let r1 ← bin .add .w64 r (i64 0x9e3779b97f4a7c15)
    st s offRng r1
    let a ← bin .lshr .w64 r1 (i64 30)
    let b ← bin .xor .w64 r1 a
    let c ← bin .mul .w64 b (i64 0xbf58476d1ce4e5b9)
    let d ← bin .lshr .w64 c (i64 27)
    let e ← bin .xor .w64 c d
    let f ← bin .mul .w64 e (i64 0x94d049bb133111eb)
    let g ← bin .lshr .w64 f (i64 31)
    let h ← bin .xor .w64 f g
    emit (.ret [h])
  | _ => pure ()

/-- `scopeBegin(s) -> id` (ids from 1; the entry task is in scope 0). -/
def scopeBeginFunc : Func := mkFunc scopeBeginFn [("s", .ptr)] [.bv .w64] fun
  | [s] => do
    let k ← ld s offScopes "k"
    let k1 ← bin .add .w64 k (i64 1)
    st s offScopes k1
    emit (.ret [k1])
  | _ => pure ()

/-- `scopeDone(s, k) -> Bool`: every task of scope `k` is done. -/
def scopeDoneFunc : Func := mkFunc scopeDoneFn [("s", .ptr), ("k", .bv .w64)] [.bv .w1] fun
  | [s, k] => do
    let n ← ld s offN "n"
    let t ← ldp s offTbl "tbl"
    forN n "scan" fun i => do
      let sc ← ldA (ent t i 16) "sc"
      let mine ← bin .eq .w64 sc k
      let stt ← ldA (ent t i 24) "st"
      let live ← bin .ult .w64 stt (i64 2)
      let both ← bin .and .w1 mine live
      emit (.ite both [.ret [.imm .w1 0]] [])
    emit (.ret [.imm .w1 1])
  | _ => pure ()

/-- `scopeEnd(s, k)`: free the frames of the (done) tasks of scope `k`. -/
def scopeEndFunc (heap : Bool) : Func := mkFunc scopeEndFn [("s", .ptr), ("k", .bv .w64)] [] fun
  | [s, k] => do
    let n ← ld s offN "n"
    let t ← ldp s offTbl "tbl"
    forN n "free" fun i => do
      let sc ← ldA (ent t i 16) "sc"
      let mine ← bin .eq .w64 sc k
      let stt ← ldA (ent t i 24) "st"
      let done ← bin .eq .w64 stt (i64 2)
      let both ← bin .and .w1 mine done
      let fr ← fresh .ptr "fr"
      -- a task's heap result is dropped with its frame (SPEC-v3 §10.11)
      let dropRes ← if heap then collect do
          let hr ← ldA { base := .local fr, offset := frHeapResult } "heapres"
          let isH ← bin .eq .w64 hr (i64 1)
          let rv ← fresh .ptr "res"
          emit (.ite isH [.load rv .w64 { base := .local fr, offset := frResult },
                          .call .direct [] Heap.dropFn [.local rv]] [])
        else pure []
      emit (.ite both ([.load fr .w64 (ent t i 0)] ++ dropRes ++ [.hfree (.local fr),
                       .store .w64 (ent t i 24) (i64 3)]) [])
  | _ => pure ()

/-- `taskDone(s, id) -> Bool`. -/
def taskDoneFunc : Func := mkFunc taskDoneFn [("s", .ptr), ("id", .bv .w64)] [.bv .w1] fun
  | [s, id] => do
    let t ← ldp s offTbl "tbl"
    let stt ← ldA (ent t id 24) "st"
    let d ← bin .uge .w64 stt (i64 2)
    emit (.ret [d])
  | _ => pure ()

/-- `taskFrame(s, id) -> ptr`. -/
def taskFrameFunc : Func := mkFunc taskFrameFn [("s", .ptr), ("id", .bv .w64)] [.ptr] fun
  | [s, id] => do
    let t ← ldp s offTbl "tbl"
    let f ← ldA (ent t id 0) "fr" .ptr
    emit (.ret [f])
  | _ => pure ()

/-- `post(s, actor, msg)`: append a message to an actor's mailbox. An actor block is
`{head : ptr, tail : ptr, count : U64, _}` and then its state; a message is
`{next : ptr, member : U64, done : U64, _, result : 16 bytes, args : 16 bytes each}`. -/
def postFunc : Func := mkFunc postFn [("s", .ptr), ("id", .bv .w64), ("msg", .ptr)] [] fun
  | [s, id, msg] => do
    let blk ← fresh .ptr "blk"
    emit (.call .direct [blk] taskFrameFn [s, id])
    let b : Operand := .local blk
    let cnt ← ld b 16 "cnt"
    let empty ← bin .eq .w64 cnt (i64 0)
    let tl ← fresh .ptr "tail"
    emit (.ite empty [.store .w64 { base := b, offset := 0 } msg]
      [.load tl .w64 { base := b, offset := 8 }, .store .w64 { base := .local tl, offset := 0 } msg])
    emit (.store .w64 { base := b, offset := 8 } msg)
    let c1 ← bin .add .w64 cnt (i64 1)
    st b 16 c1
    emit (.call .direct [] sigPtrFn [s, b])
  | _ => pure ()

/-- `chanNew(s, cap) -> id`: a channel block `{cap, len, head : U64, _}` and `cap` slots of 16
bytes, registered as an object (status 4); `site` is the `out of memory` trap site of a
capacity of 2^32 or more. -/
def chanNewFunc (site : Nat) : Func := mkFunc chanNewFn [("s", .ptr), ("cap", .bv .w64)] [.bv .w64] fun
  | [s, cap] => do
    let big ← bin .uge .w64 cap (i64 (2 ^ 32))
    emit (.ite big [.trap .outOfMemory site] [])
    let bytes ← bin .mul .w64 cap (i64 16)
    let size ← bin .add .w64 bytes (i64 32)
    let blk ← fresh .ptr "chan"
    emit (.halloc blk size 16)
    st (.local blk) 0 cap
    let id ← fresh (.bv .w64) "id"
    emit (.call .direct [id] addFn [s, .local blk, i64 0, i64 0])
    let t ← ldp s offTbl "tbl"
    emit (.store .w64 (ent t (.local id) 24) (i64 4))
    emit (.ret [.local id])
  | _ => pure ()

/-- `run(s)`: poll tasks until task 0 is done; `site` is the trap site of `deadlock`. -/
def runFunc (site : Nat) : Func := mkFunc runFn [("s", .ptr)] [] fun
  | [s] => do
    let body ← collect do
      let t ← ldp s offTbl "tbl"
      let st0 ← ldA (ent t (i64 0) 24) "st0"
      let fin ← bin .uge .w64 st0 (i64 2)
      emit (.brIf fin "run_end")
      let n ← ld s offN "n"
      let cnt ← fresh (.bv .w64) "cnt" true
      emit (.mov cnt (i64 0))
      forN n "count" fun i => do
        let stt ← ldA (ent t i 24) "st"
        let r ← bin .eq .w64 stt (i64 0)
        emit (.ite r [.bin cnt .add .w64 (.local cnt) (i64 1)] [])
      let none ← bin .eq .w64 (.local cnt) (i64 0)
      emit (.ite none [.trap .deadlock site] [])
      let rnd ← fresh (.bv .w64) "rnd"
      emit (.call .direct [rnd] randFn [s])
      let j ← fresh (.bv .w64) "j" true
      emit (.bin j .urem .w64 (.local rnd) (.local cnt))
      -- the j-th runnable task, in id order
      let i ← fresh (.bv .w64) "pick" true
      emit (.mov i (i64 0))
      let find ← collect do
        let stt ← ldA (ent t (.local i) 24) "st"
        let r ← bin .eq .w64 stt (i64 0)
        let last ← bin .eq .w64 (.local j) (i64 0)
        let hit ← bin .and .w1 r last
        emit (.brIf hit "find_end")
        emit (.ite r [.bin j .sub .w64 (.local j) (i64 1)] [])
        emit (.bin i .add .w64 (.local i) (i64 1))
        emit (.br "find")
      emit (.block "find_end" [.loop "find" find])
      let fr ← ldA (ent t (.local i) 0) "fr" .ptr
      let fnid ← ldA (ent t (.local i) 8) "fn"
      let res ← fresh (.bv .w64) "res"
      emit (.call .direct [res] dispatchFn [fnid, fr, s])
      -- the poll may have added tasks (and moved the table)
      let t ← ldp s offTbl "tbl2"
      let n2 ← ld s offN "n2"
      let blocked ← bin .eq .w64 (.local res) (i64 2)
      let wake ← collect do
        forN n2 "wake" fun k => do
          let stt ← ldA (ent t k 24) "st"
          let b ← bin .eq .w64 stt (i64 1)
          emit (.ite b [.store .w64 (ent t k 24) (i64 0)] [])
      let isDone ← bin .eq .w64 (.local res) (i64 0)
      emit (.ite blocked [.store .w64 (ent t (.local i) 24) (i64 1)]
        ([.ite isDone [.store .w64 (ent t (.local i) 24) (i64 2)] []] ++ wake))
      emit (.br "run")
    emit (.block "run_end" [.loop "run" body])
  | _ => pure ()

/-- `lock(s)` / `unlock(s)`: every read or write of state that several tasks share (the
task table, scopes, mailboxes, messages' `done` words, channels) is between the two. In
Flow they do nothing (one thread runs every task: the interpreter, wasm, `-DCLEVER_SIM`);
the C backend prints them as the runtime's task mutex for the multi-core executor
(SPEC-v3 §10.9 C5). -/
def lockFunc : Func := mkFunc lockFn [("s", .ptr)] [] fun _ => emit (.ret [])
def unlockFunc : Func := mkFunc unlockFn [("s", .ptr)] [] fun _ => emit (.ret [])

/-- `waitid(s, key)` / `waitptr(s, p)`: the task being polled is about to report no progress
until `key` (a tagged id) or the object at `p` changes; `sigid` / `sigptr`: it changed. All
four are called under the lock. They do nothing in Flow, where every progress wakes every
blocked task (`runFunc`); the multi-core executor of the C runtime wakes only the tasks
waiting on what changed (SPEC-v3 §10.9 C5). A task's completion is a change of its
`keyTask` and its scope's `keyScope`, which the runtime signals itself. -/
def waitIdFunc : Func := mkFunc waitIdFn [("s", .ptr), ("key", .bv .w64)] [] fun _ => emit (.ret [])
def waitPtrFunc : Func := mkFunc waitPtrFn [("s", .ptr), ("p", .ptr)] [] fun _ => emit (.ret [])
def sigIdFunc : Func := mkFunc sigIdFn [("s", .ptr), ("key", .bv .w64)] [] fun _ => emit (.ret [])
def sigPtrFunc : Func := mkFunc sigPtrFn [("s", .ptr), ("p", .ptr)] [] fun _ => emit (.ret [])

/-- The helpers; `site` is the trap site of `deadlock`. -/
def helpers (site : Nat) (heap : Bool := false) : List Func :=
  [newFunc, freeFunc heap, addFunc, randFunc, scopeBeginFunc, scopeDoneFunc, scopeEndFunc heap,
   taskDoneFunc, taskFrameFunc, postFunc, chanNewFunc (site + 2), runFunc site,
   lockFunc, unlockFunc, waitIdFunc, waitPtrFunc, sigIdFunc, sigPtrFunc]

end Clever.Flow.Executor
