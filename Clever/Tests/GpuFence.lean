import Clever.Flow.GpuFence

/-!
# Tests for `Flow.GpuFence`: where the host waits for queued CUDA launches (SPEC-v3 §5.12)

Run by `tests/run.sh` (`lake env lean Clever/Tests/GpuFence.lean`). Each case is a small host
function around launches of the stub `k`; the expectation is the body `insert` returns.
-/

open Clever.Flow

namespace GpuFenceTest

def launch : Inst := .call .extern [] "k" []
def fence : Inst := GpuFence.fence
def at0 (p : LocalId) : Addr := { base := .local p, index := none, scale := 0, offset := 0 }
def load : Inst := .load 9 .w32 (at0 0)

def sq : Func := { name := "sq", params := [0], results := [.bv .w32], locals := [],
                   body := [.bin 1 .mul .w32 (.local 0) (.local 0), .ret [.local 1]] }
def rd : Func := { name := "rd", params := [0], results := [.bv .w32], locals := [],
                   body := [.load 1 .w32 (at0 0), .ret [.local 1]] }
-- calls `rd`: touches memory through its callee
def viaRd : Func := { name := "viaRd", params := [0], results := [.bv .w32], locals := [],
                      body := [.call .direct [1] "rd" [.local 0], .ret [.local 1]] }

def host (body : List Inst) : Func := { name := "host", params := [], results := [], locals := [], body }

def fenced (body : List Inst) : List Inst :=
  match (GpuFence.insert { funcs := [sq, rd, viaRd, host body] } ["k"]).funcs.find? (·.name == "host") with
  | some f => f.body
  | none => []

-- memory-free callees, transitively
#guard GpuFence.memoryFree { funcs := [sq, rd, viaRd] } == ["sq"]

-- launches, a memory-free call and a loop of launches queue; a call that reads memory waits
#guard fenced [launch, .call .direct [2] "sq" [.local 0], launch,
               .loop "lp" [launch, .brIf (.local 5) "lp"],
               .call .direct [3] "rd" [.local 0], .ret []] ==
  [launch, .call .direct [2] "sq" [.local 0], launch, .loop "lp" [launch, .brIf (.local 5) "lp"],
   fence, .call .direct [3] "rd" [.local 0], .ret []]

-- a memory access waits; a launch on one arm reaches the end of the function
#guard fenced [launch, .ite (.local 5) [load] []] ==
  [launch, .ite (.local 5) [fence, load] [], fence]

-- a branch out of a block carries the queued launch to the block's end
#guard fenced [.block "b" [launch, .brIf (.local 5) "b", load], .ret []] ==
  [.block "b" [launch, .brIf (.local 5) "b", fence, load], fence, .ret []]

-- a loop whose body launches waits at its head before a read at the top of the next pass
#guard fenced [.loop "lp" [load, launch, .brIf (.local 5) "lp"]] ==
  [.loop "lp" [fence, load, launch, .brIf (.local 5) "lp"], fence]

-- nothing queued, nothing to wait for; a module without launches is unchanged
#guard fenced [load, .call .direct [3] "viaRd" [.local 0], .ret []] ==
  [load, .call .direct [3] "viaRd" [.local 0], .ret []]
#guard GpuFence.insert { funcs := [host [launch]] } [] == { funcs := [host [launch]] }

end GpuFenceTest
