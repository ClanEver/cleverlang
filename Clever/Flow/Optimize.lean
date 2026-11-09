import Clever.Flow.Interp
import Clever.Flow.Legalize
import Std.Data.HashMap

/-!
Bounded, target-independent Flow optimizations, implemented in Lean.

Small pointer helpers (no stack allocations, no loops) are inlined into their callers,
exposing their memory accesses to later passes. Depth, callee size and total expansion
are bounded.
The reference interpreter path stays unoptimized, allowing differential tests to compare
the two independently. These passes are tested, not yet proved semantics-preserving.
They never treat a source law as an assumption.
-/
namespace Clever.Flow.Optimize

partial def cost (xs : List Inst) : Nat := xs.foldl (fun n i => n + match i with
  | .block _ b | .loop _ b => 1 + cost b
  | .ite _ t e => 1 + cost t + cost e
  | _ => 1) 0

def mapAddr (op : Operand → Operand) (a : Addr) : Addr :=
  { a with base := op a.base, index := a.index.map op }

partial def rename (id : LocalId → LocalId) (label : String → String)
    (xs : List Inst) : List Inst := xs.map fun i =>
  let op : Operand → Operand := fun | .local n => .local (id n) | o => o
  let ad := mapAddr op
  match i with
  | .bin d k w a b => .bin (id d) k w (op a) (op b)
  | .not d w a => .not (id d) w (op a)
  | .zext d a b v => .zext (id d) a b (op v)
  | .trunc d a b v => .trunc (id d) a b (op v)
  | .select d ty c a b => .select (id d) ty (op c) (op a) (op b)
  | .mov d v => .mov (id d) (op v)
  | .alloca d n a => .alloca (id d) n a
  | .dataAddr d s => .dataAddr (id d) s
  | .addr d a => .addr (id d) (ad a)
  | .load d w a => .load (id d) w (ad a)
  | .store w a v => .store w (ad a) (op v)
  | .memcpy a b n => .memcpy (ad a) (ad b) n
  | .memset a b n => .memset (ad a) b n
  | .call k ds f vs => .call k (ds.map id) f (vs.map op)
  | .block l b => .block (label l) (rename id label b)
  | .loop l b => .loop (label l) (rename id label b)
  | .ite c t e => .ite (op c) (rename id label t) (rename id label e)
  | .br l => .br (label l)
  | .brIf c l => .brIf (op c) (label l)
  | .ret vs => .ret (vs.map op)
  | .trap r => .trap r

partial def inlineReturns (ds : List LocalId) (exit : String) (xs : List Inst) : List Inst :=
  xs.flatMap fun i => match i with
  | .ret vs => (ds.zip vs).map (fun (d, v) => Inst.mov d v) ++ [.br exit]
  | .block l b => [.block l (inlineReturns ds exit b)]
  | .loop l b => [.loop l (inlineReturns ds exit b)]
  | .ite c t e => [.ite c (inlineReturns ds exit t) (inlineReturns ds exit e)]
  | _ => [i]

partial def hasStackOrLoop (xs : List Inst) : Bool := xs.any fun i => match i with
  | .alloca .. | .loop .. => true
  | .block _ b => hasStackOrLoop b
  | .ite _ t e => hasStackOrLoop t || hasStackOrLoop e
  | _ => false

structure InlineState where
  locals : List Local
  next : Nat
  budget : Nat := 4000

partial def inlineBody (m : Module) (depth : Nat) (xs : List Inst) :
    StateM InlineState (List Inst) := do
  let mut out := []
  for i in xs do
    match i with
    | .call .direct ds name args =>
      let st : InlineState ← get
      if let some f := m.findFunc? name then
        if depth > 0 && cost f.body ≤ 180 && cost f.body ≤ st.budget &&
            f.paramTys.contains .ptr && !hasStackOrLoop f.body then
          let base := st.next
          let newLocals := f.locals.map fun l => { l with id := base + l.id }
          let locals := st.locals.map fun l =>
            if ds.contains l.id then { l with mutable := true } else l
          set ({ locals := locals ++ newLocals, next := base + f.nextLocalId, budget := st.budget - cost f.body } : InlineState)
          let exit := s!"opt_inline_{base}_exit"
          let body := rename (base + ·) (fun l => s!"opt_inline_{base}_{l}") f.body
          let body := inlineReturns ds exit body
          let init := (f.params.zip args).map fun (p, a) => Inst.mov (base + p) a
          let body ← inlineBody m (depth - 1) body
          out := out ++ init ++ [.block exit body]
          continue
      out := out ++ [i]
    | .block l b => out := out ++ [.block l (← inlineBody m depth b)]
    | .loop l b => out := out ++ [.loop l (← inlineBody m depth b)]
    | .ite c t e => out := out ++ [.ite c (← inlineBody m depth t) (← inlineBody m depth e)]
    | _ => out := out ++ [i]
  return out

def optimizeFunc (m : Module) (f : Func) : Func := Id.run do
  let (body, st) := (inlineBody m 2 f.body).run ⟨f.locals, f.nextLocalId, 4000⟩
  return { f with body, locals := st.locals }

def optimize (m : Module) : Except String Module := do
  let m := { m with funcs := m.funcs.map (optimizeFunc m) }
  Legalize.validate none m
  return m

end Clever.Flow.Optimize
