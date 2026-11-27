/-!
# Clever.Par — deterministic data parallelism for pure passes

`parMapE f xs` is `xs.mapM f` in `Except`, computed in Lean tasks: the items are cut into
chunks, each chunk runs in its own task, and the results are collected in order. The error,
when there is one, is the error of the first item (in list order) that fails: exactly what
`mapM` returns, since `mapM` stops at that item. The output therefore never depends on
scheduling; only the time does.
-/

namespace Clever.Par

/-- `xs` in chunks of `n` (the last may be shorter). -/
def chunks {α} (n : Nat) (xs : Array α) : Array (Array α) := Id.run do
  let n := max n 1
  let mut out : Array (Array α) := #[]
  let mut i := 0
  while i < xs.size do
    out := out.push (xs.extract i (i + n))
    i := i + n
  return out

/-- Chunk size for `size` items: about 256 tasks (small chunks keep one large item from
holding up a whole chunk), at least `minChunk` items each. -/
def chunkSize (size minChunk : Nat) : Nat := max minChunk ((size + 255) / 256)

/-- `xs.mapM f` (in `Except`), the chunks evaluated in parallel tasks; see the module doc. -/
def parMapE {ε α β} (f : α → Except ε β) (xs : Array α) (minChunk : Nat := 4) :
    Except ε (Array β) := do
  if xs.size ≤ minChunk then return ← xs.mapM f
  let tasks := (chunks (chunkSize xs.size minChunk) xs).map fun c =>
    Task.spawn fun _ => c.mapM f
  let mut out : Array β := Array.mkEmpty xs.size
  for t in tasks do
    out := out ++ (← t.get)
  return out

/-- `xs.map f`, the chunks evaluated in parallel tasks. -/
def parMap {α β} (f : α → β) (xs : Array α) (minChunk : Nat := 4) : Array β :=
  if xs.size ≤ minChunk then xs.map f else
  let tasks := (chunks (chunkSize xs.size minChunk) xs).map fun c => Task.spawn fun _ => c.map f
  tasks.foldl (fun acc t => acc ++ t.get) (Array.mkEmpty xs.size)

end Clever.Par
