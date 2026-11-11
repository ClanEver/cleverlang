/-!
# Clever.Backend.LeanModel.Mem — memory, permission tokens, and the `Buf<U8>` refinement

SPEC-v3 §11.4, stages U2 and U3 (stream `js`), as far as they are built (§11.7):

* **Memory** (U2): `Mem := Nat → UInt8`, with 64-bit little-endian fields (`rd64`,
  `wr64`) and byte copies, and their read-after-write and frame lemmas.
* **Permission tokens** (U2): `Perm` is a range `[base, base + len)` with a fraction
  `num / den`. A store needs a *full* token covering its bytes (`store8`, `store64` take
  that proof as an argument, so an implementation that writes without one does not type
  check); `covers` says which bytes a token grants.
* **Fractional permissions model reference counts**: the reference `i` of a `World` holds
  `tokAt b` for its block `b`, the whole block with the fraction `1 / rc`.
  `tok_full_iff`: under the invariant, the token of a reference to a mortal block is full
  exactly when no other reference names the block. So the in-place branch of `push` (taken
  only when `rc = 1`, and written with `store8`/`store64` and that token) is the
  copy-on-write rule of §2.4 made checkable.
* **Refinement** (U3): a `World` is a memory, an allocation frontier `top` and the handles
  of the live references. `absAt m b` is the `Array UInt8` a block denotes (its `len`
  field and the bytes at offset 32). `World.push`, `share`, `drop`, `len`, `get` follow
  `Clever/Flow/Heap.lean` (header `{rc, len, cap, flags}` at 0/8/16/24, data at 32;
  `reserve`'s capacity rule, `alloc`'s 2^40 limit, `drop`'s immortal / last / `rc - 1`
  cases, `share`'s `rc + 1`) and Lower's push fast path. Proved, for every reference:
  - `push_self`: `abs (push i v) i = (abs i).push v`;
  - `push_other`: every other reference keeps its value, even one to the same block;
  - `push_inv`, `share_inv`, `drop_inv`: the invariant `Inv` (each mortal block's `rc` is
    the number of references to it, blocks are disjoint, below `top`, `len ≤ cap < 2^40`)
    is kept;
  - `share_abs`, `drop_abs`, `len_refines`, `get_refines`.

**Not covered** (SPEC-v3 §11.7): the surface (`unsafe fun`, `RawPtr`, `Perm` as a Clever
type, erasure at Mono, U1) is not built, so these operations are a Lean transcription of
`Clever/Flow/Heap.lean` and Lower's push, not generated from a Clever module, and Lower
does not call an unsafe library. The allocator is a bump allocator (`top`; the real one
reuses freed blocks, which is unobservable since addresses are), and `flags` is not modeled.
Only `propext`, `Classical.choice` and `Quot.sound` are used (`tests/unsafe/check.sh`).
-/

namespace Clever.LeanModel.Mem

abbrev Mem := Nat → UInt8

def rd64 (m : Mem) (a : Nat) : Nat :=
  (m a).toNat + (m (a+1)).toNat * 256 + (m (a+2)).toNat * 65536 + (m (a+3)).toNat * 16777216 +
  (m (a+4)).toNat * 4294967296 + (m (a+5)).toNat * 1099511627776 +
  (m (a+6)).toNat * 281474976710656 + (m (a+7)).toNat * 72057594037927936

def upd (m : Mem) (a : Nat) (b : UInt8) : Mem := fun x => if x = a then b else m x

def wr64 (m : Mem) (a v : Nat) : Mem :=
  let m := upd m a (UInt8.ofNat v)
  let m := upd m (a+1) (UInt8.ofNat (v / 256))
  let m := upd m (a+2) (UInt8.ofNat (v / 65536))
  let m := upd m (a+3) (UInt8.ofNat (v / 16777216))
  let m := upd m (a+4) (UInt8.ofNat (v / 4294967296))
  let m := upd m (a+5) (UInt8.ofNat (v / 1099511627776))
  let m := upd m (a+6) (UInt8.ofNat (v / 281474976710656))
  upd m (a+7) (UInt8.ofNat (v / 72057594037927936))

theorem upd_other (m : Mem) (a : Nat) (b : UInt8) (x : Nat) (h : x ≠ a) : upd m a b x = m x := by
  simp [upd, h]

theorem upd_same (m : Mem) (a : Nat) (b : UInt8) : upd m a b a = b := by simp [upd]

theorem wr64_other (m : Mem) (a v x : Nat) (h : x < a ∨ a + 8 ≤ x) : wr64 m a v x = m x := by
  simp only [wr64, upd]
  repeat (rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))])

theorem rd64_wr64 (m : Mem) (a v : Nat) : rd64 (wr64 m a v) a = v % 18446744073709551616 := by
  simp [rd64, wr64, upd]
  omega

theorem rd64_frame (m : Mem) (a v b : Nat) (h : b + 8 ≤ a ∨ a + 8 ≤ b) :
    rd64 (wr64 m a v) b = rd64 m b := by
  simp only [rd64]
  repeat rw [wr64_other _ _ _ _ (by omega)]

theorem rd64_upd (m : Mem) (a b : Nat) (v : UInt8) (h : b + 8 ≤ a ∨ a < b) :
    rd64 (upd m a v) b = rd64 m b := by
  simp only [rd64]
  repeat rw [upd_other _ _ _ _ (by omega)]

/-! Copy -/
def copy (m : Mem) (dst src n : Nat) : Mem :=
  fun x => if dst ≤ x ∧ x < dst + n then m (src + (x - dst)) else m x

theorem copy_in (m : Mem) (dst src n k : Nat) (h : k < n) : copy m dst src n (dst + k) = m (src + k) := by
  simp [copy, h]

theorem copy_out (m : Mem) (dst src n x : Nat) (h : x < dst ∨ dst + n ≤ x) : copy m dst src n x = m x := by
  simp only [copy]; split
  · rename_i h'; omega
  · rfl



/-! Permission tokens -/
structure Perm where
  base : Nat
  len  : Nat
  num  : Nat
  den  : Nat
  deriving Repr, DecidableEq

def Perm.full (p : Perm) : Prop := p.num = p.den
def Perm.covers (p : Perm) (a n : Nat) : Prop := p.base ≤ a ∧ a + n ≤ p.base + p.len

def store8 (m : Mem) (p : Perm) (a : Nat) (v : UInt8) (_ : p.full ∧ p.covers a 1) : Mem := upd m a v
def store64 (m : Mem) (p : Perm) (a v : Nat) (_ : p.full ∧ p.covers a 8) : Mem := wr64 m a v

def immortal : Nat := 2 ^ 62

structure World where
  mem  : Mem
  top  : Nat
  refs : List Nat

def rcOf (m : Mem) (b : Nat) : Nat := rd64 m b
def lenOf (m : Mem) (b : Nat) : Nat := rd64 m (b + 8)
def capOf (m : Mem) (b : Nat) : Nat := rd64 m (b + 16)

def absAt (m : Mem) (b : Nat) : Array UInt8 := Array.ofFn (n := lenOf m b) fun k => m (b + 32 + k)

def World.abs (w : World) (i : Nat) : Array UInt8 := absAt w.mem (w.refs.getD i 0)

def count (b : Nat) (refs : List Nat) : Nat := (refs.filter (· == b)).length

/-- The token a reference to block `b` holds: the whole block, with the fraction `1 / rc`. -/
def tokAt (m : Mem) (b : Nat) : Perm :=
  { base := b, len := 32 + capOf m b, num := 1, den := rcOf m b }

/-- The token reference `i` holds. -/
def World.tok (w : World) (i : Nat) : Perm := tokAt w.mem (w.refs.getD i 0)

structure Inv (w : World) : Prop where
  rc    : ∀ b ∈ w.refs, rcOf w.mem b < immortal → rcOf w.mem b = count b w.refs
  fits  : ∀ b ∈ w.refs, lenOf w.mem b ≤ capOf w.mem b
  small : ∀ b ∈ w.refs, capOf w.mem b < 2 ^ 40
  below : ∀ b ∈ w.refs, b + 32 + capOf w.mem b ≤ w.top
  disj  : ∀ b ∈ w.refs, ∀ c ∈ w.refs, b ≠ c → b + 32 + capOf w.mem b ≤ c ∨ c + 32 + capOf w.mem c ≤ b

def maxCap : Nat := 2 ^ 40

/-- The capacity `reserve(h, len + 1)` gives a copy (Clever/Flow/Heap.lean): the same
capacity if the element fits, else `max(len + 1, 2·cap, 32)` (bytes: `⌈32 / 1⌉ = 32`). -/
def newCap (len cap : Nat) : Nat := if len + 1 ≤ cap then cap else max (len + 1) (max (2 * cap) 32)

theorem newCap_ge (len cap : Nat) : len + 1 ≤ newCap len cap ∧ cap ≤ newCap len cap := by
  unfold newCap; split <;> omega

/-- `drop` of the old reference after the copy: nothing for an immortal block, nothing
written for the last reference (the block is freed; the model never reuses addresses),
else `rc - 1`. -/
def dropRc (m : Mem) (b : Nat) : Mem :=
  if rcOf m b ≥ immortal ∨ rcOf m b = 1 then m else wr64 m b (rcOf m b - 1)

theorem dropRc_other (m : Mem) (b x : Nat) (h : x < b ∨ b + 8 ≤ x) : dropRc m b x = m x := by
  unfold dropRc; split
  · rfl
  · exact wr64_other _ _ _ _ h

/-- The copy path of `push`: a fresh block at `top` of capacity `cap'` holding the `len`
bytes, the old reference dropped, then the store and the new length. -/
def World.copyPush (w : World) (i : Nat) (v : UInt8) (cap' : Nat) : World :=
  let b := w.refs.getD i 0
  let len := lenOf w.mem b
  let n := w.top
  let m1 := wr64 (wr64 (wr64 w.mem n 1) (n + 8) len) (n + 16) cap'
  let m2 := copy m1 (n + 32) (b + 32) len
  let m3 := dropRc m2 b
  let m4 := upd m3 (n + 32 + len) v
  let m5 := wr64 m4 (n + 8) (len + 1)
  { mem := m5, top := n + 32 + cap', refs := w.refs.set i n }

/-- `push(v)` on reference `i`, as `Clever/Flow/Heap.lean` and Lower implement it: in place
when the block is unique and has room, the two stores made with the reference's token,
which is full exactly then (`rc = 1`); otherwise the copy path. `none`: the trap
`out of memory` of a capacity ≥ 2^40. -/
def World.push (w : World) (i : Nat) (v : UInt8) : Option World :=
  let b := w.refs.getD i 0
  let len := lenOf w.mem b
  let cap := capOf w.mem b
  if h : rcOf w.mem b = 1 ∧ len < cap then
    let m1 := store8 w.mem (tokAt w.mem b) (b + 32 + len) v
      ⟨by simp [tokAt, Perm.full, h.1], by simp only [tokAt, Perm.covers]; omega⟩
    let m2 := store64 m1 (tokAt w.mem b) (b + 8) (len + 1)
      ⟨by simp [tokAt, Perm.full, h.1], by simp only [tokAt, Perm.covers]; omega⟩
    some { w with mem := m2 }
  else if newCap len cap ≥ maxCap then none
  else some (w.copyPush i v (newCap len cap))



theorem absAt_push (m m' : Mem) (b n : Nat) (v : UInt8)
    (hl : lenOf m' n = lenOf m b + 1)
    (hd : ∀ k, k < lenOf m b → m' (n + 32 + k) = m (b + 32 + k))
    (hv : m' (n + 32 + lenOf m b) = v) :
    absAt m' n = (absAt m b).push v := by
  apply Array.ext
  · simp [absAt, hl]
  · intro k h1 h2
    simp only [absAt, Array.size_ofFn] at h1 h2
    simp only [absAt, Array.getElem_ofFn, Array.getElem_push, Array.size_ofFn]
    split
    · exact hd k (by omega)
    · have : k = lenOf m b := by omega
      subst this; exact hv

theorem absAt_same (m m' : Mem) (b : Nat)
    (hl : lenOf m' b = lenOf m b)
    (hd : ∀ k, k < lenOf m b → m' (b + 32 + k) = m (b + 32 + k)) :
    absAt m' b = absAt m b := by
  apply Array.ext
  · simp [absAt, hl]
  · intro k h1 h2
    simp only [absAt, Array.size_ofFn] at h1 h2
    simp only [absAt, Array.getElem_ofFn]
    exact hd k (by omega)

theorem count_cons (b x : Nat) (l : List Nat) :
    count b (x :: l) = (if x = b then 1 else 0) + count b l := by
  unfold count
  rw [List.filter_cons]
  by_cases h : x = b
  · subst h; simp; omega
  · have : (x == b) = false := by simp [h]
    simp [this, h]

theorem count_pos (l : List Nat) (b i : Nat) (hi : i < l.length) (h : l[i] = b) :
    1 ≤ count b l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    rw [count_cons]
    cases i with
    | zero => simp at h; simp [h]
    | succ i => have := ih i (by simp at hi; omega) (by simpa using h); omega

theorem count_two (l : List Nat) (b i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) (h1 : l[i] = b) (h2 : l[j] = b) : 2 ≤ count b l := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x l ih =>
    rw [count_cons]
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j =>
        simp at h1; simp [h1]
        have := count_pos l b j (by simp at hj; omega) (by simpa using h2); omega
    | succ i =>
      cases j with
      | zero =>
        simp at h2; simp [h2]
        have := count_pos l b i (by simp at hi; omega) (by simpa using h1); omega
      | succ j =>
        have := ih i j (by simp at hi; omega) (by simp at hj; omega) (by omega)
          (by simpa using h1) (by simpa using h2)
        omega

theorem getD_eq (l : List Nat) (i : Nat) (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_mem (l : List Nat) (i : Nat) (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [getD_eq l i hi]; exact List.getElem_mem hi

/-- Pushing onto reference `i` appends `v` to what `i` denotes. -/
theorem push_self (w w' : World) (i : Nat) (v : UInt8) (hI : Inv w) (hi : i < w.refs.length)
    (hp : w.push i v = some w') : w'.abs i = (w.abs i).push v := by
  have hb := getD_mem w.refs i hi
  have hsm := hI.small _ hb
  have hfit := hI.fits _ hb
  have hbel := hI.below _ hb
  simp only [World.push] at hp
  split at hp
  · rename_i h
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [World.abs, store8, store64]
    apply absAt_push
    · simp only [lenOf]; rw [rd64_wr64]
      simp only [lenOf] at hsm hfit h ⊢; omega
    · intro k hk
      rw [wr64_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega)]
    · rw [wr64_other _ _ _ _ (by omega), upd_same]
  · rename_i h
    split at hp
    · simp at hp
    · rename_i hcap
      simp only [Option.some.injEq] at hp
      subst hp
      have hnc := newCap_ge (lenOf w.mem (w.refs.getD i 0)) (capOf w.mem (w.refs.getD i 0))
      simp only [World.abs, World.copyPush]
      rw [getD_eq (w.refs.set i w.top) i (by simpa using hi), List.getElem_set_self]
      rw [getD_eq _ _ hi] at hb hsm hfit hbel h hcap hnc ⊢
      apply absAt_push
      · simp only [lenOf]; rw [rd64_wr64]; simp only [maxCap, capOf, lenOf] at *; omega
      · intro k hk
        simp only [lenOf, capOf] at *
        rw [wr64_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega),
          dropRc_other _ _ _ (by omega), copy_in _ _ _ _ _ hk, wr64_other _ _ _ _ (by omega),
          wr64_other _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega)]
      · rw [wr64_other _ _ _ _ (by omega), upd_same]



/-- Pushing onto reference `i` leaves what every other reference denotes unchanged, even
one to the same block (copy-on-write): in place only when the block is unique (`rc = 1`,
the full token), else the writes go to fresh memory and the old block's `rc`. -/
theorem push_other (w w' : World) (i j : Nat) (v : UInt8) (hI : Inv w)
    (hi : i < w.refs.length) (hj : j < w.refs.length) (hij : j ≠ i)
    (hp : w.push i v = some w') : w'.abs j = w.abs j := by
  have hb := getD_mem w.refs i hi
  have hc := getD_mem w.refs j hj
  have hfitb := hI.fits _ hb
  have hfitc := hI.fits _ hc
  have hbelb := hI.below _ hb
  have hbelc := hI.below _ hc
  simp only [World.push] at hp
  split at hp
  · rename_i h
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [World.abs, store8, store64]
    -- the block is unique: no other reference names it
    have hne : w.refs.getD j 0 ≠ w.refs.getD i 0 := by
      intro e
      have hrc := hI.rc _ hb (by simp only [immortal]; omega)
      rw [getD_eq _ _ hi] at hrc e h
      rw [getD_eq _ _ hj] at e
      have := count_two w.refs w.refs[i] i j hi hj (Ne.symm hij) rfl e
      omega
    have hd := hI.disj _ hc _ hb hne
    apply absAt_same
    · simp only [lenOf] at *
      rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
    · intro k hk
      simp only [lenOf, capOf] at *
      rw [wr64_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega)]
  · rename_i h
    split at hp
    · simp at hp
    · rename_i hcap
      simp only [Option.some.injEq] at hp
      subst hp
      simp only [World.abs, World.copyPush]
      rw [getD_eq (w.refs.set i w.top) j (by simpa using hj), List.getElem_set_ne (Ne.symm hij)]
      rw [getD_eq _ _ hj] at hc hfitc hbelc ⊢
      rw [getD_eq _ _ hi] at hb hfitb hbelb ⊢
      -- every write is at `top` and above, or the old block's `rc`
      have hrc : w.refs[j] + 8 + 8 ≤ w.refs[i] ∨ w.refs[i] + 8 ≤ w.refs[j] + 8 := by
        by_cases e : w.refs[j] = w.refs[i]
        · omega
        · have := hI.disj _ hc _ hb e; omega
      have hrck : ∀ k, k < lenOf w.mem w.refs[j] →
          w.refs[j] + 32 + k < w.refs[i] ∨ w.refs[i] + 8 ≤ w.refs[j] + 32 + k := by
        intro k hk
        by_cases e : w.refs[j] = w.refs[i]
        · omega
        · have := hI.disj _ hc _ hb e; omega
      apply absAt_same
      · simp only [lenOf, capOf] at *
        rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
        simp only [rd64]
        rw [dropRc_other _ _ _ (by omega), dropRc_other _ _ _ (by omega),
          dropRc_other _ _ _ (by omega), dropRc_other _ _ _ (by omega),
          dropRc_other _ _ _ (by omega), dropRc_other _ _ _ (by omega),
          dropRc_other _ _ _ (by omega), dropRc_other _ _ _ (by omega)]
        repeat rw [copy_out _ _ _ _ _ (by omega)]
        repeat rw [wr64_other _ _ _ _ (by omega)]
      · intro k hk
        have := hrck k hk
        simp only [lenOf, capOf] at *
        rw [wr64_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega),
          dropRc_other _ _ _ (by omega), copy_out _ _ _ _ _ (by omega),
          wr64_other _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega),
          wr64_other _ _ _ _ (by omega)]



theorem count_set (l : List Nat) (i n c : Nat) (hi : i < l.length) :
    count c (l.set i n) + (if l[i] = c then 1 else 0) = count c l + (if n = c then 1 else 0) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, count_cons, List.getElem_cons_zero]; omega
    | succ i =>
      simp only [List.set_cons_succ, count_cons, List.getElem_cons_succ]
      have := ih i (by simp at hi; omega); omega

theorem count_zero (l : List Nat) (c : Nat) (h : c ∉ l) : count c l = 0 := by
  unfold count
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha; simp only [beq_iff_eq]; intro e; subst e; exact h ha

theorem mem_set (l : List Nat) (i n c : Nat) (h : c ∈ l.set i n) : c = n ∨ c ∈ l := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem dropRc_eq (m : Mem) (b : Nat) (h : ¬(rcOf m b ≥ immortal ∨ rcOf m b = 1)) :
    dropRc m b = wr64 m b (rcOf m b - 1) := by
  unfold dropRc; split
  · rename_i h'; exact absurd h' h
  · rfl

theorem dropRc_self (m : Mem) (b : Nat) (h : rcOf m b ≥ immortal ∨ rcOf m b = 1) :
    dropRc m b = m := by
  unfold dropRc; split
  · rfl
  · rename_i h'; exact absurd h h'

theorem rd64_congr (m m' : Mem) (a : Nat) (h : ∀ k, k < 8 → m' (a + k) = m (a + k)) :
    rd64 m' a = rd64 m a := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [rd64, h0, h1, h2, h3, h4, h5, h6, h7]

theorem count_pos_of_mem (l : List Nat) (c : Nat) (h : c ∈ l) : 1 ≤ count c l := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact count_pos l c i hi e

/-- `push` keeps the invariant: reference counts equal the references (for mortal blocks),
blocks are disjoint and below `top`. -/
theorem push_inv (w w' : World) (i : Nat) (v : UInt8) (hI : Inv w) (hi : i < w.refs.length)
    (hp : w.push i v = some w') : Inv w' := by
  have hb := getD_mem w.refs i hi
  have hfitb := hI.fits _ hb
  have hbelb := hI.below _ hb
  have hsmb := hI.small _ hb
  simp only [World.push] at hp
  split at hp
  · rename_i h
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [store8, store64]
    generalize hbdef : w.refs.getD i 0 = b at *
    -- the writes: the `len` field and one data byte of `b`; every header field of every
    -- block but `b`'s `len` keeps its value
    have rdc : ∀ c ∈ w.refs, ∀ o, o + 8 ≤ 32 → (c ≠ b ∨ o = 0 ∨ o = 16) →
        rd64 (wr64 (upd w.mem (b + 32 + lenOf w.mem b) v) (b + 8) (lenOf w.mem b + 1)) (c + o)
          = rd64 w.mem (c + o) := by
      intro c hc o ho hor
      by_cases e : c = b
      · subst e
        rcases hor with hor | hor
        · exact absurd rfl hor
        · simp only [capOf, lenOf] at *
          rcases hor with hor | hor <;> subst hor <;>
            rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
      · have hd := hI.disj _ hc _ hb e
        simp only [capOf, lenOf] at *
        rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
    have rc' : ∀ c ∈ w.refs, rcOf (wr64 (upd w.mem (b + 32 + lenOf w.mem b) v) (b + 8)
        (lenOf w.mem b + 1)) c = rcOf w.mem c := fun c hc => by
      have := rdc c hc 0 (by omega) (Or.inr (Or.inl rfl)); simpa [rcOf] using this
    have cap' : ∀ c ∈ w.refs, capOf (wr64 (upd w.mem (b + 32 + lenOf w.mem b) v) (b + 8)
        (lenOf w.mem b + 1)) c = capOf w.mem c := fun c hc => by
      have := rdc c hc 16 (by omega) (Or.inr (Or.inr rfl)); simpa [capOf] using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro c hc; rw [rc' c hc]; exact hI.rc c hc
    · intro c hc
      rw [cap' c hc]
      by_cases e : c = b
      · subst e; simp only [lenOf]; rw [rd64_wr64]; simp only [lenOf, capOf] at *; omega
      · have := rdc c hc 8 (by omega) (Or.inl e); simp only [lenOf] at *; rw [this]
        exact hI.fits c hc
    · intro c hc; rw [cap' c hc]; exact hI.small c hc
    · intro c hc; rw [cap' c hc]; exact hI.below c hc
    · intro c hc d hd ne; rw [cap' c hc, cap' d hd]; exact hI.disj c hc d hd ne
  · rename_i h
    split at hp
    · simp at hp
    · rename_i hcap
      simp only [Option.some.injEq] at hp
      subst hp
      simp only [World.copyPush]
      rw [getD_eq _ _ hi] at hb hfitb hbelb hsmb h hcap ⊢
      generalize hbdef : w.refs[i] = b at *
      have hnc := newCap_ge (lenOf w.mem b) (capOf w.mem b)
      generalize hcdef : newCap (lenOf w.mem b) (capOf w.mem b) = cap' at *
      simp only [maxCap] at hcap
      -- every block of `w` lies below `top`, where the fresh block starts
      have hlow : ∀ c ∈ w.refs, c + 32 + capOf w.mem c ≤ w.top := hI.below
      have hnin : w.top ∉ w.refs := fun hm => by have := hlow _ hm; omega
      -- the new memory below `top`: unchanged except the old block's `rc`
      let M := wr64 (upd (dropRc (copy (wr64 (wr64 (wr64 w.mem w.top 1) (w.top + 8)
        (lenOf w.mem b)) (w.top + 16) cap') (w.top + 32) (b + 32) (lenOf w.mem b)) b)
        (w.top + 32 + lenOf w.mem b) v) (w.top + 8) (lenOf w.mem b + 1)
      have pt : ∀ x, x < w.top → (x < b ∨ b + 8 ≤ x) → M x = w.mem x := by
        intro x hx hb'
        simp only [M]
        rw [wr64_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega),
          dropRc_other _ _ _ hb', copy_out _ _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega),
          wr64_other _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega)]
      have hdr : ∀ c ∈ w.refs, ∀ o, o + 8 ≤ 32 → (c ≠ b ∨ o = 8 ∨ o = 16) →
          rd64 M (c + o) = rd64 w.mem (c + o) := by
        intro c hc o ho hor
        apply rd64_congr
        intro k hk
        have := hlow c hc
        apply pt _ (by omega)
        by_cases e : c = b
        · subst e; omega
        · have := hI.disj _ hc _ hb e; omega
      have len' : ∀ c ∈ w.refs, lenOf M c = lenOf w.mem c := fun c hc => by
        by_cases e : c = b
        · exact hdr c hc 8 (by omega) (Or.inr (Or.inl rfl))
        · exact hdr c hc 8 (by omega) (Or.inl e)
      have cap'' : ∀ c ∈ w.refs, capOf M c = capOf w.mem c := fun c hc => by
        by_cases e : c = b
        · exact hdr c hc 16 (by omega) (Or.inr (Or.inr rfl))
        · exact hdr c hc 16 (by omega) (Or.inl e)
      have rcc : ∀ c ∈ w.refs, c ≠ b → rcOf M c = rcOf w.mem c := fun c hc e => by
        have := hdr c hc 0 (by omega) (Or.inl e); simpa [rcOf] using this
      -- the old block's `rc`: one less, unless immortal or freed
      have rcb : ¬(rcOf w.mem b ≥ immortal ∨ rcOf w.mem b = 1) → rcOf M b = rcOf w.mem b - 1 := by
        intro hm
        have hrc2 : rcOf (copy (wr64 (wr64 (wr64 w.mem w.top 1) (w.top + 8) (lenOf w.mem b))
            (w.top + 16) cap') (w.top + 32) (b + 32) (lenOf w.mem b)) b = rcOf w.mem b := by
          simp only [rcOf]; apply rd64_congr; intro k hk
          rw [copy_out _ _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega),
            wr64_other _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega)]
        simp only [M, rcOf]
        rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
        rw [dropRc_eq _ _ (by rw [hrc2]; exact hm), rd64_wr64, hrc2]
        simp only [rcOf] at hm ⊢
        have : rd64 w.mem b < 18446744073709551616 + 1 := by
          simp only [rd64]
          have := (w.mem b).toNat_lt; have := (w.mem (b+1)).toNat_lt
          have := (w.mem (b+2)).toNat_lt; have := (w.mem (b+3)).toNat_lt
          have := (w.mem (b+4)).toNat_lt; have := (w.mem (b+5)).toNat_lt
          have := (w.mem (b+6)).toNat_lt; have := (w.mem (b+7)).toNat_lt
          omega
        omega
      -- the fresh block's header
      have rcn : rcOf M w.top = 1 := by
        simp only [M, rcOf]
        rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
        rw [rd64_congr (wr64 (wr64 (wr64 w.mem w.top 1) (w.top + 8) (lenOf w.mem b))
            (w.top + 16) cap') _ w.top (fun k hk => by
              rw [dropRc_other _ _ _ (by omega), copy_out _ _ _ _ _ (by omega)])]
        rw [rd64_frame _ _ _ _ (by omega), rd64_frame _ _ _ _ (by omega), rd64_wr64]
      have lenn : lenOf M w.top = lenOf w.mem b + 1 := by
        simp only [M, lenOf]; rw [rd64_wr64]; simp only [lenOf, capOf] at *; omega
      have capn : capOf M w.top = cap' := by
        simp only [M, capOf]
        rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
        rw [rd64_congr (wr64 (wr64 (wr64 w.mem w.top 1) (w.top + 8) (lenOf w.mem b))
            (w.top + 16) cap') _ (w.top + 16) (fun k hk => by
              rw [dropRc_other _ _ _ (by omega), copy_out _ _ _ _ _ (by omega)])]
        rw [rd64_wr64]; omega
      have hcount := fun c => count_set w.refs i w.top c hi
      rw [hbdef] at hcount
      show Inv { mem := M, top := w.top + 32 + cap', refs := w.refs.set i w.top }
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · intro c hc himm
        have hcs := hcount c
        rcases mem_set _ _ _ _ hc with e | hc'
        · subst e
          have := count_zero _ _ hnin
          simp only [show ¬ b = w.top by omega, ite_false, ite_true] at hcs
          rw [rcn]; omega
        · by_cases e : c = b
          · subst e
            simp only [ite_true, show ¬ w.top = c by omega, ite_false] at hcs
            have hpos := count_pos_of_mem _ _ hc
            by_cases hm : rcOf w.mem c ≥ immortal ∨ rcOf w.mem c = 1
            · rcases hm with hm | hm
              · exfalso
                have : rcOf M c = rcOf w.mem c := by
                  simp only [M, rcOf]
                  rw [rd64_frame _ _ _ _ (by omega), rd64_upd _ _ _ _ (by omega)]
                  have hrc2 : rcOf (copy (wr64 (wr64 (wr64 w.mem w.top 1) (w.top + 8)
                      (lenOf w.mem c)) (w.top + 16) cap') (w.top + 32) (c + 32) (lenOf w.mem c)) c
                      = rcOf w.mem c := by
                    simp only [rcOf]; apply rd64_congr; intro k hk
                    rw [copy_out _ _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega),
                      wr64_other _ _ _ _ (by omega), wr64_other _ _ _ _ (by omega)]
                  rw [dropRc_self _ _ (by rw [hrc2]; exact Or.inl hm)]
                  simpa [rcOf] using hrc2
                omega
              · have := hI.rc c hb (by simp only [immortal]; omega); omega
            · rw [rcb hm]
              have := hI.rc c hb (by omega); omega
          · simp only [show ¬ b = c from fun e' => e e'.symm, show ¬ w.top = c by
              intro e'; subst e'; exact hnin hc', ite_false] at hcs
            rw [rcc c hc' e] at himm ⊢
            have := hI.rc c hc' himm; omega
      · intro c hc
        rcases mem_set _ _ _ _ hc with e | hc'
        · subst e; rw [lenn, capn]; omega
        · rw [len' c hc', cap'' c hc']; exact hI.fits c hc'
      · intro c hc
        rcases mem_set _ _ _ _ hc with e | hc'
        · subst e; rw [capn]; omega
        · rw [cap'' c hc']; exact hI.small c hc'
      · intro c hc
        rcases mem_set _ _ _ _ hc with e | hc'
        · subst e; rw [capn]; omega
        · rw [cap'' c hc']; have := hlow c hc'; omega
      · intro c hc d hd ne
        rcases mem_set _ _ _ _ hc with e | hc' <;> rcases mem_set _ _ _ _ hd with e' | hd'
        · subst e; subst e'; exact absurd rfl ne
        · subst e; rw [capn, cap'' d hd']; have := hlow d hd'; omega
        · subst e'; rw [capn, cap'' c hc']; have := hlow c hc'; omega
        · rw [cap'' c hc', cap'' d hd']; exact hI.disj c hc' d hd' ne



/-- `share()` of reference `i`: a new reference to the same block, `rc + 1` unless the
block is immortal (`Clever/Flow/Heap.lean`, `shareFunc`). -/
def World.share (w : World) (i : Nat) : World :=
  let b := w.refs.getD i 0
  { w with mem := if rcOf w.mem b ≥ immortal then w.mem else wr64 w.mem b (rcOf w.mem b + 1),
           refs := w.refs ++ [b] }

/-- `drop` of reference `i` (`dropFunc`): nothing for an immortal block; the last reference
frees the block (the model never reuses it); else `rc - 1`. -/
def World.drop (w : World) (i : Nat) : World :=
  { w with mem := dropRc w.mem (w.refs.getD i 0), refs := w.refs.eraseIdx i }

theorem rcfield_frame (w : World) (hI : Inv w) (b : Nat) (hb : b ∈ w.refs) (val : Nat) :
    ∀ c ∈ w.refs, ∀ o, o + 8 ≤ 32 → (c ≠ b ∨ o = 8 ∨ o = 16) →
      rd64 (wr64 w.mem b val) (c + o) = rd64 w.mem (c + o) := by
  intro c hc o ho hor
  by_cases e : c = b
  · subst e; rcases hor with hor | hor
    · exact absurd rfl hor
    · rw [rd64_frame _ _ _ _ (by omega)]
  · have := hI.disj _ hc _ hb e
    rw [rd64_frame _ _ _ _ (by simp only [capOf] at this; omega)]

theorem absAt_rcwrite (w : World) (hI : Inv w) (b c : Nat) (hb : b ∈ w.refs) (hc : c ∈ w.refs)
    (val : Nat) : absAt (wr64 w.mem b val) c = absAt w.mem c := by
  apply absAt_same
  · have := rcfield_frame w hI b hb val c hc 8 (by omega)
      (by by_cases e : c = b <;> simp [e])
    simpa [lenOf] using this
  · intro k hk
    have hf := hI.fits c hc
    by_cases e : c = b
    · subst e; rw [wr64_other _ _ _ _ (by omega)]
    · have := hI.disj _ hc _ hb e
      simp only [lenOf, capOf] at *
      rw [wr64_other _ _ _ _ (by omega)]

/-- The shared reference denotes what `i` denotes, and nothing else changes. -/
theorem share_abs (w : World) (i j : Nat) (hI : Inv w) (hi : i < w.refs.length)
    (hj : j < w.refs.length) :
    (w.share i).abs w.refs.length = w.abs i ∧ (w.share i).abs j = w.abs j := by
  have hb := getD_mem w.refs i hi
  have hc := getD_mem w.refs j hj
  simp only [World.share, World.abs]
  have e1 : (w.refs ++ [w.refs.getD i 0]).getD w.refs.length 0 = w.refs.getD i 0 := by
    simp [List.getD_eq_getElem?_getD]
  have e2 : (w.refs ++ [w.refs.getD i 0]).getD j 0 = w.refs.getD j 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  rw [e1, e2]
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨absAt_rcwrite w hI _ _ hb hb _, absAt_rcwrite w hI _ _ hb hc _⟩

/-- Dropping reference `i` changes no other reference's value. -/
theorem drop_abs (w : World) (i j : Nat) (hI : Inv w) (hi : i < w.refs.length)
    (hj : j < w.refs.length) :
    absAt (w.drop i).mem (w.refs.getD j 0) = w.abs j := by
  have hb := getD_mem w.refs i hi
  have hc := getD_mem w.refs j hj
  simp only [World.drop, World.abs]
  by_cases h : rcOf w.mem (w.refs.getD i 0) ≥ immortal ∨ rcOf w.mem (w.refs.getD i 0) = 1
  · rw [dropRc_self _ _ h]
  · rw [dropRc_eq _ _ h]; exact absAt_rcwrite w hI _ _ hb hc _

/-- `len` and `b[k]` read what the reference denotes (the model's `size` and `get`). -/
theorem len_refines (w : World) (i : Nat) : lenOf w.mem (w.refs.getD i 0) = (w.abs i).size := by
  simp [World.abs, absAt]

theorem get_refines (w : World) (i k : Nat) (hk : k < lenOf w.mem (w.refs.getD i 0)) :
    w.mem (w.refs.getD i 0 + 32 + k) = (w.abs i)[k]'(by simpa [World.abs, absAt] using hk) := by
  simp [World.abs, absAt]

/-- Fractional permissions model reference counts: the token of a reference to a mortal
block is full exactly when the reference is the only one. -/
theorem tok_full_iff (w : World) (hI : Inv w) (i : Nat) (hi : i < w.refs.length)
    (hm : rcOf w.mem (w.refs.getD i 0) < immortal) :
    (w.tok i).full ↔ count (w.refs.getD i 0) w.refs = 1 := by
  have := hI.rc _ (getD_mem w.refs i hi) hm
  simp only [World.tok, tokAt, Perm.full]
  omega



theorem count_append (l : List Nat) (b c : Nat) :
    count c (l ++ [b]) = count c l + (if b = c then 1 else 0) := by
  induction l with
  | nil =>
    simp only [List.nil_append, count_cons]
    have : count c [] = 0 := rfl
    rw [this]; omega
  | cons x l ih => simp only [List.cons_append, count_cons, ih]; omega

/-- `share` keeps the invariant (as long as the count stays below the immortal mark, which
a program cannot reach: each reference occupies at least 8 bytes of memory). -/
theorem share_inv (w : World) (i : Nat) (hI : Inv w) (hi : i < w.refs.length)
    (hlim : rcOf w.mem (w.refs.getD i 0) + 1 < immortal) : Inv (w.share i) := by
  have hb := getD_mem w.refs i hi
  generalize hbdef : w.refs.getD i 0 = b at *
  simp only [World.share, hbdef]
  have hmem : ∀ c, c ∈ w.refs ++ [b] ↔ c ∈ w.refs := by
    intro c; simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | h); exact h; subst h; exact hb
    · intro h; exact Or.inl h
  split
  · rename_i himm; omega
  · rename_i himm
    have hf := rcfield_frame w hI b hb (rcOf w.mem b + 1)
    have cap' : ∀ c ∈ w.refs, capOf (wr64 w.mem b (rcOf w.mem b + 1)) c = capOf w.mem c :=
      fun c hc => by
        have := hf c hc 16 (by omega) (by by_cases e : c = b <;> simp [e]); simpa [capOf] using this
    have len' : ∀ c ∈ w.refs, lenOf (wr64 w.mem b (rcOf w.mem b + 1)) c = lenOf w.mem c :=
      fun c hc => by
        have := hf c hc 8 (by omega) (by by_cases e : c = b <;> simp [e]); simpa [lenOf] using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro c hc hm
      rw [hmem] at hc
      rw [count_append]
      by_cases e : c = b
      · subst e
        simp only [rcOf] at *
        rw [rd64_wr64] at hm ⊢
        have := hI.rc c hb (by simp only [rcOf]; omega)
        simp only [rcOf, ite_true] at this ⊢
        simp only [immortal] at *
        omega
      · have := hf c hc 0 (by omega) (Or.inl e)
        simp only [rcOf, Nat.add_zero] at this hm ⊢
        rw [this] at hm ⊢
        have := hI.rc c hc (by simp only [rcOf]; exact hm)
        simp only [rcOf] at this
        simp [show ¬ b = c from fun e' => e e'.symm, this]
    · intro c hc; rw [hmem] at hc; rw [cap' c hc, len' c hc]; exact hI.fits c hc
    · intro c hc; rw [hmem] at hc; rw [cap' c hc]; exact hI.small c hc
    · intro c hc; rw [hmem] at hc; rw [cap' c hc]; exact hI.below c hc
    · intro c hc d hd ne; rw [hmem] at hc hd; rw [cap' c hc, cap' d hd]; exact hI.disj c hc d hd ne



theorem count_eraseIdx (l : List Nat) (i c : Nat) (hi : i < l.length) :
    count c (l.eraseIdx i) + (if l[i] = c then 1 else 0) = count c l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simp only [List.eraseIdx_cons_zero, count_cons, List.getElem_cons_zero]; omega
    | succ i =>
      simp only [List.eraseIdx_cons_succ, count_cons, List.getElem_cons_succ]
      have := ih i (by simp at hi; omega); omega

/-- `drop` keeps the invariant. -/
theorem drop_inv (w : World) (i : Nat) (hI : Inv w) (hi : i < w.refs.length) :
    Inv (w.drop i) := by
  have hb := getD_mem w.refs i hi
  have hcount := fun c => count_eraseIdx w.refs i c hi
  rw [← getD_eq _ _ hi] at hcount
  generalize hbdef : w.refs.getD i 0 = b at *
  simp only [World.drop, hbdef]
  have hmem : ∀ c, c ∈ w.refs.eraseIdx i → c ∈ w.refs := fun c h => List.mem_of_mem_eraseIdx h
  by_cases h : rcOf w.mem b ≥ immortal ∨ rcOf w.mem b = 1
  · rw [dropRc_self _ _ h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro c hc hm
      have hc' := hmem c hc
      have hcs := hcount c
      by_cases e : c = b
      · subst e
        rcases h with h | h
        · omega
        · have := hI.rc c hc' (by simp only [immortal]; omega)
          have := count_pos_of_mem _ _ hc
          simp at hcs; omega
      · have := hI.rc c hc' hm
        simp [show ¬ b = c from fun e' => e e'.symm] at hcs; omega
    · intro c hc; exact hI.fits c (hmem c hc)
    · intro c hc; exact hI.small c (hmem c hc)
    · intro c hc; exact hI.below c (hmem c hc)
    · intro c hc d hd ne; exact hI.disj c (hmem c hc) d (hmem d hd) ne
  · rw [dropRc_eq _ _ h]
    have hf := rcfield_frame w hI b hb (rcOf w.mem b - 1)
    have cap' : ∀ c ∈ w.refs, capOf (wr64 w.mem b (rcOf w.mem b - 1)) c = capOf w.mem c :=
      fun c hc => by
        have := hf c hc 16 (by omega) (by by_cases e : c = b <;> simp [e]); simpa [capOf] using this
    have len' : ∀ c ∈ w.refs, lenOf (wr64 w.mem b (rcOf w.mem b - 1)) c = lenOf w.mem c :=
      fun c hc => by
        have := hf c hc 8 (by omega) (by by_cases e : c = b <;> simp [e]); simpa [lenOf] using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro c hc hm
      have hc' := hmem c hc
      have hcs := hcount c
      by_cases e : c = b
      · subst e
        simp only [rcOf] at *
        rw [rd64_wr64] at hm ⊢
        have := hI.rc c hc' (by simp only [rcOf, immortal] at *; omega)
        simp only [rcOf, ite_true] at this hcs
        simp only [immortal] at *
        omega
      · have := hf c hc' 0 (by omega) (Or.inl e)
        simp only [rcOf, Nat.add_zero] at this hm ⊢
        rw [this] at hm ⊢
        have := hI.rc c hc' (by simp only [rcOf]; exact hm)
        simp only [rcOf] at this
        simp [show ¬ b = c from fun e' => e e'.symm] at hcs; omega
    · intro c hc; have := hmem c hc; rw [cap' c this, len' c this]; exact hI.fits c this
    · intro c hc; have := hmem c hc; rw [cap' c this]; exact hI.small c this
    · intro c hc; have := hmem c hc; rw [cap' c this]; exact hI.below c this
    · intro c hc d hd ne
      have := hmem c hc; have := hmem d hd
      rw [cap' c (hmem c hc), cap' d (hmem d hd)]; exact hI.disj c (hmem c hc) d (hmem d hd) ne


end Clever.LeanModel.Mem
