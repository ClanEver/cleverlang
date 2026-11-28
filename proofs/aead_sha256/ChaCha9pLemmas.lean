import ChaCha2s
import Poly1305
import ChaChaXor

/-!
# Lemmas for `chacha9p` (nine ChaCha20 blocks interleaved with Poly1305)

`qr2` is two `qr`s; `PF` is `polyFull`'s block step (`polyFull_eq`, `poly_inner`); `xs9`/`ys9`/`zs9`/`ps9`
project the 51-component loop state; `put4b_bind`, `step_vs`, `chain4` describe the eight transposing
stores through `asub`/`vsplice`; `zbyte` the bytes of the scalar block's 64-bit stores.
-/

namespace ChaChaPoly
namespace CC
open Rfc8439 Bytes
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

theorem qr2_p0 (a b c d e f g h : V4) : (qr2 a b c d e f g h).1 = (qr a b c d).1 := rfl
theorem qr2_p1 (a b c d e f g h : V4) : (qr2 a b c d e f g h).2.1 = (qr a b c d).2.1 := rfl
theorem qr2_p2 (a b c d e f g h : V4) : (qr2 a b c d e f g h).2.2.1 = (qr a b c d).2.2.1 := rfl
theorem qr2_p3 (a b c d e f g h : V4) : (qr2 a b c d e f g h).2.2.2.1 = (qr a b c d).2.2.2 := rfl
theorem qr2_p4 (a b c d e f g h : V4) : (qr2 a b c d e f g h).2.2.2.2.1 = (qr e f g h).1 := rfl
theorem qr2_p5 (a b c d e f g h : V4) : (qr2 a b c d e f g h).2.2.2.2.2.1 = (qr e f g h).2.1 := rfl
theorem qr2_p6 (a b c d e f g h : V4) : (qr2 a b c d e f g h).2.2.2.2.2.2.1 = (qr e f g h).2.2.1 := rfl
theorem qr2_p7 (a b c d e f g h : V4) : (qr2 a b c d e f g h).2.2.2.2.2.2.2 = (qr e f g h).2.2.2 := rfl

theorem loopNat_except_pure {ε β : Type} (F : Nat → β → β) : ∀ (n i : Nat) (b : β),
    loopNat (m := Except ε) i n b (fun j s => pure (ForInStep.yield (F j s))) = .ok (foldNat i n b F)
  | 0, i, b => rfl
  | n + 1, i, b => loopNat_except_pure F n (i + 1) (F i b)

theorem foldNat_congr {β : Type} (F G : Nat → β → β) : ∀ (n i : Nat) (b : β),
    (∀ j s, i ≤ j → j < i + n → F j s = G j s) → foldNat i n b F = foldNat i n b G
  | 0, i, b, _ => rfl
  | n + 1, i, b, h => by
    rw [foldNat_succ, foldNat_succ, h i b (by omega) (by omega)]
    exact foldNat_congr F G n (i + 1) (G i b) (fun j s h1 h2 => h j s (by omega) (by omega))

/-- The Poly1305 block step of `polyFull` on block `j` of `cb`. -/
def PF (cb : Vector UInt8 576) (r0 r1 s1 : UInt64) (j : Nat) (s : UInt64 × UInt64 × UInt64) : UInt64 × UInt64 × UInt64 :=
  polyBlock s.1 s.2.1 s.2.2 r0 r1 s1 (loadLe64 (toVec 16 (asub cb.toArray (j * 16) 16)).toArray 0)
    (loadLe64 (toVec 16 (asub cb.toArray (j * 16) 16)).toArray 8)

theorem polyFull_eq (cb : Vector UInt8 576) (h0 h1 h2 r0 r1 s1 : UInt64) :
    polyFull h0 h1 h2 r0 r1 s1 cb.toArray = foldNat 0 36 (h0, h1, h2) (PF cb r0 r1 s1) := by
  unfold polyFull
  simp only [Id.run, forIn_r64', Range64.forIn_eq, UInt64.toNat_zero, Nat.sub_zero, Vector.size_toArray,
    loopNat_yield, P1305.prod3_eta]
  rw [show (UInt64.ofNat (576 / 16)).toNat = 36 from rfl]
  apply foldNat_congr
  intro j s _ hj
  rw [P1305.ofNat_toNat64 j (by omega)]; rfl

theorem load_blk (m : Array UInt8) (N d : Nat) (hd : d = 0 ∨ d = 8) :
    loadLe64 (toVec 16 (asub m (N * 16) 16)).toArray d = loadLe64 m (16 * N + d) := by
  apply UInt64.toNat_inj.mp
  rw [loadLe64_toNat, loadLe64_toNat]
  apply leN_congr
  intro k hk
  rw [getD_toVec_asub _ _ _ _ (by omega)]; congr 1; omega

theorem off_toNat (j i : Nat) (hj : j < 10) (hi : i < 3) :
    (48 * UInt64.ofNat j + 16 * UInt64.ofNat i).toNat = 16 * (3 * j + i) + 0 ∧
    (48 * UInt64.ofNat j + 16 * UInt64.ofNat i + 8).toNat = 16 * (3 * j + i) + 8 := by
  have e1 : (UInt64.ofNat j).toNat = j := P1305.ofNat_toNat64 j (by omega)
  have e2 : (UInt64.ofNat i).toNat = i := P1305.ofNat_toNat64 i (by omega)
  have : (48 * UInt64.ofNat j + 16 * UInt64.ofNat i).toNat = 48 * j + 16 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, e1, e2]; simp only [UInt64.reduceToNat]; omega
  refine ⟨by omega, ?_⟩
  rw [UInt64.toNat_add, this]; simp only [UInt64.reduceToNat]; omega

theorem poly_inner (cb : Vector UInt8 576) (r0 r1 s1 : UInt64) (j : Nat) (hj : j < 10) (acc : UInt64 × UInt64 × UInt64) :
    foldNat 0 3 acc (fun i b =>
      ((polyBlock b.1 b.2.1 b.2.2 r0 r1 s1 (loadLe64 cb.toArray (48 * UInt64.ofNat j + 16 * UInt64.ofNat i).toNat)
          (loadLe64 cb.toArray (48 * UInt64.ofNat j + 16 * UInt64.ofNat i + 8).toNat)).1,
       (polyBlock b.1 b.2.1 b.2.2 r0 r1 s1 (loadLe64 cb.toArray (48 * UInt64.ofNat j + 16 * UInt64.ofNat i).toNat)
          (loadLe64 cb.toArray (48 * UInt64.ofNat j + 16 * UInt64.ofNat i + 8).toNat)).2.1,
       (polyBlock b.1 b.2.1 b.2.2 r0 r1 s1 (loadLe64 cb.toArray (48 * UInt64.ofNat j + 16 * UInt64.ofNat i).toNat)
          (loadLe64 cb.toArray (48 * UInt64.ofNat j + 16 * UInt64.ofNat i + 8).toNat)).2.2)) =
    foldNat (3 * j) 3 acc (PF cb r0 r1 s1) := by
  rw [foldNat_congr _ (fun i b => PF cb r0 r1 s1 (3 * j + i) b) 3 0 acc]
  · simp only [foldNat_succ, foldNat_zero, Nat.add_zero, Nat.zero_add]
  · intro i b _ hi
    obtain ⟨o1, o2⟩ := off_toNat j i hj (by omega)
    rw [o1, o2, PF, load_blk _ _ 0 (Or.inl rfl), load_blk _ _ 8 (Or.inr rfl)]


def xs9 {α β γ : Type} (s : α × β × γ × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
    UInt32 × UInt32 × UInt32 × UInt32) : T16 := (s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
def ys9 {α β γ : Type} (s : α × β × γ × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
    UInt32 × UInt32 × UInt32 × UInt32) : T16 := (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
def zs9 {α β γ : Type} (s : α × β × γ × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
    UInt32 × UInt32 × UInt32 × UInt32) : State := #v[s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
def ps9 {α β γ : Type} (s : α × β × γ × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 ×
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
    UInt32 × UInt32 × UInt32 × UInt32) : α × β × γ := (s.1, s.2.1, s.2.2.1)

theorem lanesY (ctr : UInt32) (l : Nat) (hl : l < 4) :
    idxU (Vector.zipWith (fun x y => x + y) (Vector.replicate 4 ctr) #v[(4 : UInt32), 5, 6, 7]) l = ctr + 4 + l.toUInt32 := by
  rw [idxU_zipWith _ _ _ _ hl, idxU_replicate _ _ hl, UInt32.add_assoc]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem lanesX (ctr : UInt32) (l : Nat) (hl : l < 4) :
    idxU (Vector.zipWith (fun x y => x + y) (Vector.replicate 4 ctr) #v[(0 : UInt32), 1, 2, 3]) l = ctr + l.toUInt32 := by
  rw [idxU_zipWith _ _ _ _ hl, idxU_replicate _ _ hl]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem ex9 {α β : Type} (E : Except Trap (α × β × β)) (T : α) (R : β → Prop)
    (h : ∃ x, E = .ok x ∧ x.1 = T ∧ x.2.1 = x.2.2 ∧ R x.2.1) : ∃ o', E = .ok (T, o', o') ∧ R o' := by
  obtain ⟨⟨a, b, c⟩, h1, h2, h3, h4⟩ := h
  simp only at h2 h3 h4
  subst h2 h3
  exact ⟨b, h1, h4⟩

theorem getD_vsplice {n : Nat} (cur : Vector UInt8 n) (off : Nat) (v : Array UInt8) (k : Nat) :
    (vsplice cur off v).toArray.getD k 0 =
      if k < n ∧ off ≤ k ∧ k < off + v.size then v.getD (k - off) 0 else cur.toArray.getD k 0 := by
  simp only [vsplice, Array.getD_eq_getD_getElem?, Vector.toArray_ofFn, Array.getElem?_ofFn]
  by_cases hk : k < n
  · simp only [hk, dite_true, Option.getD_some, true_and]
    split
    · rfl
    · simp [hk]
  · simp [hk]

theorem put4b_eq (o cb inp : Vector UInt8 256) (g : UInt64) (G : Nat) (hg : g.toNat = G) (hG : G < 4) (a b c d : V4) :
    put4b o cb inp g a b c d = (put4 o inp g a b c d >>= fun o' => put4 cb inp g a b c d >>= fun cb' => pure (o', cb')) := by
  obtain ⟨m1, e1, a2, e2, a3, e3, a4, e4⟩ := off_facts g G hg hG
  unfold put4b put4
  simp only [m1, a2, a3, a4, e1, e2, e3, e4, except_ok_bind, chkRange, Vector.size_toArray]
  repeat rw [if_pos (by omega)]
  simp only [except_ok_bind, except_pure_ok]

theorem put4b_bind {β : Type} (o cb inp : Vector UInt8 256) (g : UInt64) (G : Nat) (hg : g.toNat = G) (hG : G < 4)
    (a b c d : V4) (κ : Vector UInt8 256 × Vector UInt8 256 → Except Trap β) (Q : β → Prop)
    (h : ∀ o' cb' : Vector UInt8 256,
      (∀ k, k < 256 → o'.toArray.getD k 0 = if (k % 64) / 16 = G then
        bt (idxU (sel4 a b c d ((k % 16) / 4)) (k / 64)) (k % 4) ^^^ inp.toArray.getD k 0 else o.toArray.getD k 0) →
      (∀ k, k < 256 → cb'.toArray.getD k 0 = if (k % 64) / 16 = G then
        bt (idxU (sel4 a b c d ((k % 16) / 4)) (k / 64)) (k % 4) ^^^ inp.toArray.getD k 0 else cb.toArray.getD k 0) →
      ∃ x, κ (o', cb') = .ok x ∧ Q x) :
    ∃ x, (put4b o cb inp g a b c d >>= κ) = .ok x ∧ Q x := by
  obtain ⟨o', e1, h1⟩ := put4_spec o inp g G hg hG a b c d
  obtain ⟨cb', e2, h2⟩ := put4_spec cb inp g G hg hG a b c d
  rw [put4b_eq o cb inp g G hg hG, e1]
  simp only [except_ok_bind]
  rw [e2]
  simp only [except_ok_bind, except_pure_ok]
  exact h o' cb' h1 h2

theorem step_vs (o inpv : Vector UInt8 576) (base : Nat) (hb : base = 0 ∨ base = 256) (o1 : Vector UInt8 256) (G : Nat)
    (a b c d : V4)
    (ho1 : ∀ k, k < 256 → o1.toArray.getD k 0 = if (k % 64) / 16 = G then
        bt (idxU (sel4 a b c d ((k % 16) / 4)) (k / 64)) (k % 4) ^^^
          (toVec 256 (asub inpv.toArray base 256)).toArray.getD k 0
        else (toVec 256 (asub o.toArray base 256)).toArray.getD k 0) :
    ∀ k, k < 576 → (vsplice o base o1.toArray).toArray.getD k 0 =
      if base ≤ k ∧ k < base + 256 ∧ ((k - base) % 64) / 16 = G then
        bt (idxU (sel4 a b c d (((k - base) % 16) / 4)) ((k - base) / 64)) ((k - base) % 4) ^^^ inpv.toArray.getD k 0
      else o.toArray.getD k 0 := by
  intro k hk
  rw [getD_vsplice]
  simp only [Vector.size_toArray]
  by_cases h1 : base ≤ k ∧ k < base + 256
  · rw [if_pos ⟨hk, h1.1, h1.2⟩, ho1 _ (by omega), getD_toVec_asub _ _ _ _ (by omega),
      getD_toVec_asub _ _ _ _ (by omega), show base + (k - base) = k by omega]
    by_cases h2 : (k - base) % 64 / 16 = G
    · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]
    · rw [if_neg h2, if_neg (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

theorem chain4 (O0 O1 O2 O3 O4 inpv : Vector UInt8 576) (base : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : V4)
    (h1 : ∀ k, k < 576 → O1.toArray.getD k 0 = if base ≤ k ∧ k < base + 256 ∧ ((k - base) % 64) / 16 = 0 then
        bt (idxU (sel4 a0 a1 a2 a3 (((k - base) % 16) / 4)) ((k - base) / 64)) ((k - base) % 4) ^^^ inpv.toArray.getD k 0
      else O0.toArray.getD k 0)
    (h2 : ∀ k, k < 576 → O2.toArray.getD k 0 = if base ≤ k ∧ k < base + 256 ∧ ((k - base) % 64) / 16 = 1 then
        bt (idxU (sel4 a4 a5 a6 a7 (((k - base) % 16) / 4)) ((k - base) / 64)) ((k - base) % 4) ^^^ inpv.toArray.getD k 0
      else O1.toArray.getD k 0)
    (h3 : ∀ k, k < 576 → O3.toArray.getD k 0 = if base ≤ k ∧ k < base + 256 ∧ ((k - base) % 64) / 16 = 2 then
        bt (idxU (sel4 a8 a9 a10 a11 (((k - base) % 16) / 4)) ((k - base) / 64)) ((k - base) % 4) ^^^ inpv.toArray.getD k 0
      else O2.toArray.getD k 0)
    (h4 : ∀ k, k < 576 → O4.toArray.getD k 0 = if base ≤ k ∧ k < base + 256 ∧ ((k - base) % 64) / 16 = 3 then
        bt (idxU (sel4 a12 a13 a14 a15 (((k - base) % 16) / 4)) ((k - base) / 64)) ((k - base) % 4) ^^^ inpv.toArray.getD k 0
      else O3.toArray.getD k 0) :
    ∀ k, k < 576 → O4.toArray.getD k 0 = if base ≤ k ∧ k < base + 256 then
        bt (idxU (sel16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 (((k - base) % 64) / 4)) ((k - base) / 64))
          ((k - base) % 4) ^^^ inpv.toArray.getD k 0
      else O0.toArray.getD k 0 := by
  intro k hk
  rw [h4 k hk, h3 k hk, h2 k hk, h1 k hk]
  by_cases hr : base ≤ k ∧ k < base + 256
  · rw [if_pos hr]
    rcases (by omega : (k - base) % 64 / 16 = 0 ∨ (k - base) % 64 / 16 = 1 ∨ (k - base) % 64 / 16 = 2 ∨
      (k - base) % 64 / 16 = 3) with hG | hG | hG | hG <;>
    simp only [hG, hr, true_and, ite_true, ite_false, show (0 : Nat) ≠ 1 from by decide, show (0 : Nat) ≠ 2 from by decide,
      show (0 : Nat) ≠ 3 from by decide, show (1 : Nat) ≠ 2 from by decide, show (1 : Nat) ≠ 3 from by decide,
      show (2 : Nat) ≠ 3 from by decide, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide,
      show (3 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, show (3 : Nat) ≠ 1 from by decide,
      show (3 : Nat) ≠ 2 from by decide, and_false, and_true] <;>
    rcases (by omega : (k - base) % 16 / 4 = 0 ∨ (k - base) % 16 / 4 = 1 ∨ (k - base) % 16 / 4 = 2 ∨
      (k - base) % 16 / 4 = 3) with hm | hm | hm | hm <;>
    rw [show (k - base) % 64 / 4 = 4 * ((k - base) % 64 / 16) + (k - base) % 16 / 4 by omega, hG, hm] <;> rfl
  · repeat rw [if_neg (by omega)]

theorem lohi_toNat (lo hi : UInt32) : (lo.toUInt64 ||| hi.toUInt64 <<< 32).toNat = lo.toNat + hi.toNat * 2^32 := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  have h1 := lo.toNat_lt
  have h2 := hi.toNat_lt
  simp only [UInt64.reduceToNat, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shift _ _ _ h1]

theorem zbyte (a : Array UInt8) (off t : Nat) (ht : t < 8) (lo hi : UInt32) :
    ((loadLe64 a off ^^^ (lo.toUInt64 ||| hi.toUInt64 <<< 32)).toNat / 256 ^ t).toUInt8 =
      a.getD (off + t) 0 ^^^ bt (if t < 4 then lo else hi) (t % 4) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_xor, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt64.toNat_xor, show (256 : Nat) ^ t = 2 ^ (8 * t) by
    rw [Nat.pow_mul], Nat.xor_div_two_pow, Nat.xor_mod_two_pow, loadLe64_toNat, lohi_toNat,
    bt_toNat _ _ (by omega)]
  congr 1
  · simp only [leN, Nat.add_zero]
    have h0 := (a.getD off 0).toNat_lt
    have h1 := (a.getD (off + 1) 0).toNat_lt
    have h2 := (a.getD (off + 1 + 1) 0).toNat_lt
    have h3 := (a.getD (off + 1 + 1 + 1) 0).toNat_lt
    have h4 := (a.getD (off + 1 + 1 + 1 + 1) 0).toNat_lt
    have h5 := (a.getD (off + 1 + 1 + 1 + 1 + 1) 0).toNat_lt
    have h6 := (a.getD (off + 1 + 1 + 1 + 1 + 1 + 1) 0).toNat_lt
    have h7 := (a.getD (off + 1 + 1 + 1 + 1 + 1 + 1 + 1) 0).toNat_lt
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceMul, Nat.reducePow, Nat.add_zero, Nat.div_one] <;>
      generalize (a.getD off 0).toNat = b0 at * <;>
      generalize (a.getD (off + 1) 0).toNat = b1 at * <;>
      generalize (a.getD (off + 2) 0).toNat = b2 at * <;>
      generalize (a.getD (off + 3) 0).toNat = b3 at * <;>
      generalize (a.getD (off + 4) 0).toNat = b4 at * <;>
      generalize (a.getD (off + 5) 0).toNat = b5 at * <;>
      generalize (a.getD (off + 6) 0).toNat = b6 at * <;>
      generalize (a.getD (off + 7) 0).toNat = b7 at * <;> omega
  · have h1 := lo.toNat_lt
    have h2 := hi.toNat_lt
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, ite_true, ite_false, Nat.div_one] <;> omega

theorem fin_pair (A B : Vector UInt8 576) (f : Nat → UInt8) (hA : ∀ k, k < 576 → A.toArray.getD k 0 = f k)
    (hB : ∀ k, k < 576 → B.toArray.getD k 0 = f k) : A = B ∧ ∀ k, k < 576 → A.toArray.getD k 0 = f k := by
  refine ⟨?_, hA⟩
  apply Vector.ext; intro k hk
  have e1 := hA k hk
  have e2 := hB k hk
  rw [vec_getD _ _ hk] at e1 e2
  rw [e1, e2]

theorem u32_add_lit (c : UInt32) (a l : Nat) (ha : a < 2^32) : c + (a + l).toUInt32 = c + a.toUInt32 + l.toUInt32 := by
  rw [UInt32.add_assoc]; congr 1
  apply UInt32.toNat_inj.mp
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat', UInt32.toNat_add]
  omega

theorem off16 (i : Nat) (hi : i < 36) : (16 * UInt64.ofNat i).toNat = 16 * i + 0 ∧ (16 * UInt64.ofNat i + 8).toNat = 16 * i + 8 := by
  have e : (UInt64.ofNat i).toNat = i := P1305.ofNat_toNat64 i (by omega)
  have : (16 * UInt64.ofNat i).toNat = 16 * i := by
    rw [UInt64.toNat_mul, e]; simp only [UInt64.reduceToNat]; omega
  refine ⟨by omega, ?_⟩
  rw [UInt64.toNat_add, this]; simp only [UInt64.reduceToNat]; omega

end CC
end ChaChaPoly
