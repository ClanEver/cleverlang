import ChaChaDefs

/-!
# ChaCha20 lanes: the vector quarter round of `chacha20poly1305.clvr` is RFC 8439's, lane by lane

`rot8` (a byte shuffle) rotates every lane left by 8; `qr`/`qr2` compute RFC 8439 quarter rounds in
each of their four lanes; `qrs2` is two scalar quarter rounds. `ib` is `innerBlock` written as
eight quarter rounds on sixteen words. Also: loop lemmas for `loopNat` with an invariant.
-/

namespace ChaChaPoly
namespace CC
open Rfc8439
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem rotl8_toNat (x : UInt32) : (Rfc8439.rotl x 8).toNat = (x.toNat % 2^24) * 256 + x.toNat / 2^24 := by
  have hx := x.toNat_lt
  have hor : ∀ (x y k : Nat), x < 2^k → x ||| y <<< k = x + y * 2^k := by
    intro x y k hx; rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]; omega
  simp only [Rfc8439.rotl, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight]
  have e1 : (8 : UInt32).toNat % 32 = 8 := rfl
  have e2 : (32 - 8 : UInt32).toNat % 32 = 24 := rfl
  rw [e1, e2, Nat.or_comm, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show x.toNat * 2^8 % 2^32 = (x.toNat % 2^24) * 2^8 by omega, ← Nat.shiftLeft_eq, hor _ _ _ (by omega)]
  omega

def rot8N (I : Nat) : Vector UInt32 4 :=
  let J := clvImage 8 [(UInt8.ofNat (I >>> 24)).toNat, (UInt8.ofNat (I >>> 0)).toNat, (UInt8.ofNat (I >>> 8)).toNat, (UInt8.ofNat (I >>> 16)).toNat, (UInt8.ofNat (I >>> 56)).toNat, (UInt8.ofNat (I >>> 32)).toNat, (UInt8.ofNat (I >>> 40)).toNat, (UInt8.ofNat (I >>> 48)).toNat, (UInt8.ofNat (I >>> 88)).toNat, (UInt8.ofNat (I >>> 64)).toNat, (UInt8.ofNat (I >>> 72)).toNat, (UInt8.ofNat (I >>> 80)).toNat, (UInt8.ofNat (I >>> 120)).toNat, (UInt8.ofNat (I >>> 96)).toNat, (UInt8.ofNat (I >>> 104)).toNat, (UInt8.ofNat (I >>> 112)).toNat]
  #v[UInt32.ofNat (J >>> 0), UInt32.ofNat (J >>> 32), UInt32.ofNat (J >>> 64), UInt32.ofNat (J >>> 96)]

theorem rot8_unfold (a b c d : UInt32) : rot8 #v[a, b, c, d] =
    rot8N (a.toNat + (b.toNat + (c.toNat + (d.toNat + 0 <<< 32) <<< 32) <<< 32) <<< 32) := rfl

theorem img8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Nat) (h0 : c0 < 256) (h1 : c1 < 256) (h2 : c2 < 256) (h3 : c3 < 256) (h4 : c4 < 256) (h5 : c5 < 256) (h6 : c6 < 256) (h7 : c7 < 256) (h8 : c8 < 256) (h9 : c9 < 256) (h10 : c10 < 256) (h11 : c11 < 256) (h12 : c12 < 256) (h13 : c13 < 256) (h14 : c14 < 256) (h15 : c15 < 256) :
    (clvImage 8 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] >>> 0) % 2^32 = c0 + c1 * 256 + c2 * 65536 + c3 * 16777216 ∧
    (clvImage 8 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] >>> 32) % 2^32 = c4 + c5 * 256 + c6 * 65536 + c7 * 16777216 ∧
    (clvImage 8 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] >>> 64) % 2^32 = c8 + c9 * 256 + c10 * 65536 + c11 * 16777216 ∧
    (clvImage 8 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] >>> 96) % 2^32 = c12 + c13 * 256 + c14 * 65536 + c15 * 16777216 := by
  delta clvImage
  simp only [List.foldr, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.zero_mul, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem vec4_ext {α : Type} {a b c d e f g h : α} (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    #v[a, b, c, d] = #v[e, f, g, h] := by subst h1 h2 h3 h4; rfl

theorem rot8_eq (a b c d : UInt32) : rot8 #v[a, b, c, d] =
    #v[Rfc8439.rotl a 8, Rfc8439.rotl b 8, Rfc8439.rotl c 8, Rfc8439.rotl d 8] := by
  rw [rot8_unfold]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have hI : a.toNat + (b.toNat + (c.toNat + (d.toNat + 0 <<< 32) <<< 32) <<< 32) <<< 32 =
      a.toNat + 2^32 * b.toNat + 2^64 * c.toNat + 2^96 * d.toNat := by
    simp only [Nat.shiftLeft_eq]; omega
  rw [hI]
  generalize a.toNat + 2^32 * b.toNat + 2^64 * c.toNat + 2^96 * d.toNat = I at *
  unfold rot8N
  obtain ⟨e0, e1, e2, e3⟩ := img8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  apply vec4_ext <;> apply UInt32.toNat_inj.mp <;> rw [rotl8_toNat, UInt32.toNat_ofNat']
  · rw [e0]; simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
  · rw [e1]; simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
  · rw [e2]; simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
  · rw [e3]; simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega

theorem vec4_eta {α : Type} (v : Vector α 4) : v = #v[v[0], v[1], v[2], v[3]] := by
  apply Vector.ext; intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem rot8_lane (v : Vector UInt32 4) (l : Nat) (hl : l < 4) : idxU (rot8 v) l = rotl (idxU v l) 8 := by
  rw [vec4_eta v, rot8_eq]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem idxU_zipWith {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] {n : Nat} (f : α → β → γ)
    (a : Vector α n) (b : Vector β n) (l : Nat) (hl : l < n) :
    idxU (Vector.zipWith f a b) l = f (idxU a l) (idxU b l) := by
  simp [idxU, hl, Vector.getElem_zipWith]

theorem idxU_map {α β : Type} [Inhabited α] [Inhabited β] {n : Nat} (f : α → β)
    (a : Vector α n) (l : Nat) (hl : l < n) : idxU (Vector.map f a) l = f (idxU a l) := by
  simp [idxU, hl]

theorem rotl_16 (x : UInt32) : rotl x 16 = x <<< 16 ||| x >>> 16 := rfl
theorem rotl_12 (x : UInt32) : rotl x 12 = x <<< 12 ||| x >>> 20 := rfl
theorem rotl_7 (x : UInt32) : rotl x 7 = x <<< 7 ||| x >>> 25 := rfl
theorem urotl_16 (x : UInt32) : U32.rotl x 16 = rotl x 16 := rfl
theorem urotl_12 (x : UInt32) : U32.rotl x 12 = rotl x 12 := rfl
theorem urotl_8 (x : UInt32) : U32.rotl x 8 = rotl x 8 := rfl
theorem urotl_7 (x : UInt32) : U32.rotl x 7 = rotl x 7 := rfl

/-- The four lanes of a quarter round as a 4-tuple. -/
def lanes4 (p : Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4) (l : Nat) :
    UInt32 × UInt32 × UInt32 × UInt32 :=
  (idxU p.1 l, idxU p.2.1 l, idxU p.2.2.1 l, idxU p.2.2.2 l)

theorem qr_lane (a b c d : Vector UInt32 4) (l : Nat) (hl : l < 4) :
    lanes4 (qr a b c d) l = quarterRound (idxU a l) (idxU b l) (idxU c l) (idxU d l) := by
  simp only [lanes4, qr, quarterRound, idxU_zipWith _ _ _ _ hl, idxU_map _ _ _ hl, rot8_lane _ _ hl,
    rotl_16, rotl_12, rotl_7]

theorem qr_lane_of {a b c d a' b' c' d' : Vector UInt32 4} (h : qr a b c d = (a', b', c', d')) (l : Nat) (hl : l < 4) :
    quarterRound (idxU a l) (idxU b l) (idxU c l) (idxU d l) = (idxU a' l, idxU b' l, idxU c' l, idxU d' l) := by
  rw [← qr_lane _ _ _ _ _ hl, h]; rfl

theorem qr2_lane_of {a b c d e f g h a' b' c' d' e' f' g' h' : Vector UInt32 4}
    (H : qr2 a b c d e f g h = (a', b', c', d', e', f', g', h')) (l : Nat) (hl : l < 4) :
    quarterRound (idxU a l) (idxU b l) (idxU c l) (idxU d l) = (idxU a' l, idxU b' l, idxU c' l, idxU d' l) ∧
    quarterRound (idxU e l) (idxU f l) (idxU g l) (idxU h l) = (idxU e' l, idxU f' l, idxU g' l, idxU h' l) := by
  have e1 : (idxU a' l, idxU b' l, idxU c' l, idxU d' l, idxU e' l, idxU f' l, idxU g' l, idxU h' l) =
      (idxU (qr2 a b c d e f g h).1 l, idxU (qr2 a b c d e f g h).2.1 l, idxU (qr2 a b c d e f g h).2.2.1 l,
       idxU (qr2 a b c d e f g h).2.2.2.1 l, idxU (qr2 a b c d e f g h).2.2.2.2.1 l,
       idxU (qr2 a b c d e f g h).2.2.2.2.2.1 l, idxU (qr2 a b c d e f g h).2.2.2.2.2.2.1 l,
       idxU (qr2 a b c d e f g h).2.2.2.2.2.2.2 l) := by rw [H]
  simp only [Prod.mk.injEq] at e1
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := e1
  rw [r1, r2, r3, r4, r5, r6, r7, r8]
  refine ⟨?_, ?_⟩ <;> simp only [qr2, quarterRound, idxU_zipWith _ _ _ _ hl, idxU_map _ _ _ hl, rot8_lane _ _ hl,
    rotl_16, rotl_12, rotl_7]

theorem qrs2_of {a b c d e f g h a' b' c' d' e' f' g' h' : UInt32}
    (H : qrs2 a b c d e f g h = (a', b', c', d', e', f', g', h')) :
    quarterRound a b c d = (a', b', c', d') ∧ quarterRound e f g h = (e', f', g', h') := by
  have e := H.symm
  simp only [qrs2, Prod.mk.injEq] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8
  refine ⟨?_, ?_⟩ <;> simp only [quarterRound, urotl_16, urotl_12, urotl_8, urotl_7]

/-- `innerBlock` on sixteen words, as the eight quarter rounds the production code performs. -/
def ib (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) : State :=
  let q0 := quarterRound x0 x4 x8 x12
  let q1 := quarterRound x1 x5 x9 x13
  let q2 := quarterRound x2 x6 x10 x14
  let q3 := quarterRound x3 x7 x11 x15
  let q4 := quarterRound q0.1 q1.2.1 q2.2.2.1 q3.2.2.2
  let q5 := quarterRound q1.1 q2.2.1 q3.2.2.1 q0.2.2.2
  let q6 := quarterRound q2.1 q3.2.1 q0.2.2.1 q1.2.2.2
  let q7 := quarterRound q3.1 q0.2.1 q1.2.2.1 q2.2.2.2
  #v[q4.1, q5.1, q6.1, q7.1, q7.2.1, q4.2.1, q5.2.1, q6.2.1, q6.2.2.1, q7.2.2.1, q4.2.2.1, q5.2.2.1,
     q5.2.2.2, q6.2.2.2, q7.2.2.2, q4.2.2.2]

theorem fin16_0 : (((0 : Fin 16)) : Nat) = 0 := rfl
theorem fin16_1 : (((1 : Fin 16)) : Nat) = 1 := rfl
theorem fin16_2 : (((2 : Fin 16)) : Nat) = 2 := rfl
theorem fin16_3 : (((3 : Fin 16)) : Nat) = 3 := rfl
theorem fin16_4 : (((4 : Fin 16)) : Nat) = 4 := rfl
theorem fin16_5 : (((5 : Fin 16)) : Nat) = 5 := rfl
theorem fin16_6 : (((6 : Fin 16)) : Nat) = 6 := rfl
theorem fin16_7 : (((7 : Fin 16)) : Nat) = 7 := rfl
theorem fin16_8 : (((8 : Fin 16)) : Nat) = 8 := rfl
theorem fin16_9 : (((9 : Fin 16)) : Nat) = 9 := rfl
theorem fin16_10 : (((10 : Fin 16)) : Nat) = 10 := rfl
theorem fin16_11 : (((11 : Fin 16)) : Nat) = 11 := rfl
theorem fin16_12 : (((12 : Fin 16)) : Nat) = 12 := rfl
theorem fin16_13 : (((13 : Fin 16)) : Nat) = 13 := rfl
theorem fin16_14 : (((14 : Fin 16)) : Nat) = 14 := rfl
theorem fin16_15 : (((15 : Fin 16)) : Nat) = 15 := rfl

theorem qround_0_4_8_12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 0 4 8 12 = #v[(quarterRound x0 x4 x8 x12).1, x1, x2, x3, (quarterRound x0 x4 x8 x12).2.1, x5, x6, x7, (quarterRound x0 x4 x8 x12).2.2.1, x9, x10, x11, (quarterRound x0 x4 x8 x12).2.2.2, x13, x14, x15] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem qround_1_5_9_13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 1 5 9 13 = #v[x0, (quarterRound x1 x5 x9 x13).1, x2, x3, x4, (quarterRound x1 x5 x9 x13).2.1, x6, x7, x8, (quarterRound x1 x5 x9 x13).2.2.1, x10, x11, x12, (quarterRound x1 x5 x9 x13).2.2.2, x14, x15] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem qround_2_6_10_14 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 2 6 10 14 = #v[x0, x1, (quarterRound x2 x6 x10 x14).1, x3, x4, x5, (quarterRound x2 x6 x10 x14).2.1, x7, x8, x9, (quarterRound x2 x6 x10 x14).2.2.1, x11, x12, x13, (quarterRound x2 x6 x10 x14).2.2.2, x15] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem qround_3_7_11_15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 3 7 11 15 = #v[x0, x1, x2, (quarterRound x3 x7 x11 x15).1, x4, x5, x6, (quarterRound x3 x7 x11 x15).2.1, x8, x9, x10, (quarterRound x3 x7 x11 x15).2.2.1, x12, x13, x14, (quarterRound x3 x7 x11 x15).2.2.2] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem qround_0_5_10_15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 0 5 10 15 = #v[(quarterRound x0 x5 x10 x15).1, x1, x2, x3, x4, (quarterRound x0 x5 x10 x15).2.1, x6, x7, x8, x9, (quarterRound x0 x5 x10 x15).2.2.1, x11, x12, x13, x14, (quarterRound x0 x5 x10 x15).2.2.2] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem qround_1_6_11_12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 1 6 11 12 = #v[x0, (quarterRound x1 x6 x11 x12).1, x2, x3, x4, x5, (quarterRound x1 x6 x11 x12).2.1, x7, x8, x9, x10, (quarterRound x1 x6 x11 x12).2.2.1, (quarterRound x1 x6 x11 x12).2.2.2, x13, x14, x15] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem qround_2_7_8_13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 2 7 8 13 = #v[x0, x1, (quarterRound x2 x7 x8 x13).1, x3, x4, x5, x6, (quarterRound x2 x7 x8 x13).2.1, (quarterRound x2 x7 x8 x13).2.2.1, x9, x10, x11, x12, (quarterRound x2 x7 x8 x13).2.2.2, x14, x15] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem qround_3_4_9_14 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    qround #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 3 4 9 14 = #v[x0, x1, x2, (quarterRound x3 x4 x9 x14).1, (quarterRound x3 x4 x9 x14).2.1, x5, x6, x7, x8, (quarterRound x3 x4 x9 x14).2.2.1, x10, x11, x12, x13, (quarterRound x3 x4 x9 x14).2.2.2, x15] := by
  apply Vector.ext; intro i hi
  simp only [qround, Vector.getElem_set]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, fin16_10, fin16_11, fin16_12, fin16_13, fin16_14, fin16_15]

theorem innerBlock_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    innerBlock #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] = ib x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := by
  simp only [innerBlock, qround_0_4_8_12, qround_1_5_9_13, qround_2_6_10_14, qround_3_7_11_15, qround_0_5_10_15, qround_1_6_11_12, qround_2_7_8_13, qround_3_4_9_14]
  rfl

theorem iter_succ' {α : Type} (f : α → α) (n : Nat) (x : α) : iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter, ih]; rfl

/-! ## Loops with an invariant -/

theorem loopNat_except_inv' {ε β : Type} (I : Nat → β → Prop) (f : Nat → β → Except ε (ForInStep β)) :
    ∀ (n i : Nat) (b : β), I i b →
      (∀ j s, i ≤ j → j < i + n → I j s → ∃ s', f j s = .ok (.yield s') ∧ I (j + 1) s') →
      ∃ b', loopNat i n b f = .ok b' ∧ I (i + n) b'
  | 0, i, b, h0, _ => ⟨b, rfl, h0⟩
  | n + 1, i, b, h0, hs => by
    obtain ⟨s', h1, h2⟩ := hs i b (by omega) (by omega) h0
    unfold loopNat
    rw [h1]
    obtain ⟨b', h3, h4⟩ := loopNat_except_inv' I f n (i + 1) s' h2
      (fun j s a1 a2 a3 => hs j s (by omega) (by omega) a3)
    exact ⟨b', h3, by rw [show i + (n + 1) = i + 1 + n by omega]; exact h4⟩

theorem loopNat_except_inv {ε β γ : Type} (I : Nat → β → Prop) (Q : γ → Prop) (n i : Nat) (b : β)
    (f : Nat → β → Except ε (ForInStep β)) (k : β → Except ε γ) (h0 : I i b)
    (hs : ∀ j s, i ≤ j → j < i + n → I j s → ∃ s', f j s = .ok (.yield s') ∧ I (j + 1) s')
    (hk : ∀ b', I (i + n) b' → ∃ o, k b' = .ok o ∧ Q o) :
    ∃ o, (loopNat i n b f >>= k) = .ok o ∧ Q o := by
  obtain ⟨b', h1, h2⟩ := loopNat_except_inv' I f n i b h0 hs
  rw [h1]
  exact hk b' h2

theorem loopNat_id_inv {β : Type} (I : Nat → β → Prop) (f : Nat → β → Id (ForInStep β)) :
    ∀ (n i : Nat) (b : β), I i b →
      (∀ j s, i ≤ j → j < i + n → I j s → ∃ s', f j s = .yield s' ∧ I (j + 1) s') →
      I (i + n) (Id.run (loopNat i n b f))
  | 0, i, b, h0, _ => h0
  | n + 1, i, b, h0, hs => by
    obtain ⟨s', h1, h2⟩ := hs i b (by omega) (by omega) h0
    unfold loopNat
    have := loopNat_id_inv I f n (i + 1) s' h2 (fun j s a1 a2 a3 => hs j s (by omega) (by omega) a3)
    rw [show i + (n + 1) = i + 1 + n by omega]
    simp only [Id.run, bind, h1] at this ⊢
    exact this

theorem forIn_r32 {m : Type → Type} [Monad m] {β : Type} (r : Range32) (b : β) (f : UInt32 → β → m (ForInStep β)) :
    forIn r b f = r.forIn b f := rfl

theorem forIn_r64' {m : Type → Type} [Monad m] {β : Type} (r : Range64) (b : β) (f : UInt64 → β → m (ForInStep β)) :
    forIn r b f = r.forIn b f := rfl

end CC
end ChaChaPoly
