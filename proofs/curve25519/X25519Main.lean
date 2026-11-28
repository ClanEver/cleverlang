import X25519Ladder

/-!
# X25519 end to end: the model of `lib/crypto/x25519.clvr` computes RFC 7748

`x25519_correct`: for every output buffer, scalar and u-coordinate, `x25519 out k u` (the model
`clever lean` emits for the production function) is `.ok (X25519Spec.x25519 k u)`, RFC 7748's
X25519 — under one explicit hypothesis about the separate safegcd module (`Inv.invSecret z`
is `z^(p-2)` for canonical `z`, i.e. the modular inverse, 0 for 0).
-/
namespace X25519
namespace C25519
open C25519Prime X25519Spec
set_option maxRecDepth 100000

theorem foldNat_proj {α β : Type} (proj : α → β) (Inv : α → Prop) (Fc : Nat → α → α) (Ff : Nat → β → β)
    (a : Nat) : ∀ n s, (∀ i s, a ≤ i → i < a + n → Inv s → Inv (Fc i s) ∧ proj (Fc i s) = Ff i (proj s)) →
    Inv s → Inv (foldNat a n s Fc) ∧ proj (foldNat a n s Fc) = foldNat a n (proj s) Ff := by
  intro n
  induction n generalizing a with
  | zero => intro s _ h; exact ⟨h, rfl⟩
  | succ n ih =>
    intro s hstep hs
    rw [foldNat_succ, foldNat_succ]
    have ⟨h1, h2⟩ := hstep a s (Nat.le_refl a) (by omega) hs
    rw [← h2]
    exact ih (a + 1) (Fc a s) (fun i s hi1 hi2 hs => hstep i s (by omega) (by omega) hs) h1

abbrev V := Vector UInt64 4

theorem foldNat_congr {β : Type} (a n : Nat) (s : β) (G H : Nat → β → β) (h : ∀ i b, G i b = H i b) :
    foldNat a n s G = foldNat a n s H := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih => rw [foldNat_succ, foldNat_succ, h, ih]

/-- The body of the production ladder loop (as the model has it). -/
noncomputable def stepV (k : Vector UInt8 32) (u : Vector UInt8 32) (i : Nat) (b : V × V × V × V × Bool) :
    V × V × V × V × Bool :=
  let bitE := (idxU k ((253 - UInt32.ofNat i) >>> 3).toNat >>> (253 - UInt32.ofNat i &&& 7).toUInt8 &&& 1 == 1)
  let xm := b.1
  let zm := b.2.1
  let xn := b.2.2.1
  let zn := b.2.2.2.1
  let prev := b.2.2.2.2
  (feSq (feAdd (mulP (feSub xm zm) (feAdd xn zn)) (mulP (feSub xn zn) (feAdd xm zm))),
   mulP (feSq (feSub (mulP (feSub xm zm) (feAdd xn zn)) (mulP (feSub xn zn) (feAdd xm zm)))) (feFromBytes u),
   mulP (feSq (feSelect (bitE != prev) (feAdd xm zm) (feAdd xn zn)))
     (feSq (feSelect (bitE != prev) (feSub xm zm) (feSub xn zn))),
   mulP (feSub (feSq (feSelect (bitE != prev) (feAdd xm zm) (feAdd xn zn)))
       (feSq (feSelect (bitE != prev) (feSub xm zm) (feSub xn zn))))
     (feAdd (feSq (feSelect (bitE != prev) (feSub xm zm) (feSub xn zn)))
       (feMul121666 (feSub (feSq (feSelect (bitE != prev) (feAdd xm zm) (feAdd xn zn)))
         (feSq (feSelect (bitE != prev) (feSub xm zm) (feSub xn zn)))))),
   bitE)

/-- The body of the final doubling loop. -/
noncomputable def dblV (b : V × V) : V × V :=
  (mulP (feSq (feAdd b.1 b.2)) (feSq (feSub b.1 b.2)),
   mulP (feSub (feSq (feAdd b.1 b.2)) (feSq (feSub b.1 b.2)))
     (feAdd (feSq (feSub b.1 b.2)) (feMul121666 (feSub (feSq (feAdd b.1 b.2)) (feSq (feSub b.1 b.2))))))

def proj5 (b : V × V × V × V × Bool) : CSt := ⟨fe b.1, fe b.2.1, fe b.2.2.1, fe b.2.2.2.1, b.2.2.2.2⟩

theorem loose_one : Loose (#v[1, 0, 0, 0] : V) := by
  simp only [Loose, val4]; decide

theorem fe_one : fe (#v[1, 0, 0, 0] : V) = 1 := by
  apply F.ext; rw [fe_val]; decide

theorem dblV_proj (b : V × V) (hb : Loose b.2) :
    Loose (dblV b).2 ∧ (fe (dblV b).1, fe (dblV b).2) = cdbl (fe b.1) (fe b.2) := by
  refine ⟨loose_mulP _ _, ?_⟩
  simp only [dblV, cdbl, fe_mulP, fe_feSq, fe_feAdd, fe_feMul121666,
    fe_feSub _ _ hb, fe_feSub _ _ (loose_feSq _)]

theorem stepV_proj (k u : Vector UInt8 32) (i : Nat) (hi : i < 251) (b : V × V × V × V × Bool)
    (hzm : Loose b.2.1) (hzn : Loose b.2.2.2.1) :
    (Loose (stepV k u i b).2.1 ∧ Loose (stepV k u i b).2.2.2.1) ∧
      proj5 (stepV k u i b) =
        cstep (decodeU u) ((clamp (bytesToNat k)).testBit (253 - i)) (proj5 b) := by
  refine ⟨⟨loose_mulP _ _, loose_mulP _ _⟩, ?_⟩
  have hbit := code_bit k i hi
  rw [← clamp_testBit (bytesToNat k) (253 - i) (by omega) (by omega)] at hbit
  simp only [stepV, proj5, cstep, hbit, fe_mulP, fe_feSq, fe_feAdd, fe_feMul121666, fe_feFromBytes,
    fe_feSub _ _ hzm, fe_feSub _ _ hzn, fe_feSub _ _ (loose_mulP _ _), fe_feSub _ _ (loose_feSq _),
    fe_feSelect]
  rfl

theorem final_lemma (k u : Vector UInt8 32) (S0 : V × V × V × V × Bool)
    (h0 : proj5 S0 = cinit (decodeU u)) (hl : Loose S0.2.1 ∧ Loose S0.2.2.2.1) :
    fe (foldNat 0 3 (feSelect (foldNat 0 251 S0 (stepV k u)).2.2.2.2 (foldNat 0 251 S0 (stepV k u)).1
          (foldNat 0 251 S0 (stepV k u)).2.2.1,
        feSelect (foldNat 0 251 S0 (stepV k u)).2.2.2.2 (foldNat 0 251 S0 (stepV k u)).2.1
          (foldNat 0 251 S0 (stepV k u)).2.2.2.1) (fun _ b => dblV b)).1 *
      fe (foldNat 0 3 (feSelect (foldNat 0 251 S0 (stepV k u)).2.2.2.2 (foldNat 0 251 S0 (stepV k u)).1
          (foldNat 0 251 S0 (stepV k u)).2.2.1,
        feSelect (foldNat 0 251 S0 (stepV k u)).2.2.2.2 (foldNat 0 251 S0 (stepV k u)).2.1
          (foldNat 0 251 S0 (stepV k u)).2.2.2.1) (fun _ b => dblV b)).2 ^ (pp - 2) =
      cfinal (clamp (bytesToNat k)) (decodeU u) := by
  obtain ⟨hI, hP⟩ := foldNat_proj proj5 (fun b => Loose b.2.1 ∧ Loose b.2.2.2.1) (stepV k u)
    (fun i c => cstep (decodeU u) ((clamp (bytesToNat k)).testBit (253 - i)) c) 0 251 S0
    (fun i b _ hi hb => stepV_proj k u i (by omega) b hb.1 hb.2) hl
  generalize foldNat 0 251 S0 (stepV k u) = S at hI hP ⊢
  rw [h0] at hP
  obtain ⟨_, hR⟩ := foldNat_proj (fun b : V × V => (fe b.1, fe b.2)) (fun b => Loose b.2)
    (fun _ b => dblV b) (fun _ p => cdbl p.1 p.2) 0 3
    (feSelect S.2.2.2.2 S.1 S.2.2.1, feSelect S.2.2.2.2 S.2.1 S.2.2.2.1)
    (fun i b _ _ hb => dblV_proj b hb) (loose_feSelect _ hI.1 hI.2)
  have e1 := congrArg Prod.fst hR
  have e2 := congrArg Prod.snd hR
  simp only [] at e1 e2
  rw [e1, e2]
  unfold cfinal
  rw [← hP]
  simp only [proj5, fe_feSelect]
  rfl

/-- **X25519 is RFC 7748.** For every output buffer, scalar and u-coordinate, the model of the
production `x25519` (lib/crypto/x25519.clvr) succeeds and returns RFC 7748's X25519(k, u) —
assuming only that the safegcd inversion returns `z^(p-2)` on canonical inputs. -/
theorem x25519_correct (out k u : Vector UInt8 32)
    (hinv : ∀ z : V, val4 z < P → fe (Inv.invSecret z) = fe z ^ (pp - 2)) :
    x25519 out k u = .ok (X25519Spec.x25519 k u) := by
  simp only [x25519, feDbl, feMul_ok, except_ok_bind, except_pure_ok, forIn_r32, Range32.forIn_eq,
    UInt32.reduceToNat, Nat.reduceSub]
  rw [loopNat_ok, except_ok_bind, loopNat_ok, except_ok_bind]
  rw [foldNat_congr 0 251 _ _ (stepV k u) ?h1, foldNat_congr 0 3 _ _ (fun _ b => dblV b) ?h2]
  case h1 => intro i b; rfl
  case h2 => intro i b; rfl
  apply congrArg Except.ok
  rw [feToBytes_spec]
  unfold X25519Spec.x25519
  apply congrArg encodeU
  have hc := clamp_bits (bytesToNat k)
  rw [← cfinal_eq_ladder _ _ hc.2.2.2.1 hc.1 hc.2.1 hc.2.2.1]
  -- the inversion
  have hinv' : ∀ z : V, fe (feInvert z) = fe z ^ (pp - 2) := by
    intro z
    rw [feInvert, hinv _ (feCanon_spec z).1]
    congr 1; apply F.ext; rw [fe_val, fe_val, (feCanon_spec z).2]; exact Nat.mod_mod _ _
  rw [fe_mulP, hinv']
  apply final_lemma
  · simp only [proj5, cinit, cdbl, idxU, Nat.reduceLT, dite_true, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, fe_mulP, fe_feSq, fe_feAdd, fe_feMul121666,
      fe_feSub _ _ loose_one, fe_feSub _ _ (loose_feSq _), fe_feFromBytes, fe_one]
  · exact ⟨loose_one, loose_mulP _ _⟩

end C25519
end X25519
