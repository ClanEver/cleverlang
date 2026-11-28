/-
  The compression functions of the production SHA-256 (`lib/crypto/sha256.clvr`, model
  `out/aead_sha256/Sha256.lean` from `clever lean`) equal the FIPS 180-4 compression function
  of `Fips180.lean`, for every chaining value and every block.

    K_eq, IV_eq                    the model's constants are the standard's (§4.2.2, §5.3.3)
    specCompress_eq_fips           `specCompress` = `FIPS.fipsCompress`
    compress_eq_fips               `compress` = `FIPS.fipsCompress`
    compress_eq_specCompress       the portable `compress` = `specCompress`
    compressHw_eq_specCompress     the hardware path `sha256CompressHw` = `specCompress`
    compressHw_eq_fips             `sha256CompressHw` = `FIPS.fipsCompress`

  No proof here uses the model's kernel-checked laws (`ch_spec` .. `schedule_spec`,
  `compress_spec`, `compressHw_spec`, which are `kernel.*` axioms in the model): the facts
  they state are re-proved below in Lean (`schedule_eq`; Σ/σ are definitional; Ch/Maj bit by
  bit). The proofs of `compress_eq_specCompress` and `compressHw_eq_specCompress` follow the
  in-file Lean proofs of the laws `compress_spec` / `compressHw_spec` with those substitutions.
  `round.ensures_0` (the model's `round` law) is used; it is itself a Lean proof
  (axioms: propext, Classical.choice, Quot.sound).

  Scope of the hardware statement: `sha256CompressHw` is modelled with the intrinsics
  `sha256Rounds4` / `sha256Sched4` as their reference bodies (`Clever/Prelude/hw.clvr`), which is
  what the interpreter and every non-Arm target run. That the Arm SHA256H / SHA256H2 /
  SHA256SU0 / SHA256SU1 instructions compute those reference bodies is outside the model and
  not proved here.
-/
import Sha256
import Fips180

set_option linter.unusedSimpArgs false

namespace Sha256

theorem K_eq : K = FIPS.K := rfl

theorem IV_eq : IV = FIPS.H0 := rfl


theorem vector_getD_eq_getElemBang (blk : Vector UInt8 64) (i : Nat) : blk.toArray.getD i 0 = blk[i]! := by
  simp only [Array.getD_eq_getD_getElem?, getElem!_def, Vector.getElem?_toArray]
  cases blk[i]? <;> rfl

theorem loadBe32_eq_M (blk : Vector UInt8 64) (t : Nat) :
    loadBe32 blk.toArray (4 * t) = FIPS.M blk t := by
  unfold loadBe32 FIPS.M FIPS.word32
  simp only [vector_getD_eq_getElemBang, Nat.add_zero, UInt32.shiftLeft_zero]

/-- A fold of `F` over `0 .. n-1` is the left fold over `List.range n`, through a projection. -/
theorem foldNat_eq_foldl {α β : Type} (F : Nat → α → α) (G : β → Nat → β) (p : β → α) (n : Nat)
    (b : β) (h : ∀ t b, t < n → p (G b t) = F t (p b)) :
    foldNat 0 n (p b) F = p ((List.range n).foldl G b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldNat_add, ih (fun t b ht => h t b (by omega)), List.range_succ, List.foldl_append]
    simp only [Nat.zero_add, foldNat_succ, foldNat_zero, List.foldl_cons, List.foldl_nil]
    rw [h n _ (by omega)]

/-- The working variables as the model's 8-tuple. -/
def FIPS.Vars.tup (v : FIPS.Vars) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  (v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h)

theorem fipsCompress_def (H : Vector UInt32 8) (blk : Vector UInt8 64) :
    FIPS.fipsCompress H blk = (fun v : FIPS.Vars =>
      #v[v.a + H[0], v.b + H[1], v.c + H[2], v.d + H[3], v.e + H[4], v.f + H[5], v.g + H[6], v.h + H[7]])
      ((List.range 64).foldl (FIPS.round blk) ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩) := rfl

theorem specCompress_eq_fips (st : Vector UInt32 8) (blk : Vector UInt8 64) :
    specCompress st blk = FIPS.fipsCompress st blk := by
  have hf : ∀ {β : Type} (r : Range64) (b : β) (f : UInt64 → β → Id (ForInStep β)),
      forIn r b f = r.forIn b f := fun _ _ _ => rfl
  have hix : ∀ t, t < 64 → 16 ≤ t → (UInt64.ofNat t).toNat = t ∧ (UInt64.ofNat t - 2).toNat = t - 2 ∧
      (UInt64.ofNat t - 7).toNat = t - 7 ∧ (UInt64.ofNat t - 15).toNat = t - 15 ∧
      (UInt64.ofNat t - 16).toNat = t - 16 := by decide
  have hload : ∀ t, t < 16 →
      idxU (foldNat 0 16 (Vector.replicate 64 (0 : UInt32)) fun j s =>
        vset s (UInt64.ofNat j).toNat (loadBe32 blk.toArray (4 * UInt64.ofNat j).toNat)) t =
        loadBe32 blk.toArray (4 * t) := by
    intro t ht
    have hc : ∀ t, t < 16 → (UInt64.ofNat t).toNat = t ∧ (4 * UInt64.ofNat t).toNat = 4 * t := by decide
    exact (foldNat_writeOnce 0 16 _ _ (fun t _ => loadBe32 blk.toArray (4 * t))
      (by intro t w _ h2; have ⟨e0, e1⟩ := hc t h2; simp only [e0, e1])
      (by intro _ _ _ _ _ _; rfl)).2 t (by omega) (by omega) (by omega)
  have hWo := foldNat_writeOnce 16 48
    (foldNat 0 16 (Vector.replicate 64 (0 : UInt32)) fun j s =>
      vset s (UInt64.ofNat j).toNat (loadBe32 blk.toArray (4 * UInt64.ofNat j).toNat))
    (fun j s => vset s (UInt64.ofNat j).toNat
      (specSchedule (idxU s (UInt64.ofNat j - 2).toNat) (idxU s (UInt64.ofNat j - 7).toNat)
        (idxU s (UInt64.ofNat j - 15).toNat) (idxU s (UInt64.ofNat j - 16).toNat)))
    (fun t s => specSchedule (idxU s (t - 2)) (idxU s (t - 7)) (idxU s (t - 15)) (idxU s (t - 16)))
    (by
      intro t w h1 h2
      have ⟨e0, e2, e7, e15, e16⟩ := hix t (by omega) h1
      simp only [e0, e2, e7, e15, e16])
    (by
      intro t w w' h1 h2 hw
      simp only [hw (t - 2) (by omega), hw (t - 7) (by omega), hw (t - 15) (by omega),
        hw (t - 16) (by omega)])
  obtain ⟨Wv, hW⟩ : ∃ Wv, foldNat 16 48
    (foldNat 0 16 (Vector.replicate 64 (0 : UInt32)) fun j s =>
      vset s (UInt64.ofNat j).toNat (loadBe32 blk.toArray (4 * UInt64.ofNat j).toNat))
    (fun j s => vset s (UInt64.ofNat j).toNat
      (specSchedule (idxU s (UInt64.ofNat j - 2).toNat) (idxU s (UInt64.ofNat j - 7).toNat)
        (idxU s (UInt64.ofNat j - 15).toNat) (idxU s (UInt64.ofNat j - 16).toNat))) = Wv := ⟨_, rfl⟩
  rw [hW] at hWo
  -- the schedule of the model is the standard's W_t
  have hWF : ∀ t, t < 64 → idxU Wv t = FIPS.W blk t := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      intro ht
      by_cases h16 : t < 16
      · rw [hWo.1 t h16, hload t h16, loadBe32_eq_M, FIPS.W, dite_eq_left_of_eq_true (eq_true h16)]
      · rw [hWo.2 t (by omega) (by omega) ht, FIPS.W, dite_eq_right_of_eq_false (eq_false h16),
          ih (t - 2) (by omega) (by omega), ih (t - 7) (by omega) (by omega),
          ih (t - 15) (by omega) (by omega), ih (t - 16) (by omega) (by omega)]
        rfl
  clear hWo hix hload
  unfold specCompress
  simp only [hf, Range64.forIn_eq, Id.run, hW,
    UInt64.reduceToNat, Nat.reduceSub, pure_bind, ite_pure_yield, loopNat_yield,
    idxU_vset, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_true, ite_false]
  -- the 64 rounds
  have hofn : ∀ j, j < 64 → (UInt64.ofNat j).toNat = j := by
    intro j hj
    simp only [UInt64.toNat_ofNat']
    omega
  have hK : ∀ j, j < 64 → idxU K j = FIPS.K[j]! := by
    intro j hj
    simp only [idxU, hj, dite_true, getElem!_pos FIPS.K j hj]
    rfl
  rw [show (idxU st 0, idxU st 1, idxU st 2, idxU st 3, idxU st 4, idxU st 5, idxU st 6, idxU st 7) =
    FIPS.Vars.tup ⟨st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]⟩ from rfl]
  rw [foldNat_eq_foldl _ (FIPS.round blk) FIPS.Vars.tup 64 _ (by
    intro t v ht
    simp only [FIPS.round, FIPS.Vars.tup, hofn t ht, hK t ht, hWF t ht, specT1, specT2]
    simp only [UInt32.add_assoc]
    rfl)]
  rw [fipsCompress_def]
  generalize (List.range 64).foldl (FIPS.round blk) ⟨st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]⟩ = v
  rw [show ∀ x : Vector UInt32 8, (pure x : Id _) = x from fun _ => rfl]
  show _ = #v[_, _, _, _, _, _, _, _]
  apply Vector.ext
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [vset, idxU, Vector.getElem_set, FIPS.Vars.tup, UInt32.add_comm]

/-- The schedule step of `compress` is the standard's (re-proves the kernel law
`schedule_spec`: σ0/σ1 are definitional, the rest is commutativity of `+`). -/
theorem schedule_eq (w2 w7 w15 w16 : UInt32) :
    schedule w2 w7 w15 w16 = specSchedule w2 w7 w15 w16 := by
  have e0 : smallSigma0 w15 = specSmallSigma0 w15 := rfl
  have e1 : smallSigma1 w2 = specSmallSigma1 w2 := rfl
  unfold schedule specSchedule
  rw [e0, e1]
  have lc : ∀ a b c : UInt32, a + (b + c) = b + (a + c) := by
    intro a b c; rw [← UInt32.add_assoc, UInt32.add_comm a b, UInt32.add_assoc]
  simp only [UInt32.add_comm, lc, UInt32.add_assoc]

set_option maxHeartbeats 0 in
/-- The portable compression function equals the specification-style one. -/
theorem compress_eq_specCompress (st : Vector UInt32 8) (blk : Vector UInt8 64) :
    compress st blk = specCompress st blk := by
  have hr : ∀ a b c d e f g h kw, round a b c d e f g h kw =
      (d + specT1 e f g h kw, specT1 e f g h kw + specT2 a b c) := by
    intro a b c d e f g h kw
    have := round.ensures_0 a b c d e f g h kw
    revert this
    generalize round a b c d e f g h kw = r
    intro this
    cases r
    simp_all
  have hs : ∀ w2 w7 w15 w16, schedule w2 w7 w15 w16 = specSchedule w2 w7 w15 w16 := by
    exact schedule_eq
  have hf : ∀ {β : Type} (r : Range64) (b : β) (f : UInt64 → β → Id (ForInStep β)),
      forIn r b f = r.forIn b f := fun _ _ _ => rfl
  generalize hK : K = KK
  generalize hb : blk.toArray = bb
  -- the first sixteen words, in both functions: the block's words
  have hload : ∀ (N : Nat), 16 ≤ N → ∀ t, t < 16 →
      idxU (foldNat 0 16 (Vector.replicate N (0 : UInt32)) fun j s =>
        vset s (UInt64.ofNat j).toNat (loadBe32 bb (4 * UInt64.ofNat j).toNat)) t = loadBe32 bb (4 * t) := by
    intro N hN t ht
    have hc : ∀ t, t < 16 → (UInt64.ofNat t).toNat = t ∧ (4 * UInt64.ofNat t).toNat = 4 * t := by decide
    exact (foldNat_writeOnce 0 16 _ _ (fun t _ => loadBe32 bb (4 * t))
      (by intro t w _ h2; have ⟨e0, e1⟩ := hc t h2; simp only [e0, e1])
      (by intro _ _ _ _ _ _; rfl)).2 t (by omega) (by omega) (by omega)
  -- the specification's schedule: word t is computed once, from the words below t
  have hix : ∀ t, t < 64 → 16 ≤ t → (UInt64.ofNat t).toNat = t ∧ (UInt64.ofNat t - 2).toNat = t - 2 ∧
      (UInt64.ofNat t - 7).toNat = t - 7 ∧ (UInt64.ofNat t - 15).toNat = t - 15 ∧
      (UInt64.ofNat t - 16).toNat = t - 16 := by decide
  have hWo := foldNat_writeOnce 16 48
    (foldNat 0 16 (Vector.replicate 64 (0 : UInt32)) fun j s =>
      vset s (UInt64.ofNat j).toNat (loadBe32 bb (4 * UInt64.ofNat j).toNat))
    (fun j s => vset s (UInt64.ofNat j).toNat
      (specSchedule (idxU s (UInt64.ofNat j - 2).toNat) (idxU s (UInt64.ofNat j - 7).toNat)
        (idxU s (UInt64.ofNat j - 15).toNat) (idxU s (UInt64.ofNat j - 16).toNat)))
    (fun t s => specSchedule (idxU s (t - 2)) (idxU s (t - 7)) (idxU s (t - 15)) (idxU s (t - 16)))
    (by
      intro t w h1 h2
      have ⟨e0, e2, e7, e15, e16⟩ := hix t (by omega) h1
      simp only [e0, e2, e7, e15, e16])
    (by
      intro t w w' h1 h2 hw
      simp only [hw (t - 2) (by omega), hw (t - 7) (by omega), hw (t - 15) (by omega),
        hw (t - 16) (by omega)])
  obtain ⟨Wv, hW⟩ : ∃ Wv, foldNat 16 48
    (foldNat 0 16 (Vector.replicate 64 (0 : UInt32)) fun j s =>
      vset s (UInt64.ofNat j).toNat (loadBe32 bb (4 * UInt64.ofNat j).toNat))
    (fun j s => vset s (UInt64.ofNat j).toNat
      (specSchedule (idxU s (UInt64.ofNat j - 2).toNat) (idxU s (UInt64.ofNat j - 7).toNat)
        (idxU s (UInt64.ofNat j - 15).toNat) (idxU s (UInt64.ofNat j - 16).toNat))) = Wv := ⟨_, rfl⟩
  rw [hW] at hWo
  have hW0 : ∀ t, t < 16 → idxU Wv t = loadBe32 bb (4 * t) := by
    intro t ht
    rw [hWo.1 t ht, hload 64 (by omega) t ht]
  have hW1 := hWo.2
  have h16 := hload 16 (by omega)
  obtain ⟨W16, hW16⟩ : ∃ W, foldNat 0 16 (Vector.replicate 16 (0 : UInt32)) (fun j s =>
      vset s (UInt64.ofNat j).toNat (loadBe32 bb (4 * UInt64.ofNat j).toNat)) = W := ⟨_, rfl⟩
  rw [hW16] at h16
  clear hWo hix hload
  -- the final additions to the chaining value are the same in both
  have hfin : ∀ (u v : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32), u = v →
      (pure (vset (vset (vset (vset (vset (vset (vset (vset st 0 (idxU st 0 + u.1)) 1 (idxU st 1 + u.2.1))
        2 (idxU st 2 + u.2.2.1)) 3 (idxU st 3 + u.2.2.2.1)) 4 (idxU st 4 + u.2.2.2.2.1))
        5 (idxU st 5 + u.2.2.2.2.2.1)) 6 (idxU st 6 + u.2.2.2.2.2.2.1)) 7 (idxU st 7 + u.2.2.2.2.2.2.2))
        : Id (Vector UInt32 8)) =
      pure (vset (vset (vset (vset (vset (vset (vset (vset st 0 (idxU st 0 + v.1)) 1 (idxU st 1 + v.2.1))
        2 (idxU st 2 + v.2.2.1)) 3 (idxU st 3 + v.2.2.2.1)) 4 (idxU st 4 + v.2.2.2.2.1))
        5 (idxU st 5 + v.2.2.2.2.2.1)) 6 (idxU st 6 + v.2.2.2.2.2.2.1)) 7 (idxU st 7 + v.2.2.2.2.2.2.2)) := by
    intro u v h; rw [h]
  unfold compress specCompress
  simp only [hr, hs, hf, Range64.forIn_eq, Id.run, hK, hb, hW, hW16,
    UInt64.reduceToNat, Nat.reduceSub, pure_bind, ite_pure_yield, loopNat_yield,
    idxU_vset, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_true, ite_false]
  apply hfin
  clear hfin hr hs hf hK hb hW hW16
  -- 8 passes of `compress` against 64 rounds of the specification
  apply foldNat_sim (k := 8) (proj := Prod.snd)
    (inv := fun i b => ∀ k, k < 16 → idxU b.1 k =
      idxU Wv (if i < 2 then k else (8 * i - 16) + (k + 16 - (8 * i - 16) % 16) % 16))
  · intro k hk
    simp only [Nat.reduceLT, ite_true, h16 k hk, hW0 k hk]
  · rfl
  · intro i b hi hb
    obtain ⟨w, a, b, c, d, e, f, g, h⟩ := b
    simp only at hb
    have hWi : ∀ t, 8 * i ≤ t → t < 8 * i + 8 → 16 ≤ t → t < 64 →
        idxU Wv t = specSchedule (idxU Wv (t - 2)) (idxU Wv (t - 7)) (idxU Wv (t - 15)) (idxU Wv (t - 16)) :=
      fun t _ _ h1 h2 => hW1 t h1 (by omega) h2
    clear hW1 h16 hW0
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_, ?_⟩
      · intro k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp (config := {decide := true}) only [foldNat_succ, foldNat_zero, idxU_vset, UInt64.toNat_and_15,
          UInt64.reduceOfNat, UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceToNat, UInt64.reduceGE,
          Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT,
          Nat.reduceEqDiff, decide_true, decide_false, ite_true, ite_false, and_true, true_and,
          and_false, false_and, hb, hWi]
      · simp (config := {decide := true}) only [foldNat_succ, foldNat_zero, idxU_vset, UInt64.toNat_and_15,
          UInt64.reduceOfNat, UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceToNat, UInt64.reduceGE,
          Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT,
          Nat.reduceEqDiff, decide_true, decide_false, ite_true, ite_false, and_true, true_and,
          and_false, false_and, hb, hWi]

set_option maxHeartbeats 4000000 in
/-- The hardware-path compression function (intrinsics as their reference bodies) equals the
specification-style one. -/
theorem compressHw_eq_specCompress (st : Vector UInt32 8) (blk : Vector UInt8 64) :
    sha256CompressHw st blk = specCompress st blk := by
  have hf : ∀ {β : Type} (r : Range64) (b : β) (f : UInt64 → β → Id (ForInStep β)),
      forIn r b f = r.forIn b f := fun _ _ _ => rfl
  generalize hK : K = KK
  generalize hb : blk.toArray = bb
  have hS0 : ∀ x, hwSha256BigSigma0 x = specBigSigma0 x := fun _ => rfl
  have hS1 : ∀ x, hwSha256BigSigma1 x = specBigSigma1 x := fun _ => rfl
  have hs0 : ∀ x, hwSha256SmallSigma0 x = specSmallSigma0 x := fun _ => rfl
  have hs1 : ∀ x, hwSha256SmallSigma1 x = specSmallSigma1 x := fun _ => rfl
  have hCh : ∀ x y z, hwSha256Ch x y z = specCh x y z := by
    intro x y z
    unfold hwSha256Ch specCh
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    generalize x.toBitVec[i] = p
    generalize y.toBitVec[i] = q
    generalize z.toBitVec[i] = r
    cases p <;> cases q <;> cases r <;> rfl
  have hMaj : ∀ x y z, hwSha256Maj x y z = specMaj x y z := by
    intro x y z
    unfold hwSha256Maj specMaj
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    generalize x.toBitVec[i] = p
    generalize y.toBitVec[i] = q
    generalize z.toBitVec[i] = r
    cases p <;> cases q <;> cases r <;> rfl
  have hhw : ∀ a b c d e f g h w k, hwSha256Round a b c d e f g h (w + k) =
      (d + specT1 e f g h (k + w), specT1 e f g h (k + w) + specT2 a b c) := by
    intro a b c d e f g h w k
    unfold hwSha256Round specT1 specT2
    rw [hS0, hS1, hCh, hMaj, UInt32.add_comm w k]
  have hsched : ∀ w0 w1 w2 w3 : Vector UInt32 4, sha256Sched4 w0 w1 w2 w3 =
      #v[specSchedule (idxU w3 2) (idxU w2 1) (idxU w0 1) (idxU w0 0),
         specSchedule (idxU w3 3) (idxU w2 2) (idxU w0 2) (idxU w0 1),
         specSchedule (specSchedule (idxU w3 2) (idxU w2 1) (idxU w0 1) (idxU w0 0)) (idxU w2 3) (idxU w0 3) (idxU w0 2),
         specSchedule (specSchedule (idxU w3 3) (idxU w2 2) (idxU w0 2) (idxU w0 1)) (idxU w3 0) (idxU w1 0) (idxU w0 3)] := by
    intro w0 w1 w2 w3
    unfold sha256Sched4 specSchedule
    simp only [hs0, hs1]
  have hbytes : ∀ A B C D : Nat, B < 2^8 → C < 2^8 → D < 2^8 →
      A <<< 24 ||| B <<< 16 ||| C <<< 8 ||| D = ((A * 256 + B) * 256 + C) * 256 + D := by
    intro A B C D hB hC hD
    have e1 : A <<< 24 ||| B <<< 16 = (A <<< 8 ||| B) <<< 16 := by
      rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add]
    rw [e1, ← Nat.shiftLeft_add_eq_or_of_lt hB]
    have e2 : (A <<< 8 + B) <<< 16 ||| C <<< 8 = ((A <<< 8 + B) <<< 8 ||| C) <<< 8 := by
      rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add]
    rw [e2, ← Nat.shiftLeft_add_eq_or_of_lt hC, ← Nat.shiftLeft_add_eq_or_of_lt hD]
    (simp only [Nat.shiftLeft_eq]) <;> omega
  have hw : ∀ n, loadBe32 bb n = UInt32.ofNat ((((bb.getD n 0).toNat * 256 + (bb.getD (n + 1) 0).toNat) * 256 +
      (bb.getD (n + 2) 0).toNat) * 256 + (bb.getD (n + 3) 0).toNat) := by
    intro n
    unfold loadBe32
    apply UInt32.toNat_inj.mp
    have hA := (bb.getD n 0).toNat_lt
    have hB := (bb.getD (n + 1) 0).toNat_lt
    have hC := (bb.getD (n + 2) 0).toNat_lt
    have hD := (bb.getD (n + 3) 0).toNat_lt
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_ofNat, Nat.add_zero,
      UInt32.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_zero]
    rw [Nat.mod_eq_of_lt (a := (bb.getD n 0).toNat <<< 24) (by simp only [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (a := (bb.getD (n + 1) 0).toNat <<< 16) (by simp only [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (a := (bb.getD (n + 2) 0).toNat <<< 8) (by simp only [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (a := (bb.getD (n + 3) 0).toNat) (by omega),
      hbytes _ _ _ _ hB hC hD]
    simp only [UInt32.toNat_ofNat', Nat.reducePow]
    omega
  have hlane : ∀ off l, l < 4 → idxU (clvVecOf 4 UInt32.ofNat (clvVLoad 4 true bb off 4)) l = loadBe32 bb (off + 4 * l) := by
    intro off
    intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    unfold clvVecOf clvVLoad
    rcases this with rfl | rfl | rfl | rfl <;>
      simp only [hw, idxU, Vector.getElem_ofFn, List.range_succ, List.range_zero, List.map,
        List.foldl, List.nil_append, List.cons_append, List.getD, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
        Nat.shiftLeft_zero, Nat.zero_add, Nat.add_zero, dite_true, Nat.reduceLT, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Nat.shiftLeft_eq, Nat.reducePow, Nat.mul_one, ite_true] <;> apply congrArg UInt32.ofNat <;> omega
  -- the final additions to the chaining value
  have hfin : ∀ (B : Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4)
      (R : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32),
      (idxU B.1 0, idxU B.1 1, idxU B.1 2, idxU B.1 3, idxU B.2.1 0, idxU B.2.1 1, idxU B.2.1 2, idxU B.2.1 3) = R →
      (pure (toVec 8 (clvVStoreEl (toVec 8 (clvVStoreEl st.toArray 0
        (Vector.zipWith (fun x y => x + y) (Vector.ofFn fun i => aidxU st.toArray (0 + ↑i)) B.1).toList)).toArray 4
        (Vector.zipWith (fun x y => x + y) (Vector.ofFn fun i => aidxU st.toArray (4 + ↑i)) B.2.1).toList)) : Id (Vector UInt32 8)) =
      pure (vset (vset (vset (vset (vset (vset (vset (vset st 0 (idxU st 0 + R.1)) 1 (idxU st 1 + R.2.1))
        2 (idxU st 2 + R.2.2.1)) 3 (idxU st 3 + R.2.2.2.1)) 4 (idxU st 4 + R.2.2.2.2.1))
        5 (idxU st 5 + R.2.2.2.2.2.1)) 6 (idxU st 6 + R.2.2.2.2.2.2.1)) 7 (idxU st 7 + R.2.2.2.2.2.2.2)) := by
    intro B R h
    subst h
    congr 1
    have h4 : ∀ (v : Vector UInt32 4), v.toList = [v[0], v[1], v[2], v[3]] := by
      intro v
      rcases v with ⟨⟨l⟩, hl⟩
      match l, hl with
      | [a, b, c, d], _ => rfl
    have hst : ∀ (a : Array UInt32) (off : Nat) (x0 x1 x2 x3 : UInt32), clvVStoreEl a off [x0, x1, x2, x3] =
        (((a.setIfInBounds (off + 0) x0).setIfInBounds (off + 1) x1).setIfInBounds (off + 2) x2).setIfInBounds (off + 3) x3 :=
      fun _ _ _ _ _ _ => rfl
    rw [h4, h4]
    simp only [Vector.getElem_zipWith, Vector.getElem_ofFn, aidxU, Nat.zero_add, Nat.reduceAdd]
    rw [hst, hst]
    apply Vector.ext
    intro k hk
    unfold toVec
    simp only [Vector.getElem_ofFn]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.size_setIfInBounds, Vector.size_toArray,
        Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ite_true, ite_false, Option.getD_some, Vector.toArray_ofFn,
        Array.getElem?_ofFn, vset, idxU, Vector.getElem_set, Vector.getElem_toArray, dite_true, Nat.lt_irrefl,
        Vector.getElem?_toArray, Option.getD_none, Vector.getElem?_eq_getElem, dreduceDIte, Array.size_ofFn] <;> simp [Array.getElem?_ofFn]
  -- the first sixteen words, in both functions: the block's words
  have hload : ∀ (N : Nat), 16 ≤ N → ∀ t, t < 16 →
      idxU (foldNat 0 16 (Vector.replicate N (0 : UInt32)) fun j s =>
        vset s (UInt64.ofNat j).toNat (loadBe32 bb (4 * UInt64.ofNat j).toNat)) t = loadBe32 bb (4 * t) := by
    intro N hN t ht
    have hc : ∀ t, t < 16 → (UInt64.ofNat t).toNat = t ∧ (4 * UInt64.ofNat t).toNat = 4 * t := by decide
    exact (foldNat_writeOnce 0 16 _ _ (fun t _ => loadBe32 bb (4 * t))
      (by intro t w _ h2; have ⟨e0, e1⟩ := hc t h2; simp only [e0, e1])
      (by intro _ _ _ _ _ _; rfl)).2 t (by omega) (by omega) (by omega)
  -- the specification's schedule: word t is computed once, from the words below t
  have hix : ∀ t, t < 64 → 16 ≤ t → (UInt64.ofNat t).toNat = t ∧ (UInt64.ofNat t - 2).toNat = t - 2 ∧
      (UInt64.ofNat t - 7).toNat = t - 7 ∧ (UInt64.ofNat t - 15).toNat = t - 15 ∧
      (UInt64.ofNat t - 16).toNat = t - 16 := by decide
  have hWo := foldNat_writeOnce 16 48
    (foldNat 0 16 (Vector.replicate 64 (0 : UInt32)) fun j s =>
      vset s (UInt64.ofNat j).toNat (loadBe32 bb (4 * UInt64.ofNat j).toNat))
    (fun j s => vset s (UInt64.ofNat j).toNat
      (specSchedule (idxU s (UInt64.ofNat j - 2).toNat) (idxU s (UInt64.ofNat j - 7).toNat)
        (idxU s (UInt64.ofNat j - 15).toNat) (idxU s (UInt64.ofNat j - 16).toNat)))
    (fun t s => specSchedule (idxU s (t - 2)) (idxU s (t - 7)) (idxU s (t - 15)) (idxU s (t - 16)))
    (by
      intro t w h1 h2
      have ⟨e0, e2, e7, e15, e16⟩ := hix t (by omega) h1
      simp only [e0, e2, e7, e15, e16])
    (by
      intro t w w' h1 h2 hw
      simp only [hw (t - 2) (by omega), hw (t - 7) (by omega), hw (t - 15) (by omega),
        hw (t - 16) (by omega)])
  obtain ⟨Wv, hW⟩ : ∃ Wv, foldNat 16 48
    (foldNat 0 16 (Vector.replicate 64 (0 : UInt32)) fun j s =>
      vset s (UInt64.ofNat j).toNat (loadBe32 bb (4 * UInt64.ofNat j).toNat))
    (fun j s => vset s (UInt64.ofNat j).toNat
      (specSchedule (idxU s (UInt64.ofNat j - 2).toNat) (idxU s (UInt64.ofNat j - 7).toNat)
        (idxU s (UInt64.ofNat j - 15).toNat) (idxU s (UInt64.ofNat j - 16).toNat))) = Wv := ⟨_, rfl⟩
  rw [hW] at hWo
  have hW0 : ∀ t, t < 16 → idxU Wv t = loadBe32 bb (4 * t) := by
    intro t ht
    rw [hWo.1 t ht, hload 64 (by omega) t ht]
  have hW1 := hWo.2
  clear hix
  unfold sha256CompressHw specCompress
  simp only [hf, Range64.forIn_eq, Id.run, hK, hb, hW, UInt64.reduceToNat, Nat.reduceSub, pure_bind,
    ite_pure_yield, loopNat_yield, idxU_vset, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_true, ite_false]
  apply hfin
  clear hfin
  apply foldNat_sim (k := 16) (n := 4)
    (proj := fun (B : (Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4)) => (idxU B.1 0, idxU B.1 1, idxU B.1 2, idxU B.1 3, idxU B.2.1 0, idxU B.2.1 1, idxU B.2.1 2, idxU B.2.1 3))
    (inv := fun (i : Nat) (B : (Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4 × Vector UInt32 4)) => i < 4 → ∀ l, l < 4 → idxU B.2.2.1 l = idxU Wv (16 * i + l) ∧
      idxU B.2.2.2.1 l = idxU Wv (16 * i + 4 + l) ∧ idxU B.2.2.2.2.1 l = idxU Wv (16 * i + 8 + l) ∧
      idxU B.2.2.2.2.2 l = idxU Wv (16 * i + 12 + l))
  · intro _ l hl
    simp only [hlane _ l hl, hW0 _ (by omega : 16 * 0 + l < 16), hW0 _ (by omega : 16 * 0 + 4 + l < 16),
      hW0 _ (by omega : 16 * 0 + 8 + l < 16), hW0 _ (by omega : 16 * 0 + 12 + l < 16)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega
  · simp [Array.getD_eq_getD_getElem?]
  · intro i B hi hB
    have hz : ∀ (v u : Vector UInt32 4) (l : Nat), l < 4 →
        idxU (Vector.zipWith (fun x y => x + y) v u) l = idxU v l + idxU u l := by
      intro v u l hl
      simp only [idxU, hl, dite_true, Vector.getElem_zipWith]
    have hk : ∀ (n l : Nat), l < 4 →
        idxU (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)) l = idxU KK (n + l) := by
      intro n l hl
      simp only [idxU, hl, dite_true, Vector.getElem_ofFn, aidxU, Array.getD_eq_getD_getElem?]
      by_cases h : n + l < 64
      · simp [h]
      · simp [h]
    have hv0 : ∀ a b c d : UInt32, idxU #v[a, b, c, d] 0 = a := fun _ _ _ _ => rfl
    have hv1 : ∀ a b c d : UInt32, idxU #v[a, b, c, d] 1 = b := fun _ _ _ _ => rfl
    have hv2 : ∀ a b c d : UInt32, idxU #v[a, b, c, d] 2 = c := fun _ _ _ _ => rfl
    have hv3 : ∀ a b c d : UInt32, idxU #v[a, b, c, d] 3 = d := fun _ _ _ _ => rfl
    -- four rounds of the hardware path are four rounds of the specification
    have hofn : ∀ j, j < 64 → (UInt64.ofNat j).toNat = j := by
      intro j hj
      simp only [UInt64.toNat_ofNat']
      omega
    have hR4 : ∀ (n : Nat) (abcd efgh w : Vector UInt32 4), n + 4 ≤ 64 →
        (∀ l, l < 4 → idxU w l = idxU Wv (n + l)) →
        (idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).1 0, idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).1 1, idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).1 2, idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).1 3, idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).2 0, idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).2 1, idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).2 2, idxU (sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (n + ↑j)))).2 3) =
        foldNat n 4 (idxU abcd 0, idxU abcd 1, idxU abcd 2, idxU abcd 3, idxU efgh 0, idxU efgh 1, idxU efgh 2, idxU efgh 3)
          (fun (j : Nat) (s : (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32)) =>
          (specT1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2
              (idxU KK (UInt64.ofNat j).toNat + idxU Wv (UInt64.ofNat j).toNat) + specT2 s.1 s.2.1 s.2.2.1,
            s.1, s.2.1, s.2.2.1,
            s.2.2.2.1 + specT1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2
              (idxU KK (UInt64.ofNat j).toNat + idxU Wv (UInt64.ofNat j).toNat),
            s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1)) := by
      intro n abcd efgh w hn hw
      have o0 := hofn n (by omega)
      have o1 := hofn (n + 1) (by omega)
      have o2 := hofn (n + 1 + 1) (by omega)
      have o3 := hofn (n + 1 + 1 + 1) (by omega)
      have w0' := hw 0 (by omega)
      have w1' := hw 1 (by omega)
      have w2' := hw 2 (by omega)
      have w3' := hw 3 (by omega)
      have e1 : n + 1 + 1 = n + 2 := by omega
      have e2 : n + 1 + 1 + 1 = n + 3 := by omega
      unfold sha256Rounds4
      simp only [foldNat_succ, foldNat_zero, o0, o1, o2, o3, e1, e2, Nat.add_zero, hz, hk, hv0, hv1, hv2, hv3,
        Nat.reduceLT, w0', w1', w2', w3', hhw]
    have hsplit : ∀ (a : Nat) (b : (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32)) (F : Nat → (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) → (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32)),
        foldNat a 16 b F = foldNat (a + 12) 4 (foldNat (a + 8) 4 (foldNat (a + 4) 4 (foldNat a 4 b F) F) F) F := by
      intro a b F
      rw [show (16 : Nat) = 4 + 4 + 4 + 4 from rfl, foldNat_add, foldNat_add, foldNat_add]
    obtain ⟨abcd, efgh, w0, w1, w2, w3⟩ := B
    have hB' := hB hi
    clear hB
    have hN0 : (16 * UInt64.ofNat i).toNat = 16 * i := by
      simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    have hN4 : (16 * UInt64.ofNat i + 4).toNat = 16 * i + 4 := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    have hN8 : (16 * UInt64.ofNat i + 8).toNat = 16 * i + 8 := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    have hN12 : (16 * UInt64.ofNat i + 12).toNat = 16 * i + 12 := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    simp only [hN0, hN4, hN8, hN12]
    generalize hr1 : sha256Rounds4 abcd efgh (Vector.zipWith (fun x y => x + y) w0
      (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (16 * i + ↑j))) = r1
    generalize hr2 : sha256Rounds4 r1.1 r1.2 (Vector.zipWith (fun x y => x + y) w1
      (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (16 * i + 4 + ↑j))) = r2
    generalize hr3 : sha256Rounds4 r2.1 r2.2 (Vector.zipWith (fun x y => x + y) w2
      (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (16 * i + 8 + ↑j))) = r3
    generalize hr4 : sha256Rounds4 r3.1 r3.2 (Vector.zipWith (fun x y => x + y) w3
      (Vector.ofFn fun (j : Fin 4) => aidxU KK.toArray (16 * i + 12 + ↑j))) = r4
    have e1 := hR4 (16 * i) abcd efgh w0 (by omega) (fun l hl => (hB' l hl).1)
    have e2 := hR4 (16 * i + 4) r1.1 r1.2 w1 (by omega) (fun l hl => by rw [(hB' l hl).2.1])
    have e3 := hR4 (16 * i + 8) r2.1 r2.2 w2 (by omega) (fun l hl => by rw [(hB' l hl).2.2.1])
    have e4 := hR4 (16 * i + 12) r3.1 r3.2 w3 (by omega) (fun l hl => by rw [(hB' l hl).2.2.2])
    rw [hr1] at e1
    rw [hr2] at e2
    rw [hr3] at e3
    rw [hr4] at e4
    refine ⟨?_, ?_⟩
    · intro hlt l hl
      have hWi : ∀ t, 16 * (i + 1) ≤ t → t < 16 * (i + 1) + 16 → 16 ≤ t → t < 64 →
          idxU Wv t = specSchedule (idxU Wv (t - 2)) (idxU Wv (t - 7)) (idxU Wv (t - 15)) (idxU Wv (t - 16)) :=
        fun t _ _ h1 h2 => hW1 t h1 (by omega) h2
      clear e1 e2 e3 e4 hr1 hr2 hr3 hr4 hR4 hW1 hW0 hload hWo hlane hw hbytes
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases hi3 with rfl | rfl | rfl <;> rcases hl4 with rfl | rfl | rfl | rfl <;>
      · clear hlt hl
        obtain ⟨x00, x10, x20, x30⟩ := hB' 0 (by omega)
        obtain ⟨x01, x11, x21, x31⟩ := hB' 1 (by omega)
        obtain ⟨x02, x12, x22, x32⟩ := hB' 2 (by omega)
        obtain ⟨x03, x13, x23, x33⟩ := hB' 3 (by omega)
        simp only [Nat.reduceMul, Nat.reduceAdd, Nat.zero_add] at x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33
        simp only [UInt64.reduceOfNat, UInt64.reduceLT, decide_true, ite_true, hsched, hv0, hv1, hv2, hv3,
          x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22, x23, x30, x31, x32, x33, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, hWi, and_self]
    · split <;>
      · rw [hsplit, ← e1, ← e2, ← e3, ← e4]

/-- The hardware path (the one the exports use) is the FIPS 180-4 compression function. -/
theorem compressHw_eq_fips (st : Vector UInt32 8) (blk : Vector UInt8 64) :
    sha256CompressHw st blk = FIPS.fipsCompress st blk := by
  rw [compressHw_eq_specCompress, specCompress_eq_fips]

/-- The portable path is the FIPS 180-4 compression function. -/
theorem compress_eq_fips (st : Vector UInt32 8) (blk : Vector UInt8 64) :
    compress st blk = FIPS.fipsCompress st blk := by
  rw [compress_eq_specCompress, specCompress_eq_fips]

end Sha256
