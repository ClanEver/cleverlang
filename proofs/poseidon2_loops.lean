import Canonical
import Lazy

/-!
# Poseidon2: the lazy permutation computes the canonical one

`Canonical` is the model `clever lean` emits for `examples/poseidon2.clv` (canonical field
elements, `permute`), `Lazy` the one for `examples/poseidon2_lazy.clv` (noncanonical words,
linear layers summed exactly in U128 and reduced once, the next round's constants folded into
each layer, `permuteLazy`). `proofs/check_poseidon2_loops.sh` builds both and checks this file.

* The canonical field code is exact: `c_add`, `c_reduce128`, `c_mul`, `c_exp7` (`x mod p`,
  never trapping on canonical inputs), and so are its layers: `c_extLinear` (M_E =
  circ(2 M4, M4, M4)), `c_intLinear` (M_I = diag(DIAG) + 1), `c_extRound`, `c_intRound`.
* The lazy lanes are congruent mod p to the same layers: `lz_ext`, `lz_int`, `lz_exp7`,
  `lz_arc`, from the laws proved in `examples/poseidon2_lazy.clv` (`extLinearAdd_spec`,
  `intRound_spec`, `exp7Raw_spec`, `addRoundConstant_spec`, `row_spec`).
* The step theorems `stepE` and `stepI`: if the canonical state is normalized and the lazy
  state projects to it plus the current round's constants, both round bodies succeed, the new
  canonical state is normalized, and the new lazy state projects to it plus the next round's
  constants. `loopSimulation` lifts them to the loops (canonical rounds 0..2 / 0..20 against
  lazy rounds 1..3 / 1..21); the phase boundaries (the fourth initial round with the first
  internal constant, the last internal round with constant 0 and the separate terminal
  constant addition, the last terminal round with the zero constants) are applied directly.
* `permute_equiv`: for every canonical state both permutations succeed through all 4 + 22 + 4
  rounds and every lazy lane is congruent mod p to the canonical lane (so `canon` of it, what the
  lazy exports return, is the canonical lane).
-/

set_option linter.unusedSimpArgs false

namespace Canonical

/-- `reduce128` of the canonical model is `(hi * 2^64 + lo) mod p` for every input (the proof of
`reduce128_spec` in `examples/goldilocks_laws.clv`, whose FIELD block is the same code). -/
theorem p2_reduce128_spec (lo hi : UInt64) :
    (show Except Trap Bool from do
      let _t0 ← (reduce128 lo hi)
      pure ((_t0.toBitVec.setWidth 128) == ((((hi.toBitVec.setWidth 128) <<< (64#128)) |||
        (lo.toBitVec.setWidth 128)) % (P.toBitVec.setWidth 128)))) = Except.ok true := by
  -- the 128-bit value hi:lo as a sum (no bv_decide: keeps the proof kernel-checked)
  have hc : ∀ hi lo : UInt64, ((hi.toBitVec.setWidth 128) <<< (64#128)) ||| (lo.toBitVec.setWidth 128)
      = (hi.toBitVec.setWidth 128) <<< 64 + lo.toBitVec.setWidth 128 := by
    intro hi lo
    have hh := hi.toNat_lt
    have hl := lo.toNat_lt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.shiftLeft_eq', BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    have hh' : hi.toNat % 340282366920938463463374607431768211456 = hi.toNat := by omega
    have hl' : lo.toNat % 340282366920938463463374607431768211456 = lo.toNat := by omega
    have hs : hi.toNat <<< 64 % 340282366920938463463374607431768211456 = hi.toNat <<< 64 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [hh', hl', hs, ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]; omega
  rw [hc]; clear hc
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  -- 2^64 = EPSILON and 2^96 = -1 (mod p): fold hi * 2^64 + lo to a value below 3p
  have hkey : ∀ X, X = hi.toNat * 18446744073709551616 + lo.toNat →
      X % 18446744069414584321 = (lo.toNat + hi.toNat % 4294967296 * 4294967295
        + 18446744069414584321 - hi.toNat / 4294967296) % 18446744069414584321 := by
    intro X hX
    have h : X + 18446744069414584321 = (lo.toNat + hi.toNat % 4294967296 * 4294967295
        + 18446744069414584321 - hi.toNat / 4294967296)
        + 18446744069414584321 * (hi.toNat / 4294967296 * 4294967297 + hi.toNat % 4294967296) := by
      omega
    rw [← Nat.add_mod_right, h, Nat.add_mul_mod_self_left]
  have hP : P.toNat = 18446744069414584321 := rfl
  have hE : EPSILON.toNat = 4294967295 := rfl
  have hand : ∀ x : Nat, x &&& 4294967295 = x % 4294967296 :=
    fun x => Nat.and_two_pow_sub_one_eq_mod x 32
  unfold reduce128 canon U64.subC U64.addC
  dsimp only
  repeat' (first | split | rw [except_ok_bind] | rw [except_error_bind] | rw [except_pure_ok])
  all_goals simp only [Except.ok.injEq, reduceCtorEq, beq_iff_eq, ← BitVec.toNat_inj,
    decide_eq_true_eq, BitVec.uaddOverflow, ge_iff_le, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul,
    UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_toBitVec, hP, hE, hand,
    BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reducePow,
    Nat.reduceMod] at *
  all_goals
    try rw [hkey _ (by omega)]
    have h1 : hi.toNat / 4294967296 < 4294967296 := by omega
    have h0 : hi.toNat % 4294967296 < 4294967296 := by omega
    clear hkey
    generalize hi.toNat / 4294967296 = H1 at *
    generalize hi.toNat % 4294967296 = H0 at *
    generalize lo.toNat = L at *
    clear hhi
    have hm1 : ∀ x : Nat, x < 18446744073709551616 → x % 18446744073709551616 = x :=
      fun x h => Nat.mod_eq_of_lt h
    have hm2 : ∀ x : Nat, 18446744073709551616 ≤ x → x < 36893488147419103232 →
        x % 18446744073709551616 = x - 18446744073709551616 := by
      intro x h1 h2; omega
    have hm3 : ∀ x : Nat, x < 340282366920938463463374607431768211456 →
        x % 340282366920938463463374607431768211456 = x :=
      fun x h => Nat.mod_eq_of_lt h
    have hfin : ∀ r m : Nat, r < 18446744069414584321 →
        L + H0 * 4294967295 + 18446744069414584321 - H1 = r + 18446744069414584321 * m →
        r = (L + H0 * 4294967295 + 18446744069414584321 - H1) % 18446744069414584321 := by
      intro r m hr hm
      rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have ht1 : H0 * 4294967295 ≤ 18446744065119617025 := by omega
    generalize H0 * 4294967295 = T1 at *
    try simp (disch := omega) only [hm1, hm2, hm3]
    first
      | omega
      | exact hfin _ 0 (by omega) (by omega)
      | exact hfin _ 1 (by omega) (by omega)
      | exact hfin _ 2 (by omega) (by omega)
      | exact hfin _ 3 (by omega) (by omega)

end Canonical

namespace Poseidon2

/-- The Goldilocks prime (a notation, so `omega` sees the literal). -/
local notation "p" => (18446744069414584321 : Nat)

theorem if_t {α : Sort u} {c : Prop} [Decidable c] {x y : α} (h : c) : (if c then x else y) = x := by simp [h]
theorem if_f {α : Sort u} {c : Prop} [Decidable c] {x y : α} (h : ¬ c) : (if c then x else y) = y := by simp [h]

theorem cP : Canonical.P.toNat = p := rfl
theorem cE : Canonical.EPSILON.toNat = 4294967295 := rfl

/-- The canonical word of a residue. -/
def fe (n : Nat) : UInt64 := UInt64.ofNat (n % p)

theorem fe_toNat (n : Nat) : (fe n).toNat = n % p := by
  unfold fe; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

theorem fe_congr {n m : Nat} (h : n % p = m % p) : fe n = fe m := by unfold fe; rw [h]

theorem fe_lt (n : Nat) : (fe n).toNat < p := by rw [fe_toNat]; exact Nat.mod_lt _ (by decide)

theorem c_canon (x : UInt64) : Canonical.canon x = .ok (fe x.toNat) := by
  have hx := x.toNat_lt
  unfold Canonical.canon
  by_cases h : x ≥ Canonical.P
  · have h' : 18446744069414584321 ≤ x.toNat := by rw [ge_iff_le, UInt64.le_iff_toNat_le, cP] at h; exact h
    simp only [h, decide_true, ite_true, Canonical.U64.subC]
    rw [if_f (by rw [UInt64.lt_iff_toNat_lt, cP]; omega)]
    simp only [Canonical.except_ok_bind, Canonical.except_pure_ok, Except.ok.injEq]
    apply UInt64.toNat_inj.mp
    rw [fe_toNat, UInt64.toNat_sub_of_le _ _ h, cP]
    omega
  · have h' : x.toNat < 18446744069414584321 := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, cP] at h; omega
    simp only [h, decide_false, Bool.false_eq_true, ite_false, Canonical.except_pure_ok, Except.ok.injEq]
    apply UInt64.toNat_inj.mp
    rw [fe_toNat]; omega

theorem c_add (a b : UInt64) (ha : a.toNat < p) (hb : b.toNat < p) :
    Canonical.add a b = .ok (fe (a.toNat + b.toNat)) := by
  unfold Canonical.add
  by_cases hc : a + b < a
  · have hc' : 18446744073709551616 ≤ a.toNat + b.toNat := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hc; omega
    have hs : (a + b).toNat = a.toNat + b.toNat - 18446744073709551616 := by rw [UInt64.toNat_add]; omega
    have ho : Canonical.U64.addC (a + b) Canonical.EPSILON = .ok (a + b + Canonical.EPSILON) := by
      simp only [Canonical.U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec, hs, cE]
      exact if_f (by simp only [decide_eq_true_eq]; omega)
    simp only [hc, decide_true, ite_true, ho, Canonical.except_ok_bind, Canonical.except_pure_ok,
      Except.ok.injEq]
    apply UInt64.toNat_inj.mp
    rw [fe_toNat, UInt64.toNat_add, hs, cE]
    omega
  · have hc' : a.toNat + b.toNat < 18446744073709551616 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hc; omega
    simp only [hc, decide_false, Bool.false_eq_true, ite_false, c_canon, Canonical.except_ok_bind,
      Canonical.except_pure_ok, Except.ok.injEq]
    congr 1
    rw [UInt64.toNat_add]; omega


theorem c_reduce128 (lo hi : UInt64) :
    Canonical.reduce128 lo hi = .ok (fe (hi.toNat * 18446744073709551616 + lo.toNat)) := by
  have h := Canonical.p2_reduce128_spec lo hi
  have hh := hi.toNat_lt
  have hl := lo.toNat_lt
  cases e : Canonical.reduce128 lo hi with
  | error t => rw [e] at h; exact absurd h (by intro h'; cases h')
  | ok r =>
    rw [e] at h
    simp only [Canonical.except_ok_bind, Canonical.except_pure_ok, Except.ok.injEq, beq_iff_eq] at h
    have hn := congrArg BitVec.toNat h
    have hr := r.toNat_lt
    simp only [BitVec.shiftLeft_eq', BitVec.toNat_setWidth, UInt64.toNat_toBitVec, BitVec.toNat_umod,
      BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, cP] at hn
    congr 1
    apply UInt64.toNat_inj.mp
    rw [fe_toNat]
    have h1 : hi.toNat % 2 ^ 128 = hi.toNat := Nat.mod_eq_of_lt (by omega)
    have h2 : lo.toNat % 2 ^ 128 = lo.toNat := Nat.mod_eq_of_lt (by omega)
    have h3 : r.toNat % 2 ^ 128 = r.toNat := Nat.mod_eq_of_lt (by omega)
    have h4 : (18446744069414584321 : Nat) % 2 ^ 128 = 18446744069414584321 := by decide
    have h5 : hi.toNat * 2 ^ 64 % 2 ^ 128 = hi.toNat * 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
    simp only [h1, h2, h3, h4, Nat.reduceMod, Nat.reducePow] at hn
    rw [Nat.mod_eq_of_lt (show hi.toNat * 18446744073709551616 < 340282366920938463463374607431768211456 by omega),
      Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (show lo.toNat < 2 ^ 64 by omega)] at hn
    rw [hn]; congr 1; omega

theorem c_mul (a b : UInt64) : Canonical.mul a b = .ok (fe (a.toNat * b.toNat)) := by
  unfold Canonical.mul
  rw [c_reduce128]
  congr 2
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hab : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' ha hb; simpa using this
  simp only [Canonical.U64.mulHi, UInt64.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_mul,
    BitVec.toNat_setWidth, UInt64.toNat_toBitVec, UInt64.toNat_mul, Nat.shiftRight_eq_div_pow]
  have ha' : a.toNat % 2 ^ 128 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb' : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha', hb', Nat.mod_eq_of_lt hab]
  generalize a.toNat * b.toNat = n at *
  omega

theorem c_exp7 (x : UInt64) : Canonical.exp7 x = .ok (fe (x.toNat ^ 7)) := by
  unfold Canonical.exp7
  simp only [c_mul, Canonical.except_ok_bind, fe_toNat]
  congr 1
  apply fe_congr
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mod]
  congr 1
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl


/-- Lane `i` of a state, as a number. -/
def L (v : Vector UInt64 12) (i : Nat) : Nat := (Canonical.idxU v i).toNat

/-- Every lane is canonical. -/
abbrev Canon (v : Vector UInt64 12) : Prop := ∀ i, i < 12 → L v i < p

theorem canon_idx (v : Vector UInt64 12) (h : Canon v) (i : Nat) (hi : i < 12) :
    (Canonical.idxU v i).toNat < p := h i hi

theorem canon_get (v : Vector UInt64 12) (h : Canon v) (i : Nat) (hi : i < 12) : (v[i]'hi).toNat < p := by
  have := h i hi; simp only [L, Canonical.idxU, hi, dite_true] at this; exact this

theorem forR {β : Type} (r : Canonical.Range32) (x : β) (f : UInt32 → β → Except Canonical.Trap (ForInStep β)) :
    forIn r x f = Canonical.loopNat r.lo.toNat (r.hi.toNat - r.lo.toNat) x (fun i b => f (UInt32.ofNat i) b) := rfl

/-- The canonical state whose lane `i` is `f i mod p`. -/
def mkV (f : Nat → Nat) : Vector UInt64 12 := Vector.ofFn (fun i => fe (f i.val))

theorem L_mkV (f : Nat → Nat) (i : Nat) (hi : i < 12) : L (mkV f) i = f i % p := by
  simp only [L, mkV, Canonical.idxU, hi, dite_true, Vector.getElem_ofFn, fe_toNat]

theorem canon_mkV (f : Nat → Nat) : Canon (mkV f) := fun i hi => by rw [L_mkV f i hi]; exact Nat.mod_lt _ (by decide)

theorem get_mkV (f : Nat → Nat) (i : Nat) (hi : i < 12) : (mkV f)[i] = fe (f i) := by
  simp only [mkV, Vector.getElem_ofFn]

/-- Two states are equal when their lanes are. -/
theorem vec_ext (v w : Vector UInt64 12) (h : ∀ i, i < 12 → L v i = L w i) : v = w := by
  apply Vector.ext; intro i hi
  have := h i hi
  simp only [L, Canonical.idxU, hi, dite_true] at this
  exact UInt64.toNat_inj.mp this

theorem eq_mkV (v : Vector UInt64 12) (f : Nat → Nat) (h : ∀ i, i < 12 → L v i = f i % p) : v = mkV f :=
  vec_ext _ _ fun i hi => by rw [h i hi, L_mkV f i hi]

theorem L_vset (v : Vector UInt64 12) (k i : Nat) (x : UInt64) :
    L (Canonical.vset v k x) i = if k = i ∧ i < 12 then x.toNat else L v i := by
  unfold L; rw [Canonical.idxU_vset]; split <;> rfl

/-- A canonical `for` loop over lanes `[0, n)` whose body writes lane `k` once, with a value
whose number is `G k` (it may read lane `k` and later lanes, which still hold their start values). -/
theorem c_lane_loop (n : Nat) (_hn : n ≤ 12) (s : Vector UInt64 12) (G : Nat → Nat)
    (f : Nat → Vector UInt64 12 → Except Canonical.Trap (ForInStep (Vector UInt64 12)))
    (hf : ∀ k b, k < n → (∀ j, k ≤ j → j < 12 → L b j = L s j) →
      ∃ y, f k b = .ok (.yield (Canonical.vset b k y)) ∧ y.toNat = G k) :
    ∃ t, Canonical.loopNat 0 n s f = .ok t ∧ ∀ i, i < 12 → L t i = if i < n then G i else L s i := by
  have gen : ∀ m b, m ≤ n → (∀ j, j < 12 → L b j = if j < n - m then G j else L s j) →
      ∃ t, Canonical.loopNat (n - m) m b f = .ok t ∧ ∀ i, i < 12 → L t i = if i < n then G i else L s i := by
    intro m
    induction m with
    | zero => intro b _ hb; exact ⟨b, rfl, fun i hi => by simpa using hb i hi⟩
    | succ m ih =>
      intro b hm hb
      have hk : n - (m + 1) < n := by omega
      have hrest : ∀ j, n - (m + 1) ≤ j → j < 12 → L b j = L s j := by
        intro j h1 h2; rw [hb j h2]; rw [if_f (by omega)]
      obtain ⟨y, hy, hyv⟩ := hf _ b hk hrest
      obtain ⟨t, ht, hti⟩ := ih (Canonical.vset b (n - (m + 1)) y) (by omega) (by
          intro j hj
          rw [L_vset]
          by_cases hjk : n - (m + 1) = j
          · subst hjk; rw [if_t ⟨rfl, hj⟩, if_t (by omega), hyv]
          · rw [if_f (fun h => hjk h.1), hb j hj]
            by_cases h1 : j < n - (m + 1)
            · rw [if_t h1, if_t (by omega)]
            · rw [if_f h1, if_f (by omega)])
      refine ⟨t, ?_, hti⟩
      rw [Canonical.loopNat, hy, Canonical.except_ok_bind]
      rw [show n - (m + 1) + 1 = n - m by omega]
      exact ht
  obtain ⟨t, ht, hti⟩ := gen n s (Nat.le_refl n) (fun j _ => by rw [if_f (by omega)])
  rw [Nat.sub_self] at ht
  exact ⟨t, ht, hti⟩

/-- Output `k` of the 4x4 block M4 of the Poseidon2 paper on block `b` of the lanes `x`. -/
def m4 (x : Nat → Nat) (b k : Nat) : Nat :=
  if k = 0 then 2 * x (4 * b) + 3 * x (4 * b + 1) + x (4 * b + 2) + x (4 * b + 3)
  else if k = 1 then x (4 * b) + 2 * x (4 * b + 1) + 3 * x (4 * b + 2) + x (4 * b + 3)
  else if k = 2 then x (4 * b) + x (4 * b + 1) + 2 * x (4 * b + 2) + 3 * x (4 * b + 3)
  else 3 * x (4 * b) + x (4 * b + 1) + x (4 * b + 2) + 2 * x (4 * b + 3)

/-- Lane `i` of the external linear layer M_E = circ(2 M4, M4, M4), exact. -/
def extN (x : Nat → Nat) (i : Nat) : Nat :=
  m4 x (i / 4) (i % 4) + (m4 x 0 (i % 4) + m4 x 1 (i % 4) + m4 x 2 (i % 4))

/-- The simp set that evaluates a canonical-model body on a canonical state. -/
macro "c_eval" s:term "," hs:term : tactic => `(tactic|
  simp (config := {decide := true}) (disch := first | exact fe_lt _ | exact canon_get $s $hs _ _) only [
    Canonical.idxC, Canonical.idxU, Canonical.U32.addC, Canonical.U32.mulC, Canonical.chkIdx, Canonical.vset,
    c_add, c_exp7, c_mul, BitVec.uaddOverflow, BitVec.umulOverflow, UInt32.toNat_toBitVec, UInt32.reduceToNat,
    Nat.reduceAdd, Nat.reduceMul, dite_true, ite_true, ite_false, decide_false, Canonical.except_ok_bind, Canonical.except_pure_ok,
    UInt32.reduceAdd, UInt32.reduceMul, Bool.false_eq_true, fe_toNat, UInt32.reduceOfNat])

theorem c_mat4 (s : Vector UInt64 12) (hs : Canon s) (b : Nat) (hb : b < 3) :
    ∃ t, Canonical.mat4 s (UInt32.ofNat (4 * b)) = .ok t ∧
      ∀ i, i < 12 → L t i = if i / 4 = b then m4 (L s) b (i % 4) % p else L s i := by
  have g := canon_get s hs
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
  · unfold Canonical.mat4
    c_eval s, hs
    refine ⟨_, rfl, ?_⟩
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp (config := {decide := true}) only [L, m4, Canonical.idxU, dite_true, Vector.getElem_set_self,
        Vector.getElem_set_ne, ne_eq, fe_toNat, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        ite_true, ite_false]
      try omega

theorem c_bind_of {α β : Type} {x : Except Canonical.Trap α} {k : α → Except Canonical.Trap β}
    {r : Except Canonical.Trap β} (P : α → Prop) (hx : ∃ a, x = .ok a ∧ P a) (hk : ∀ a, P a → k a = r) :
    x >>= k = r := by
  obtain ⟨a, rfl, h⟩ := hx; exact hk a h

theorem canon_of_L (v : Vector UInt64 12) (h : ∀ i, i < 12 → L v i < p) : Canon v := h

theorem idxU_lt (v : Vector UInt64 12) (hv : Canon v) (i : Nat) (hi : i < 12) : (Canonical.idxU v i).toNat < p := hv i hi

/-- Twelve cases of a lane index. -/
theorem lane12 (i : Nat) (hi : i < 12) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega

theorem idx4_0 (a b c d : UInt64) : Canonical.idxU (#v[a, b, c, d] : Vector UInt64 4) 0 = a := rfl
theorem idx4_1 (a b c d : UInt64) : Canonical.idxU (#v[a, b, c, d] : Vector UInt64 4) 1 = b := rfl
theorem idx4_2 (a b c d : UInt64) : Canonical.idxU (#v[a, b, c, d] : Vector UInt64 4) 2 = c := rfl
theorem idx4_3 (a b c d : UInt64) : Canonical.idxU (#v[a, b, c, d] : Vector UInt64 4) 3 = d := rfl

theorem c_extLinear (s : Vector UInt64 12) (hs : Canon s) :
    Canonical.extLinear s = .ok (mkV (extN (L s))) := by
  obtain ⟨t1, h1, l1⟩ := c_mat4 s hs 0 (by decide)
  have c1 : Canon t1 := fun i hi => by rw [l1 i hi]; split <;> first | exact Nat.mod_lt _ (by decide) | exact hs i hi
  obtain ⟨t2, h2, l2⟩ := c_mat4 t1 c1 1 (by decide)
  have c2 : Canon t2 := fun i hi => by rw [l2 i hi]; split <;> first | exact Nat.mod_lt _ (by decide) | exact c1 i hi
  obtain ⟨t3, h3, l3⟩ := c_mat4 t2 c2 2 (by decide)
  have c3 : Canon t3 := fun i hi => by rw [l3 i hi]; split <;> first | exact Nat.mod_lt _ (by decide) | exact c2 i hi
  -- lane i of t3 is lane i of M4 on its own block
  have m1 : ∀ k, m4 (L t1) 1 k = m4 (L s) 1 k := by
    intro k; simp only [m4, l1 _ (by omega : 4 * 1 < 12), l1 _ (by omega : 4 * 1 + 1 < 12),
      l1 _ (by omega : 4 * 1 + 2 < 12), l1 _ (by omega : 4 * 1 + 3 < 12)]; simp
  have m2 : ∀ k, m4 (L t2) 2 k = m4 (L s) 2 k := by
    intro k; simp only [m4, l2 _ (by omega : 4 * 2 < 12), l2 _ (by omega : 4 * 2 + 1 < 12),
      l2 _ (by omega : 4 * 2 + 2 < 12), l2 _ (by omega : 4 * 2 + 3 < 12),
      l1 _ (by omega : 4 * 2 < 12), l1 _ (by omega : 4 * 2 + 1 < 12),
      l1 _ (by omega : 4 * 2 + 2 < 12), l1 _ (by omega : 4 * 2 + 3 < 12)]; simp
  have y : ∀ i, i < 12 → L t3 i = m4 (L s) (i / 4) (i % 4) % p := by
    intro i hi
    rw [l3 i hi]
    rcases lane12 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false, reduceCtorEq, m2, l2 _ (by decide : (0:Nat) < 12),
        l2 _ (by decide : (1:Nat) < 12), l2 _ (by decide : (2:Nat) < 12), l2 _ (by decide : (3:Nat) < 12),
        l2 _ (by decide : (4:Nat) < 12), l2 _ (by decide : (5:Nat) < 12), l2 _ (by decide : (6:Nat) < 12),
        l2 _ (by decide : (7:Nat) < 12), m1, l1 _ (by decide : (0:Nat) < 12), l1 _ (by decide : (1:Nat) < 12),
        l1 _ (by decide : (2:Nat) < 12), l1 _ (by decide : (3:Nat) < 12)]
  have h1' : Canonical.mat4 s 0 = .ok t1 := h1
  have h2' : Canonical.mat4 t1 4 = .ok t2 := h2
  have h3' : Canonical.mat4 t2 8 = .ok t3 := h3
  unfold Canonical.extLinear
  simp (disch := first | exact fe_lt _ | (apply canon_idx t3 c3; decide)) only [h1', h2', h3', Canonical.except_ok_bind,
    c_add, forR, UInt32.reduceToNat, Nat.sub_zero, fe_toNat]
  let sumN (k : Nat) : Nat := ((L t3 k + L t3 (4 + k)) % p + L t3 (8 + k)) % p
  refine c_bind_of (fun t => ∀ i, i < 12 → L t i = if i < 12 then (L t3 i + sumN (i % 4)) % p else L t3 i)
    (c_lane_loop 12 (by decide) t3 _ _ ?_) ?_
  · intro k b hk hb
    have hk' : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
    have hk4 : (UInt32.ofNat k % 4).toNat = k % 4 := by rw [UInt32.toNat_mod, hk']; rfl
    have hbk : (Canonical.idxU b k).toNat = L t3 k := hb k (Nat.le_refl k) hk
    simp only [hk', hk4]
    have hlt : ∀ x : Nat, (fe x).toNat < p := fe_lt
    have hb3 : (Canonical.idxU b k).toNat < p := by rw [hbk]; exact c3 k hk
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h4 | h4 | h4 | h4 <;>
    · simp only [h4, idx4_0, idx4_1, idx4_2, idx4_3]
      rw [c_add _ _ hb3 (fe_lt _)]
      refine ⟨_, rfl, ?_⟩
      simp only [fe_toNat, sumN, L, Canonical.idxU] at hbk ⊢
      rw [hbk]
  · intro t ht
    simp only [Canonical.except_pure_ok, Except.ok.injEq]
    apply eq_mkV
    intro i hi
    rw [ht i hi, if_t hi]
    simp only [sumN]
    rcases lane12 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [extN, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, y _ (by decide : (0:Nat) < 12),
        y _ (by decide : (1:Nat) < 12), y _ (by decide : (2:Nat) < 12), y _ (by decide : (3:Nat) < 12),
        y _ (by decide : (4:Nat) < 12), y _ (by decide : (5:Nat) < 12), y _ (by decide : (6:Nat) < 12),
        y _ (by decide : (7:Nat) < 12), y _ (by decide : (8:Nat) < 12), y _ (by decide : (9:Nat) < 12),
        y _ (by decide : (10:Nat) < 12), y _ (by decide : (11:Nat) < 12)]
      omega

/-- `DIAG[i]` as a number. -/
def Dg (i : Nat) : Nat := (Canonical.idxU Canonical.DIAG i).toNat

/-- The sum of the twelve lanes. -/
def sum12 (x : Nat → Nat) : Nat :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11

/-- Lane `i` of the internal linear layer M_I = diag(DIAG) + 1, exact. -/
def intN (x : Nat → Nat) (i : Nat) : Nat := x i * Dg i + sum12 x

/-- `x i + x (i + 1) + ... + x (i + n - 1)`. -/
def rsum (x : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x i + rsum x (i + 1) n

/-- A canonical `for` loop over `[i, i + n)` that adds lane `k` of `s` to a running sum. -/
theorem c_fold_add (s : Vector UInt64 12) (i n : Nat) (a : UInt64) (ha : a.toNat < p)
    (f : Nat → UInt64 → Except Canonical.Trap (ForInStep UInt64))
    (hf : ∀ k b, i ≤ k → k < i + n → b.toNat < p → f k b = .ok (.yield (fe (b.toNat + L s k)))) :
    ∃ t, Canonical.loopNat i n a f = .ok t ∧ t.toNat = (a.toNat + rsum (L s) i n) % p := by
  induction n generalizing i a with
  | zero => exact ⟨a, rfl, by simp only [rsum, Nat.add_zero]; omega⟩
  | succ n ih =>
    obtain ⟨t, ht, htv⟩ := ih (i + 1) (fe (a.toNat + L s i)) (fe_lt _)
      (fun k b h1 h2 hb => hf k b (by omega) (by omega) hb)
    refine ⟨t, ?_, ?_⟩
    · rw [Canonical.loopNat, hf i a (Nat.le_refl i) (by omega) ha, Canonical.except_ok_bind]; exact ht
    · rw [htv, fe_toNat, rsum]; omega

theorem c_intLinear (s : Vector UInt64 12) (hs : Canon s) :
    Canonical.intLinear s = .ok (mkV (intN (L s))) := by
  unfold Canonical.intLinear
  simp only [forR, UInt32.reduceToNat, Nat.reduceSub]
  apply c_bind_of (fun t => t.toNat = sum12 (L s) % p)
  · obtain ⟨t, ht, htv⟩ := c_fold_add s 1 11 (Canonical.idxU s 0) (hs 0 (by decide))
      (fun i b => do
        let _t0 ← Canonical.add b (Canonical.idxU s (UInt32.ofNat i).toNat)
        pure (ForInStep.yield _t0)) (by
      intro k b h1 h2 hb
      have hk' : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
      try dsimp only
      rw [hk', c_add _ _ hb (hs k (by omega))]
      rfl)
    refine ⟨t, ht, ?_⟩
    rw [htv]
    simp only [rsum, sum12, Nat.reduceAdd, Nat.add_zero]
    congr 1
    simp only [L]
    omega
  intro acc hacc
  have hacc' : acc.toNat < p := by rw [hacc]; exact Nat.mod_lt _ (by decide)
  apply c_bind_of (fun t => ∀ i, i < 12 → L t i = if i < 12 then ((L s i * Dg i) % p + acc.toNat) % p else L s i)
  · refine c_lane_loop 12 (by decide) s _ _ ?_
    intro k b hk hb
    have hk' : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
    have hbk : Canonical.idxU b k = Canonical.idxU s k := UInt64.toNat_inj.mp (hb k (Nat.le_refl k) hk)
    simp only [hk', hbk, c_mul, Canonical.except_ok_bind]
    rw [c_add _ _ (fe_lt _) hacc']
    exact ⟨_, rfl, by rw [fe_toNat, fe_toNat]; rfl⟩
  intro t ht
  simp only [Canonical.except_pure_ok, Except.ok.injEq]
  apply eq_mkV
  intro i hi
  rw [ht i hi, if_t hi, hacc, intN]
  simp only [Nat.add_mod_mod, Nat.mod_add_mod]

/-- The external layer respects congruence mod p lane by lane. -/
theorem extN_congr (u v : Nat → Nat) (h : ∀ j, j < 12 → u j % p = v j % p) (i : Nat) (hi : i < 12) :
    extN u i % p = extN v i % p := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  have h9 := h 9 (by decide); have h10 := h 10 (by decide); have h11 := h 11 (by decide)
  rcases lane12 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [extN, m4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.reduceAdd, ite_true, ite_false, Nat.zero_add, Nat.mul_zero, Nat.add_zero] <;> omega

theorem sum12_congr (u v : Nat → Nat) (h : ∀ j, j < 12 → u j % p = v j % p) : sum12 u % p = sum12 v % p := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  have h9 := h 9 (by decide); have h10 := h 10 (by decide); have h11 := h 11 (by decide)
  simp only [sum12]; omega

theorem intN_congr (u v : Nat → Nat) (h : ∀ j, j < 12 → u j % p = v j % p) (i : Nat) (hi : i < 12) :
    intN u i % p = intN v i % p := by
  simp only [intN]
  rw [Nat.add_mod, Nat.mul_mod, h i hi, ← Nat.mul_mod, sum12_congr u v h, ← Nat.add_mod]

theorem mkV_congr (f g : Nat → Nat) (h : ∀ i, i < 12 → f i % p = g i % p) : mkV f = mkV g :=
  vec_ext _ _ fun i hi => by rw [L_mkV f i hi, L_mkV g i hi, h i hi]

/-- Round constant `j` of a table, as a number. -/
def RC {n : Nat} (t : Vector UInt64 n) (j : Nat) : Nat := (Canonical.idxU t j).toNat

theorem rc_initial_lt : ∀ j, j < 48 → RC Canonical.INITIAL_RC j < p := by decide
theorem rc_terminal_lt : ∀ j, j < 48 → RC Canonical.TERMINAL_RC j < p := by decide
theorem rc_internal_lt : ∀ j, j < 22 → RC Canonical.INTERNAL_RC j < p := by decide

theorem c_rc_index (r k : Nat) (hr : r < 4) (hk : k < 12) :
    Canonical.U32.mulC (UInt32.ofNat r) 12 = .ok (UInt32.ofNat (12 * r)) ∧
    Canonical.U32.addC (UInt32.ofNat (12 * r)) (UInt32.ofNat k) = .ok (UInt32.ofNat (12 * r + k)) ∧
    (UInt32.ofNat (12 * r + k)).toNat = 12 * r + k := by
  have e1 : (UInt32.ofNat r).toNat = r := by rw [UInt32.toNat_ofNat']; omega
  have e2 : (UInt32.ofNat (12 * r)).toNat = 12 * r := by rw [UInt32.toNat_ofNat']; omega
  have e3 : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
  refine ⟨?_, ?_, by rw [UInt32.toNat_ofNat']; omega⟩
  · simp only [Canonical.U32.mulC, BitVec.umulOverflow, UInt32.toNat_toBitVec, e1, UInt32.reduceToNat]
    rw [if_f (by simp only [decide_eq_true_eq]; omega)]
    congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.toNat_mul, e1, e2]; simp only [UInt32.reduceToNat]; try omega
  · simp only [Canonical.U32.addC, BitVec.uaddOverflow, UInt32.toNat_toBitVec, e2, e3]
    rw [if_f (by simp only [decide_eq_true_eq]; omega)]
    congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add, e2, e3, UInt32.toNat_ofNat']; try omega

theorem c_extRound (s : Vector UInt64 12) (hs : Canon s) (rc : Vector UInt64 48)
    (hrc : ∀ j, j < 48 → RC rc j < p) (r : Nat) (hr : r < 4) :
    Canonical.extRound s rc (UInt32.ofNat r) = .ok (mkV (extN (fun i => ((L s i + RC rc (12 * r + i)) % p) ^ 7))) := by
  unfold Canonical.extRound
  simp only [forR, UInt32.reduceToNat, Nat.sub_zero]
  apply c_bind_of (fun t => ∀ i, i < 12 → L t i =
    if i < 12 then ((L s i + RC rc (12 * r + i)) % p) ^ 7 % p else L s i)
  · refine c_lane_loop 12 (by decide) s _ _ ?_
    intro k b hk hb
    obtain ⟨m1, m2, m3⟩ := c_rc_index r k hr hk
    have hk' : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
    have hbk : Canonical.idxU b k = Canonical.idxU s k := UInt64.toNat_inj.mp (hb k (Nat.le_refl k) hk)
    have hidx : Canonical.idxC rc (12 * r + k) = .ok (Canonical.idxU rc (12 * r + k)) := by
      simp only [Canonical.idxC, Canonical.idxU, (by omega : 12 * r + k < 48), dite_true]
    try dsimp only
    rw [hk', hbk, m1, Canonical.except_ok_bind, m2, Canonical.except_ok_bind, m3, hidx, Canonical.except_ok_bind,
      c_add _ _ (hs k hk) (hrc _ (by omega)), Canonical.except_ok_bind, c_exp7, Canonical.except_ok_bind]
    exact ⟨_, rfl, by rw [fe_toNat, fe_toNat]; simp only [L, RC]⟩
  intro t ht
  have ct : Canon t := fun i hi => by rw [ht i hi, if_t hi]; exact Nat.mod_lt _ (by decide)
  rw [c_extLinear t ct, Canonical.except_ok_bind, Canonical.except_pure_ok]
  apply congrArg Except.ok
  apply mkV_congr
  intro i hi
  apply extN_congr _ _ _ i hi
  intro j hj
  rw [ht j hj, if_t hj, Nat.mod_mod]

theorem c_intRound (s : Vector UInt64 12) (hs : Canon s) (r : Nat) (hr : r < 22) :
    Canonical.intRound s (UInt32.ofNat r) =
      .ok (mkV (intN (fun i => if i = 0 then ((L s 0 + RC Canonical.INTERNAL_RC r) % p) ^ 7 else L s i))) := by
  unfold Canonical.intRound
  have hr' : (UInt32.ofNat r).toNat = r := by rw [UInt32.toNat_ofNat']; omega
  have hidx : Canonical.idxC Canonical.INTERNAL_RC r = .ok (Canonical.idxU Canonical.INTERNAL_RC r) := by
    simp only [Canonical.idxC, Canonical.idxU, hr, dite_true]
  rw [hr', hidx, Canonical.except_ok_bind, c_add _ _ (hs 0 (by decide)) (rc_internal_lt r hr),
    Canonical.except_ok_bind, c_exp7, Canonical.except_ok_bind]
  dsimp only
  rw [c_intLinear _ (by intro i hi; rw [L_vset]; split; exact fe_lt _; exact hs i hi), Canonical.except_ok_bind,
    Canonical.except_pure_ok]
  apply congrArg Except.ok
  apply mkV_congr
  intro i hi
  apply intN_congr _ _ _ i hi
  intro j hj
  rw [L_vset]
  by_cases h0 : j = 0
  · subst h0; simp only [and_self, hj, ite_true, fe_toNat, Nat.mod_mod, L, RC]
  · rw [if_f (fun h => h0 h.1.symm), if_f h0]

/-! ### The lazy model -/

/-- Lane `i` of a lazy state, as a number (any word: lazy lanes are not canonical). -/
def LZ (v : Vector UInt64 12) (i : Nat) : Nat := (Lazy.idxU v i).toNat

theorem LZ_eq (v : Vector UInt64 12) (i : Nat) : LZ v i = L v i := rfl

theorem tables_eq : Lazy.INITIAL_RC = Canonical.INITIAL_RC ∧ Lazy.TERMINAL_RC = Canonical.TERMINAL_RC ∧
    Lazy.INTERNAL_RC = Canonical.INTERNAL_RC ∧ Lazy.DIAG = Canonical.DIAG := ⟨rfl, rfl, rfl, rfl⟩

theorem w128 (x : UInt64) : (x.toBitVec.setWidth 128).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, UInt64.toNat_toBitVec]; exact Nat.mod_eq_of_lt (by have := x.toNat_lt; omega)

theorem lP : Lazy.P.toNat = p := rfl

theorem lP128 : (Lazy.P.toBitVec.setWidth 128).toNat = p := by rw [w128, lP]

theorem bv_mul_small (a b : BitVec 128) (ha : a.toNat < 2 ^ 64) (hb : b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]; apply Nat.mod_eq_of_lt
  calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ 128 := by decide

theorem lz_exp7 (x : UInt64) : (Lazy.exp7Raw x).toNat % p = x.toNat ^ 7 % p := by
  have h := Lazy.exp7Raw_spec x
  simp only [beq_iff_eq] at h
  have hn := congrArg BitVec.toNat h
  have hx := x.toNat_lt
  have hP : (Lazy.P.toBitVec.setWidth 128) = BitVec.ofNat 128 p := by apply BitVec.eq_of_toNat_eq; rw [lP128]; rfl
  rw [hP] at hn
  have m : ∀ a : BitVec 128, (a % BitVec.ofNat 128 p).toNat = a.toNat % p := by
    intro a; rw [BitVec.toNat_umod]; rfl
  have mlt : ∀ a : BitVec 128, (a % BitVec.ofNat 128 p).toNat < 2 ^ 64 := by
    intro a; rw [m]; have := Nat.mod_lt a.toNat (show p > 0 by decide); omega
  have xw : (x.toBitVec.setWidth 128).toNat < 2 ^ 64 := by rw [w128]; exact hx
  simp only [m, bv_mul_small _ _ (mlt _) xw, bv_mul_small _ _ xw xw, w128] at hn
  rw [hn]
  simp only [Nat.mod_mul_mod, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem lz_arc (a b : UInt64) (hb : b.toNat < p) : (Lazy.addRoundConstant a b).toNat % p = (a.toNat + b.toNat) % p := by
  have hb' : ¬ (b ≥ Lazy.P) := by rw [ge_iff_le, UInt64.le_iff_toNat_le, lP]; omega
  have h := Lazy.addRoundConstant_spec a b
  simp only [hb', decide_false, Bool.false_eq_true, ite_false, beq_iff_eq] at h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_umod, BitVec.toNat_umod, lP128, w128, BitVec.toNat_add, w128, w128] at hn
  have ha := a.toNat_lt
  rw [Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2 ^ 128 by omega)] at hn
  exact hn

theorem l_rc_index (r k : Nat) (hr : r < 4) (hk : k < 12) :
    Lazy.U32.mulC (UInt32.ofNat r) 12 = .ok (UInt32.ofNat (12 * r)) ∧
    Lazy.U32.addC (UInt32.ofNat (12 * r)) (UInt32.ofNat k) = .ok (UInt32.ofNat (12 * r + k)) ∧
    (UInt32.ofNat (12 * r + k)).toNat = 12 * r + k := by
  have e1 : (UInt32.ofNat r).toNat = r := by rw [UInt32.toNat_ofNat']; omega
  have e2 : (UInt32.ofNat (12 * r)).toNat = 12 * r := by rw [UInt32.toNat_ofNat']; omega
  have e3 : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
  refine ⟨?_, ?_, by rw [UInt32.toNat_ofNat']; omega⟩
  · simp only [Lazy.U32.mulC, BitVec.umulOverflow, UInt32.toNat_toBitVec, e1, UInt32.reduceToNat]
    rw [if_f (by simp only [decide_eq_true_eq]; omega)]
    congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.toNat_mul, e1, e2]; simp only [UInt32.reduceToNat]; try omega
  · simp only [Lazy.U32.addC, BitVec.uaddOverflow, UInt32.toNat_toBitVec, e2, e3]
    rw [if_f (by simp only [decide_eq_true_eq]; omega)]
    congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add, e2, e3, UInt32.toNat_ofNat']; try omega

theorem lz_row (t : Vector UInt64 48) (r : Nat) (hr : r < 4) :
    ∃ v, Lazy.row t (UInt32.ofNat r) = .ok v ∧ ∀ i, i < 12 → LZ v i = (Lazy.idxU t (12 * r + i)).toNat := by
  have hr4 : ¬ (UInt32.ofNat r ≥ 4) := by
    rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat']; simp only [UInt32.reduceToNat]; omega
  cases hv : Lazy.row t (UInt32.ofNat r) with
  | error e =>
    have h := Lazy.row_spec t (UInt32.ofNat r) 0
    simp only [hr4, decide_false, Bool.false_eq_true, ite_false, hv, Lazy.except_error_bind] at h
    simp at h
  | ok v =>
    refine ⟨v, rfl, fun i hi => ?_⟩
    have h := Lazy.row_spec t (UInt32.ofNat r) (UInt32.ofNat i)
    have hi4 : ¬ (UInt32.ofNat i ≥ 12) := by
      rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat']; simp only [UInt32.reduceToNat]; omega
    have hi' : (UInt32.ofNat i).toNat = i := by rw [UInt32.toNat_ofNat']; omega
    obtain ⟨m1, m2, m3⟩ := l_rc_index r i hr hi
    have e1 : Lazy.idxC v i = .ok (Lazy.idxU v i) := by simp only [Lazy.idxC, Lazy.idxU, hi, dite_true]
    have e2 : Lazy.idxC t (12 * r + i) = .ok (Lazy.idxU t (12 * r + i)) := by
      simp only [Lazy.idxC, Lazy.idxU, (by omega : 12 * r + i < 48), dite_true]
    simp only [hr4, hi4, decide_false, Bool.false_eq_true, ite_false, hv, hi', Lazy.except_ok_bind, e1, m1, m2, m3,
      e2, Lazy.except_pure_ok, Except.ok.injEq, beq_iff_eq] at h
    simp only [LZ, h]

/-- Row-major M4 of the Poseidon2 paper. -/
def M4n (m : Nat) : Nat := [2, 3, 1, 1, 1, 2, 3, 1, 1, 1, 2, 3, 3, 1, 1, 2].getD m 0

/-- Coefficient `(i, j)` of M_E = circ(2 M4, M4, M4). -/
def meN (i j : Nat) : Nat := (if i / 4 = j / 4 then 2 else 1) * M4n ((i % 4) * 4 + j % 4)

/-- The lazy model's `meCoef`, evaluated (`decide`). -/
theorem meC : ∀ k, k < 12 →
      (Lazy.meCoef (UInt32.ofNat k) (0 : UInt32)).toNat = meN k 0 ∧
      (Lazy.meCoef (UInt32.ofNat k) (1 : UInt32)).toNat = meN k 1 ∧
      (Lazy.meCoef (UInt32.ofNat k) (2 : UInt32)).toNat = meN k 2 ∧
      (Lazy.meCoef (UInt32.ofNat k) (3 : UInt32)).toNat = meN k 3 ∧
      (Lazy.meCoef (UInt32.ofNat k) (4 : UInt32)).toNat = meN k 4 ∧
      (Lazy.meCoef (UInt32.ofNat k) (5 : UInt32)).toNat = meN k 5 ∧
      (Lazy.meCoef (UInt32.ofNat k) (6 : UInt32)).toNat = meN k 6 ∧
      (Lazy.meCoef (UInt32.ofNat k) (7 : UInt32)).toNat = meN k 7 ∧
      (Lazy.meCoef (UInt32.ofNat k) (8 : UInt32)).toNat = meN k 8 ∧
      (Lazy.meCoef (UInt32.ofNat k) (9 : UInt32)).toNat = meN k 9 ∧
      (Lazy.meCoef (UInt32.ofNat k) (10 : UInt32)).toNat = meN k 10 ∧
      (Lazy.meCoef (UInt32.ofNat k) (11 : UInt32)).toNat = meN k 11 := by
  decide

theorem bv_sum13 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 a : BitVec 128)
    (hc : c0.toNat ≤ 6 ∧ c1.toNat ≤ 6 ∧ c2.toNat ≤ 6 ∧ c3.toNat ≤ 6 ∧ c4.toNat ≤ 6 ∧ c5.toNat ≤ 6 ∧
      c6.toNat ≤ 6 ∧ c7.toNat ≤ 6 ∧ c8.toNat ≤ 6 ∧ c9.toNat ≤ 6 ∧ c10.toNat ≤ 6 ∧ c11.toNat ≤ 6)
    (hx : x0.toNat < 2 ^ 64 ∧ x1.toNat < 2 ^ 64 ∧ x2.toNat < 2 ^ 64 ∧ x3.toNat < 2 ^ 64 ∧ x4.toNat < 2 ^ 64 ∧
      x5.toNat < 2 ^ 64 ∧ x6.toNat < 2 ^ 64 ∧ x7.toNat < 2 ^ 64 ∧ x8.toNat < 2 ^ 64 ∧ x9.toNat < 2 ^ 64 ∧
      x10.toNat < 2 ^ 64 ∧ x11.toNat < 2 ^ 64) (ha : a.toNat < 2 ^ 64) :
    (c0 * x0 + c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4 + c5 * x5 + c6 * x6 + c7 * x7 + c8 * x8 + c9 * x9 + c10 * x10 + c11 * x11 + a).toNat = c0.toNat * x0.toNat + c1.toNat * x1.toNat + c2.toNat * x2.toNat + c3.toNat * x3.toNat + c4.toNat * x4.toNat + c5.toNat * x5.toNat + c6.toNat * x6.toNat + c7.toNat * x7.toNat + c8.toNat * x8.toNat + c9.toNat * x9.toNat + c10.toNat * x10.toNat + c11.toNat * x11.toNat + a.toNat := by
  obtain ⟨c0', c1', c2', c3', c4', c5', c6', c7', c8', c9', c10', c11'⟩ := hc
  obtain ⟨x0', x1', x2', x3', x4', x5', x6', x7', x8', x9', x10', x11'⟩ := hx
  have m : ∀ c x : BitVec 128, c.toNat ≤ 6 → x.toNat < 2 ^ 64 → (c * x).toNat = c.toNat * x.toNat ∧
      c.toNat * x.toNat ≤ 6 * 2 ^ 64 := by
    intro c x hc hx
    have : c.toNat * x.toNat ≤ 6 * 2 ^ 64 := Nat.mul_le_mul hc (by omega)
    exact ⟨by rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega), this⟩
  obtain ⟨e0, b0⟩ := m c0 x0 c0' x0'
  obtain ⟨e1, b1⟩ := m c1 x1 c1' x1'
  obtain ⟨e2, b2⟩ := m c2 x2 c2' x2'
  obtain ⟨e3, b3⟩ := m c3 x3 c3' x3'
  obtain ⟨e4, b4⟩ := m c4 x4 c4' x4'
  obtain ⟨e5, b5⟩ := m c5 x5 c5' x5'
  obtain ⟨e6, b6⟩ := m c6 x6 c6' x6'
  obtain ⟨e7, b7⟩ := m c7 x7 c7' x7'
  obtain ⟨e8, b8⟩ := m c8 x8 c8' x8'
  obtain ⟨e9, b9⟩ := m c9 x9 c9' x9'
  obtain ⟨e10, b10⟩ := m c10 x10 c10' x10'
  obtain ⟨e11, b11⟩ := m c11 x11 c11' x11'
  simp only [BitVec.toNat_add, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  generalize c0.toNat * x0.toNat = y0 at *
  generalize c1.toNat * x1.toNat = y1 at *
  generalize c2.toNat * x2.toNat = y2 at *
  generalize c3.toNat * x3.toNat = y3 at *
  generalize c4.toNat * x4.toNat = y4 at *
  generalize c5.toNat * x5.toNat = y5 at *
  generalize c6.toNat * x6.toNat = y6 at *
  generalize c7.toNat * x7.toNat = y7 at *
  generalize c8.toNat * x8.toNat = y8 at *
  generalize c9.toNat * x9.toNat = y9 at *
  generalize c10.toNat * x10.toNat = y10 at *
  generalize c11.toNat * x11.toNat = y11 at *
  omega

theorem meN_le : ∀ i, i < 12 → ∀ j, j < 12 → meN i j ≤ 6 := by decide

/-- Lane `k` of the lazy external layer: `M_E s + a` mod p. -/
theorem lz_ext (s a : Vector UInt64 12) (k : Nat) (hk : k < 12) :
    LZ (Lazy.extLinearAdd s a) k % p = (extN (LZ s) k + LZ a k) % p := by
  have h := Lazy.extLinearAdd_spec s a (UInt32.ofNat k)
  have hk4 : ¬ (UInt32.ofNat k ≥ 12) := by
    rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat']; simp only [UInt32.reduceToNat]; omega
  have hk' : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
  have e1 : ∀ v : Vector UInt64 12, Lazy.idxC v k = .ok (Lazy.idxU v k) := by
    intro v; simp only [Lazy.idxC, Lazy.idxU, hk, dite_true]
  simp only [hk4, decide_false, Bool.false_eq_true, ite_false, hk', e1, Lazy.except_ok_bind, Lazy.extRef,
    Lazy.except_pure_ok, Except.ok.injEq, beq_iff_eq] at h
  have hn := congrArg BitVec.toNat h
  have hext : Lazy.extApply s a = Lazy.extLinearAdd s a := rfl
  rw [BitVec.toNat_umod, BitVec.toNat_umod, lP128, w128, hext] at hn
  have hw : ∀ x : UInt64, (x.toBitVec.setWidth 128).toNat < 2 ^ 64 := fun x => by rw [w128]; exact x.toNat_lt
  obtain ⟨m0, m1, m2, m3, m4', m5, m6, m7, m8, m9, m10, m11⟩ := meC k hk
  have le := meN_le k hk
  rw [bv_sum13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨by rw [m0]; exact le 0 (by decide), by rw [m1]; exact le 1 (by decide), by rw [m2]; exact le 2 (by decide),
     by rw [m3]; exact le 3 (by decide), by rw [m4']; exact le 4 (by decide), by rw [m5]; exact le 5 (by decide),
     by rw [m6]; exact le 6 (by decide), by rw [m7]; exact le 7 (by decide), by rw [m8]; exact le 8 (by decide),
     by rw [m9]; exact le 9 (by decide), by rw [m10]; exact le 10 (by decide), by rw [m11]; exact le 11 (by decide)⟩
    ⟨hw _, hw _, hw _, hw _, hw _, hw _, hw _, hw _, hw _, hw _, hw _, hw _⟩ (hw _)] at hn
  rw [m0, m1, m2, m3, m4', m5, m6, m7, m8, m9, m10, m11] at hn
  simp only [w128] at hn
  unfold LZ
  rw [hn]
  rcases lane12 k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp (config := {decide := true}) only [meN, M4n, extN, m4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.reduceAdd, ite_true, ite_false, Nat.zero_add, Nat.mul_zero, Nat.add_zero, List.getD_cons_zero,
      List.getD_cons_succ, Nat.one_mul]
    omega

/-- The internal round's input lanes: the S-box output `y` in lane 0, the state elsewhere. -/
def tIn (s : Vector UInt64 12) (y : Nat) (j : Nat) : Nat := if j = 0 then y else LZ s j

theorem bv_add_nowrap (a b : BitVec 128) (h : a + b ≥ b) : (a + b).toNat = a.toNat + b.toNat := by
  rw [ge_iff_le, BitVec.le_def, BitVec.toNat_add] at h
  rw [BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  rcases Nat.lt_or_ge (a.toNat + b.toNat) (2 ^ 128) with hlt | hge
  · exact Nat.mod_eq_of_lt hlt
  · exfalso
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem intSum_toNat (s : Vector UInt64 12) (y : UInt64) :
    (Lazy.intSum s y).toNat = y.toNat + LZ s 1 + LZ s 2 + LZ s 3 + LZ s 4 + LZ s 5 + LZ s 6 + LZ s 7 +
      LZ s 8 + LZ s 9 + LZ s 10 + LZ s 11 := by
  have b0 := y.toNat_lt
  have b1 := (Lazy.idxU s 1).toNat_lt; have b2 := (Lazy.idxU s 2).toNat_lt; have b3 := (Lazy.idxU s 3).toNat_lt
  have b4 := (Lazy.idxU s 4).toNat_lt; have b5 := (Lazy.idxU s 5).toNat_lt; have b6 := (Lazy.idxU s 6).toNat_lt
  have b7 := (Lazy.idxU s 7).toNat_lt; have b8 := (Lazy.idxU s 8).toNat_lt; have b9 := (Lazy.idxU s 9).toNat_lt
  have b10 := (Lazy.idxU s 10).toNat_lt; have b11 := (Lazy.idxU s 11).toNat_lt
  simp only [Lazy.intSum, BitVec.toNat_add, w128, LZ]
  omega

/-- Lane `k` of the lazy internal round: `M_I t (+ rc on lane 0)` mod p, `t = (y, s1, ..., s11)`. -/
theorem lz_int (s : Vector UInt64 12) (y rc : UInt64) (k : Nat) (hk : k < 12) :
    LZ (Lazy.intRound s y rc) k % p = (intN (tIn s y.toNat) k + (if k = 0 then rc.toNat else 0)) % p := by
  have h := Lazy.intRound_spec s y rc (UInt32.ofNat k)
  have hk4 : ¬ (UInt32.ofNat k ≥ 12) := by
    rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat']; simp only [UInt32.reduceToNat]; omega
  have hk' : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
  have e1 : ∀ v : Vector UInt64 12, Lazy.idxC v k = .ok (Lazy.idxU v k) := by
    intro v; simp only [Lazy.idxC, Lazy.idxU, hk, dite_true]
  have hz : (UInt32.ofNat k == 0) = decide (k = 0) := by
    by_cases h0 : k = 0
    · subst h0; rfl
    · have : UInt32.ofNat k ≠ 0 := fun h => h0 (by rw [← hk', h]; rfl)
      simp [this, h0]
  -- intRef is the exact product plus the tail
  let T : UInt64 := if k = 0 then y else Lazy.idxU s k
  have hR : Lazy.intRef s y rc (UInt32.ofNat k) =
      .ok (Lazy.U64.mulWide T (Lazy.idxU Lazy.DIAG k) + Lazy.intTail s y rc (UInt32.ofNat k)) := by
    unfold Lazy.intRef
    by_cases h0 : k = 0
    · simp only [hz, h0, decide_true, ite_true, hk', e1, Lazy.except_ok_bind, Lazy.except_pure_ok, T]
      subst h0; rfl
    · simp only [hz, h0, decide_false, Bool.false_eq_true, ite_false, hk', e1, Lazy.except_ok_bind,
        Lazy.except_pure_ok, T]
  have hA : Lazy.intApply s y rc = Lazy.intRound s y rc := rfl
  simp only [hk4, decide_false, Bool.false_eq_true, ite_false, hR, Lazy.except_ok_bind, hk', e1, hA,
    Lazy.except_pure_ok] at h
  by_cases hge : Lazy.U64.mulWide T (Lazy.idxU Lazy.DIAG k) + Lazy.intTail s y rc (UInt32.ofNat k) ≥
      Lazy.intTail s y rc (UInt32.ofNat k)
  · simp only [hge, decide_true, ite_true, Lazy.except_ok_bind, Lazy.except_pure_ok, Except.ok.injEq,
      beq_iff_eq] at h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_umod, BitVec.toNat_umod, lP128, w128, bv_add_nowrap _ _ hge] at hn
    unfold LZ
    rw [hn]
    have hT : T.toNat = tIn s y.toNat k := by
      simp only [T, tIn]; split <;> rfl
    have hD : (Lazy.idxU Lazy.DIAG k).toNat = Dg k := by rw [tables_eq.2.2.2]; rfl
    have hm : (Lazy.U64.mulWide T (Lazy.idxU Lazy.DIAG k)).toNat = tIn s y.toNat k * Dg k := by
      simp only [Lazy.U64.mulWide]
      rw [bv_mul_small _ _ (by rw [w128]; exact T.toNat_lt) (by rw [w128]; exact (Lazy.idxU Lazy.DIAG k).toNat_lt),
        w128, w128, hT, hD]
    have hTail : (Lazy.intTail s y rc (UInt32.ofNat k)).toNat =
        sum12 (tIn s y.toNat) + (if k = 0 then rc.toNat else 0) := by
      have hs := intSum_toNat s y
      have hsum : sum12 (tIn s y.toNat) = y.toNat + LZ s 1 + LZ s 2 + LZ s 3 + LZ s 4 + LZ s 5 + LZ s 6 +
          LZ s 7 + LZ s 8 + LZ s 9 + LZ s 10 + LZ s 11 := by simp [sum12, tIn]
      unfold Lazy.intTail
      rw [hz, hsum]
      by_cases h0 : k = 0
      · simp only [h0, decide_true, ite_true, BitVec.toNat_add, hs, w128]
        have := rc.toNat_lt; have := y.toNat_lt
        have b1 := (Lazy.idxU s 1).toNat_lt; have b2 := (Lazy.idxU s 2).toNat_lt
        have b3 := (Lazy.idxU s 3).toNat_lt; have b4 := (Lazy.idxU s 4).toNat_lt
        have b5 := (Lazy.idxU s 5).toNat_lt; have b6 := (Lazy.idxU s 6).toNat_lt
        have b7 := (Lazy.idxU s 7).toNat_lt; have b8 := (Lazy.idxU s 8).toNat_lt
        have b9 := (Lazy.idxU s 9).toNat_lt; have b10 := (Lazy.idxU s 10).toNat_lt
        have b11 := (Lazy.idxU s 11).toNat_lt
        simp only [LZ] at *
        omega
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false, hs, Nat.add_zero]
    rw [hm, hTail, intN, Nat.add_assoc]
  · simp only [hge, decide_false, Bool.false_eq_true, ite_false, Lazy.except_pure_ok, Except.ok.injEq] at h

theorem lforR {β : Type} (r : Lazy.Range32) (x : β) (f : UInt32 → β → Except Lazy.Trap (ForInStep β)) :
    forIn r x f = Lazy.loopNat r.lo.toNat (r.hi.toNat - r.lo.toNat) x (fun i b => f (UInt32.ofNat i) b) := rfl

theorem l_bind_of {α β : Type} {x : Except Lazy.Trap α} {k : α → Except Lazy.Trap β}
    {r : Except Lazy.Trap β} (P : α → Prop) (hx : ∃ a, x = .ok a ∧ P a) (hk : ∀ a, P a → k a = r) :
    x >>= k = r := by
  obtain ⟨a, rfl, h⟩ := hx; exact hk a h

theorem LZ_vset (v : Vector UInt64 12) (k i : Nat) (x : UInt64) :
    LZ (Lazy.vset v k x) i = if k = i ∧ i < 12 then x.toNat else LZ v i := by
  unfold LZ; rw [Lazy.idxU_vset]; split <;> rfl

/-- A lazy `for` loop over the twelve lanes whose body sets lane `k` to `g k` of its old value. -/
theorem l_lane_loop (s : Vector UInt64 12) (g : Nat → UInt64 → UInt64) :
    ∃ t, Lazy.loopNat (m := Except Lazy.Trap) 0 12 s (fun i b => pure (ForInStep.yield
      (Lazy.vset b (UInt32.ofNat i).toNat (g (UInt32.ofNat i).toNat (Lazy.idxU b (UInt32.ofNat i).toNat))))) = .ok t ∧
      ∀ i, i < 12 → LZ t i = (g i (Lazy.idxU s i)).toNat := by
  have gen : ∀ m b, m ≤ 12 → (∀ j, j < 12 → LZ b j = if j < 12 - m then (g j (Lazy.idxU s j)).toNat else LZ s j) →
      ∃ t, Lazy.loopNat (m := Except Lazy.Trap) (12 - m) m b (fun i b => pure (ForInStep.yield
        (Lazy.vset b (UInt32.ofNat i).toNat (g (UInt32.ofNat i).toNat (Lazy.idxU b (UInt32.ofNat i).toNat))))) = .ok t ∧
        ∀ i, i < 12 → LZ t i = (g i (Lazy.idxU s i)).toNat := by
    intro m
    induction m with
    | zero => intro b _ hb; exact ⟨b, rfl, fun i hi => by rw [hb i hi, if_t (by omega)]⟩
    | succ m ih =>
      intro b hm hb
      have hk' : (UInt32.ofNat (12 - (m + 1))).toNat = 12 - (m + 1) := by rw [UInt32.toNat_ofNat']; omega
      have hbk : Lazy.idxU b (12 - (m + 1)) = Lazy.idxU s (12 - (m + 1)) := by
        have := hb (12 - (m + 1)) (by omega); rw [if_f (by omega)] at this
        exact UInt64.toNat_inj.mp this
      obtain ⟨t, ht, hti⟩ := ih (Lazy.vset b (12 - (m + 1)) (g (12 - (m + 1)) (Lazy.idxU s (12 - (m + 1)))))
        (by omega) (by
          intro j hj
          rw [LZ_vset]
          by_cases hjk : 12 - (m + 1) = j
          · subst hjk; rw [if_t ⟨rfl, hj⟩, if_t (by omega)]
          · rw [if_f (fun h => hjk h.1), hb j hj]
            by_cases h1 : j < 12 - (m + 1)
            · rw [if_t h1, if_t (by omega)]
            · rw [if_f h1, if_f (by omega)])
      refine ⟨t, ?_, hti⟩
      rw [Lazy.loopNat]
      simp only [hk', hbk, Lazy.except_pure_ok, Lazy.except_ok_bind]
      rw [show 12 - (m + 1) + 1 = 12 - m by omega]
      exact ht
  obtain ⟨t, ht, hti⟩ := gen 12 s (Nat.le_refl 12) (fun j _ => by rw [if_f (by omega)])
  exact ⟨t, ht, hti⟩

/-- The lazy S-box loop body (`s[i] = exp7Raw(s[i])` for each lane). -/
def sboxBody : Nat → Vector UInt64 12 → Except Lazy.Trap (ForInStep (Vector UInt64 12)) := fun i b =>
  pure (ForInStep.yield (Lazy.vset b (UInt32.ofNat i).toNat (Lazy.exp7Raw (Lazy.idxU b (UInt32.ofNat i).toNat))))

theorem l_sbox (s : Vector UInt64 12) :
    ∃ t, Lazy.loopNat 0 12 s sboxBody = .ok t ∧ ∀ i, i < 12 → LZ t i % p = LZ s i ^ 7 % p := by
  obtain ⟨t, ht, hti⟩ := l_lane_loop s (fun _ x => Lazy.exp7Raw x)
  exact ⟨t, ht, fun i hi => by rw [hti i hi, lz_exp7]; rfl⟩

/-- `z` holds `c` plus the constants `T[12 r .. 12 r + 11]` of the next external round, lane by lane mod p. -/
def ReadyE (T : Vector UInt64 48) (r : Nat) (c z : Vector UInt64 12) : Prop :=
  Canon c ∧ ∀ i, i < 12 → LZ z i % p = (L c i + RC T (12 * r + i)) % p

/-- `z` holds `c` plus the constant of the next internal round in lane 0, lane by lane mod p. -/
def ReadyI (r : Nat) (c z : Vector UInt64 12) : Prop :=
  Canon c ∧ ∀ i, i < 12 → LZ z i % p = (L c i + if i = 0 then RC Canonical.INTERNAL_RC r else 0) % p

/-- One external round: the canonical round of `c` with the constants of round `r`, and the lazy
S-box and linear layer of `z` with any constants `v` folded in. -/
theorem stepE_core (T : Vector UInt64 48) (hT : ∀ j, j < 48 → RC T j < p) (r : Nat) (hr : r < 4)
    (c z : Vector UInt64 12) (h : ReadyE T r c z) (w v : Vector UInt64 12)
    (hw : ∀ i, i < 12 → LZ w i % p = LZ z i ^ 7 % p) :
    ∃ c', Canonical.extRound c T (UInt32.ofNat r) = .ok c' ∧ Canon c' ∧
      ∀ i, i < 12 → LZ (Lazy.extLinearAdd w v) i % p = (L c' i + LZ v i) % p := by
  refine ⟨_, c_extRound c h.1 T hT r hr, canon_mkV _, fun i hi => ?_⟩
  rw [lz_ext w v i hi, L_mkV _ i hi, Nat.add_mod, extN_congr _ (fun j => ((L c j + RC T (12 * r + j)) % p) ^ 7) _ i hi,
    ← Nat.add_mod]
  · rw [Nat.add_mod (extN _ i % p), Nat.mod_mod, ← Nat.add_mod]
  · intro j hj
    rw [hw j hj, Nat.pow_mod, h.2 j hj, ← Nat.pow_mod]

/-- One internal round: the canonical round `r` of `c`, and the lazy round of `z` (S-box on lane 0,
`intRound` with the next constant `rc`). -/
theorem stepI_core (r : Nat) (hr : r < 22) (c z : Vector UInt64 12) (h : ReadyI r c z) (rc : UInt64) :
    ∃ c', Canonical.intRound c (UInt32.ofNat r) = .ok c' ∧ Canon c' ∧
      ∀ i, i < 12 → LZ (Lazy.intRound z (Lazy.exp7Raw (Lazy.idxU z 0)) rc) i % p =
        (L c' i + if i = 0 then rc.toNat else 0) % p := by
  refine ⟨_, c_intRound c h.1 r hr, canon_mkV _, fun i hi => ?_⟩
  rw [lz_int z _ rc i hi, L_mkV _ i hi, Nat.add_mod, intN_congr _
    (fun i => if i = 0 then ((L c 0 + RC Canonical.INTERNAL_RC r) % p) ^ 7 else L c i) _ i hi, ← Nat.add_mod]
  · rw [Nat.add_mod (intN _ i % p), Nat.mod_mod, ← Nat.add_mod]
  · intro j hj
    simp only [tIn]
    by_cases h0 : j = 0
    · subst h0
      simp only [ite_true]
      have := h.2 0 (by decide)
      simp only [ite_true] at this
      rw [lz_exp7, Nat.pow_mod]
      show (LZ z 0 % p) ^ 7 % p = _
      rw [this, ← Nat.pow_mod]
    · simp only [h0, ite_false]
      have := h.2 j hj
      simp only [h0, ite_false, Nat.add_zero] at this
      exact this

private abbrev State := Vector UInt64 12
private abbrev Ref := Except Canonical.Trap
private abbrev Raw := Except Lazy.Trap

-- Ref and Raw run the same number of rounds with different indices. The
-- relation varies with the round because the next constants are already in Raw.
theorem loopSimulation
    (ref : Nat → State → Ref (ForInStep State))
    (raw : Nat → State → Raw (ForInStep State))
    (ready : Nat → State → State → Prop)
    (i j n : Nat) (s t : State)
    (initial : ready i s t)
    (step : ∀ k a b, i ≤ k → k < i + n → ready k a b →
      ∃ a' b', ref k a = .ok (.yield a') ∧
        raw (j + (k - i)) b = .ok (.yield b') ∧ ready (k + 1) a' b') :
    ∃ a b, Canonical.loopNat i n s ref = .ok a ∧ Lazy.loopNat j n t raw = .ok b ∧
      ready (i + n) a b := by
  induction n generalizing i j s t with
  | zero => exact ⟨s, t, rfl, rfl, initial⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hready⟩ := step i s t (by omega) (by omega) initial
    simp only [Nat.sub_self, Nat.add_zero] at hb
    obtain ⟨a', b', ha', hb', hready'⟩ :=
      ih (i + 1) (j + 1) a b hready (fun k x y hlo hhi hr => by
        obtain ⟨x', y', hx', hy', h⟩ := step k x y (by omega) (by omega) hr
        have hIndex : j + 1 + (k - (i + 1)) = j + (k - i) := by omega
        exact ⟨x', y', hx', by simpa only [hIndex] using hy', h⟩)
    have hend : i + (n + 1) = i + 1 + n := by omega
    exact ⟨a', b',
      by rw [Canonical.loopNat, ha, Canonical.except_ok_bind]; exact ha',
      by rw [Lazy.loopNat, hb, Lazy.except_ok_bind]; exact hb',
      by simpa only [hend] using hready'⟩


/-! ### Round bodies and the step theorems -/

/-- The body of the canonical external-round loops (`permute`). -/
def refE (T : Vector UInt64 48) : Nat → State → Ref (ForInStep State) := fun i b => do
  let _t1 ← Canonical.extRound b T (UInt32.ofNat i)
  pure (ForInStep.yield _t1)

/-- The body of the lazy external-round loops (`permuteLazy`): S-box, then the linear layer with
the next round's constants folded in. -/
def rawE (T : Vector UInt64 48) : Nat → State → Raw (ForInStep State) := fun i b => do
  let __s ← Lazy.loopNat 0 12 b sboxBody
  let _t3 ← Lazy.row T (UInt32.ofNat i)
  pure (ForInStep.yield (Lazy.extLinearAdd __s _t3))

/-- The body of the canonical internal-round loop. -/
def refI : Nat → State → Ref (ForInStep State) := fun i b => do
  let _t1 ← Canonical.intRound b (UInt32.ofNat i)
  pure (ForInStep.yield _t1)

/-- The body of the lazy internal-round loop. -/
def rawI : Nat → State → Raw (ForInStep State) := fun i b =>
  pure (ForInStep.yield (Lazy.intRound b (Lazy.exp7Raw (Lazy.idxU b 0)) (Lazy.idxU Lazy.INTERNAL_RC (UInt32.ofNat i).toNat)))

/-- External rounds: if the canonical state is normalized and the lazy state is it plus round
`k`'s constants, both bodies succeed (canonical round `k`, lazy round `k + 1`), the new canonical
state is normalized and the new lazy state is it plus round `k + 1`'s constants. -/
theorem stepE (T : Vector UInt64 48) (hT : ∀ j, j < 48 → RC T j < p) :
    ∀ k a b, 0 ≤ k → k < 0 + 3 → ReadyE T k a b →
      ∃ a' b', refE T k a = .ok (.yield a') ∧ rawE T (1 + (k - 0)) b = .ok (.yield b') ∧ ReadyE T (k + 1) a' b' := by
  intro k a b _ hk h
  obtain ⟨w, hw, hwv⟩ := l_sbox b
  obtain ⟨v, hv, hvv⟩ := lz_row T (k + 1) (by omega)
  obtain ⟨c', hc', cc', hrel⟩ := stepE_core T hT k (by omega) a b h w v hwv
  refine ⟨c', Lazy.extLinearAdd w v, ?_, ?_, cc', fun i hi => ?_⟩
  · simp only [refE, hc', Canonical.except_ok_bind, Canonical.except_pure_ok]
  · rw [show 1 + (k - 0) = k + 1 by omega]
    simp only [rawE, hw, hv, Lazy.except_ok_bind, Lazy.except_pure_ok]
  · rw [hrel i hi, hvv i hi]; rfl

/-- Internal rounds: canonical round `k` against lazy round `k + 1` (the S-box of lane 0 and
`intRound` with the next constant). -/
theorem stepI :
    ∀ k a b, 0 ≤ k → k < 0 + 21 → ReadyI k a b →
      ∃ a' b', refI k a = .ok (.yield a') ∧ rawI (1 + (k - 0)) b = .ok (.yield b') ∧ ReadyI (k + 1) a' b' := by
  intro k a b _ hk h
  have hk1 : (UInt32.ofNat (k + 1)).toNat = k + 1 := by rw [UInt32.toNat_ofNat']; omega
  obtain ⟨c', hc', cc', hrel⟩ := stepI_core k (by omega) a b h (Lazy.idxU Lazy.INTERNAL_RC (k + 1))
  refine ⟨c', Lazy.intRound b (Lazy.exp7Raw (Lazy.idxU b 0)) (Lazy.idxU Lazy.INTERNAL_RC (k + 1)), ?_, ?_, cc',
    fun i hi => ?_⟩
  · simp only [refI, hc', Canonical.except_ok_bind, Canonical.except_pure_ok]
  · rw [show 1 + (k - 0) = k + 1 by omega]
    simp only [rawI, hk1, Lazy.except_pure_ok]
  · rw [hrel i hi]; rfl

/-- The last iteration of a canonical loop whose body always continues. -/
theorem c_loop_snoc (g : Nat → State → Ref State) (i n : Nat) (b a a' : State)
    (h1 : Canonical.loopNat i n b (fun k x => g k x >>= fun t => pure (ForInStep.yield t)) = .ok a)
    (h2 : g (i + n) a = .ok a') :
    Canonical.loopNat i (n + 1) b (fun k x => g k x >>= fun t => pure (ForInStep.yield t)) = .ok a' := by
  induction n generalizing i b with
  | zero =>
    have hab : b = a := by simpa [Canonical.loopNat] using h1
    subst hab
    simp only [Canonical.loopNat, Nat.add_zero] at h2 ⊢
    rw [h2]; rfl
  | succ n ih =>
    cases hg : g i b with
    | error e =>
      rw [Canonical.loopNat, hg] at h1; exact absurd h1 (by intro h; cases h)
    | ok b1 =>
      rw [Canonical.loopNat, hg] at h1 ⊢
      simp only [Canonical.except_ok_bind, Canonical.except_pure_ok] at h1 ⊢
      exact ih (i + 1) b1 h1 (by rw [show i + 1 + n = i + (n + 1) by omega]; exact h2)

/-! ### The whole permutation -/

/-- **Poseidon2, end to end.** For every canonical state `s`, the canonical permutation
(`examples/poseidon2.clv`, `permute`) and the lazy one (`examples/poseidon2_lazy.clv`,
`permuteLazy`) both succeed, through all 4 + 22 + 4 rounds, and every lane of the lazy result is
congruent mod p to the canonical lane, which is its canonical representative (`canon` of the lazy
lane, what the lazy exports return). -/
theorem permute_equiv (s : State) (hs : Canon s) :
    ∃ c z, Canonical.permute s = .ok c ∧ Lazy.permuteLazy s = .ok z ∧ Canon c ∧
      ∀ i, i < 12 → LZ z i % p = L c i := by
  -- M_E, with the first round's constants folded into the lazy layer
  have hc0 := c_extLinear s hs
  obtain ⟨v0, hv0, hv0v⟩ := lz_row Canonical.INITIAL_RC 0 (by decide)
  have r0 : ReadyE Canonical.INITIAL_RC 0 (mkV (extN (L s))) (Lazy.extLinearAdd s v0) := by
    refine ⟨canon_mkV _, fun i hi => ?_⟩
    rw [lz_ext s v0 i hi, L_mkV _ i hi, hv0v i hi, Nat.mod_add_mod]; rfl
  -- initial rounds 0..2 against lazy rounds 1..3
  obtain ⟨c3, z3, hc3, hz3, r3⟩ := loopSimulation (refE Canonical.INITIAL_RC) (rawE Canonical.INITIAL_RC)
    (ReadyE Canonical.INITIAL_RC) 0 1 3 _ _ r0 (stepE _ rc_initial_lt)
  -- initial round 3 against the lazy S-box and M_E with the first internal constant in lane 0
  obtain ⟨w3, hw3, hw3v⟩ := l_sbox z3
  obtain ⟨c4, hc4, cc4, hr4⟩ := stepE_core Canonical.INITIAL_RC rc_initial_lt 3 (by decide) c3 z3
    (by simpa using r3) w3 (Lazy.vset (Vector.replicate 12 0) 0 (Lazy.idxU Lazy.INTERNAL_RC 0)) hw3v
  have r4 : ReadyI 0 c4 (Lazy.extLinearAdd w3 (Lazy.vset (Vector.replicate 12 0) 0 (Lazy.idxU Lazy.INTERNAL_RC 0))) := by
    refine ⟨cc4, fun i hi => ?_⟩
    rw [hr4 i hi, LZ_vset]
    by_cases h0 : i = 0
    · subst h0; rfl
    · rw [if_f (fun h => h0 h.1.symm), if_f h0]
      simp only [LZ, Lazy.idxU, hi, dite_true, Vector.getElem_replicate]; rfl
  -- internal rounds 0..20 against lazy rounds 1..21
  obtain ⟨c25, z25, hc25, hz25, r25⟩ := loopSimulation refI rawI ReadyI 0 1 21 _ _ r4 stepI
  -- internal round 21 against the lazy round with constant 0, then the terminal constants added
  obtain ⟨c26, hc26, cc26, hr26⟩ := stepI_core 21 (by decide) c25 z25 (by simpa using r25) 0
  obtain ⟨z27, hz27, hz27v⟩ := l_lane_loop (Lazy.intRound z25 (Lazy.exp7Raw (Lazy.idxU z25 0)) 0)
    (fun i x => Lazy.addRoundConstant x (Lazy.idxU Lazy.TERMINAL_RC i))
  have r27 : ReadyE Canonical.TERMINAL_RC 0 c26 z27 := by
    refine ⟨cc26, fun i hi => ?_⟩
    rw [hz27v i hi, lz_arc _ (Lazy.idxU Lazy.TERMINAL_RC i) (rc_terminal_lt i (by omega))]
    have h := hr26 i hi
    simp only [UInt64.toNat_zero, ite_self, Nat.add_zero] at h
    simp only [Nat.mul_zero, Nat.zero_add]
    show (LZ _ i + RC Canonical.TERMINAL_RC i) % p = _
    omega
  -- terminal rounds 0..2 against lazy rounds 1..3
  obtain ⟨c29, z29, hc29, hz29, r29⟩ := loopSimulation (refE Canonical.TERMINAL_RC) (rawE Canonical.TERMINAL_RC)
    (ReadyE Canonical.TERMINAL_RC) 0 1 3 _ _ r27 (stepE _ rc_terminal_lt)
  -- terminal round 3 against the lazy S-box and M_E with no constants
  obtain ⟨w29, hw29, hw29v⟩ := l_sbox z29
  obtain ⟨c30, hc30, cc30, hr30⟩ := stepE_core Canonical.TERMINAL_RC rc_terminal_lt 3 (by decide) c29 z29
    (by simpa using r29) w29 (Vector.replicate 12 0) hw29v
  refine ⟨c30, Lazy.extLinearAdd w29 (Vector.replicate 12 0), ?_, ?_, cc30, fun i hi => ?_⟩
  · unfold Canonical.permute
    simp only [forR, UInt32.reduceToNat, Nat.reduceSub]
    rw [hc0, Canonical.except_ok_bind]
    have h4 := c_loop_snoc (fun k x => Canonical.extRound x Canonical.INITIAL_RC (UInt32.ofNat k)) 0 3 _ _ _ hc3 hc4
    apply c_bind_of (· = c4) ⟨c4, h4, rfl⟩
    intro x hx; subst hx
    have h26 := c_loop_snoc (fun k x => Canonical.intRound x (UInt32.ofNat k)) 0 21 _ _ _ hc25 hc26
    apply c_bind_of (· = c26) ⟨c26, h26, rfl⟩
    intro x hx; subst hx
    have h30 := c_loop_snoc (fun k x => Canonical.extRound x Canonical.TERMINAL_RC (UInt32.ofNat k)) 0 3 _ _ _ hc29 hc30
    apply c_bind_of (· = c30) ⟨c30, h30, rfl⟩
    intro x hx; subst hx; rfl
  · unfold Lazy.permuteLazy
    simp only [lforR, UInt32.reduceToNat, Nat.reduceSub]
    apply l_bind_of (· = v0) ⟨v0, hv0, rfl⟩
    intro x hx; subst hx
    apply l_bind_of (· = z3) ⟨z3, hz3, rfl⟩
    intro x hx; subst hx
    apply l_bind_of (· = w3) ⟨w3, hw3, rfl⟩
    intro x hx; subst hx
    apply l_bind_of (· = z25) ⟨z25, hz25, rfl⟩
    intro x hx; subst hx
    apply l_bind_of (· = z27) ⟨z27, hz27, rfl⟩
    intro x hx; subst hx
    apply l_bind_of (· = z29) ⟨z29, hz29, rfl⟩
    intro x hx; subst hx
    apply l_bind_of (· = w29) ⟨w29, hw29, rfl⟩
    intro x hx; subst hx
    rfl
  · rw [hr30 i hi]
    have hz : LZ (Vector.replicate 12 0) i = 0 := by simp only [LZ, Lazy.idxU, hi, dite_true, Vector.getElem_replicate]; rfl
    rw [hz, Nat.add_zero]
    exact Nat.mod_eq_of_lt (cc30 i hi)

#print axioms loopSimulation
#print axioms stepE
#print axioms stepI
#print axioms permute_equiv

end Poseidon2
