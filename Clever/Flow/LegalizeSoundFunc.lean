import Clever.Flow.LegalizeSoundRot
import Clever.Flow.LegalizeSoundDiv
import Clever.Flow.LegalizeSoundMulhi

/-!
# Clever.Flow.LegalizeSoundFunc — the rewrite of instruction lists, closed

`sim_all` (`LegalizeSoundCore.lean`) simulates any typed instruction list given a `StepOK`
lemma for every simple instruction. This file supplies them all:

* `pbok_all`: `PairBinOK` for every operation at the split width — the `LegalizeLimb`
  algorithms (Core), the rotates (`LegalizeSoundRot`), `mulhiU` (`LegalizeSoundMulhi`),
  `udiv`/`urem` given the division helper's contract `DivOK` (`LegalizeSoundDiv`), and every
  other operation, which `pairBin` rejects;
* `stepOK_cfg`: `StepOK` for every simple instruction, for both configurations (`CfgOK`);
* `legInsts_sim`: the rewrite of any typed instruction list simulates it, for every
  configuration, whenever the rewritten code's callees answer as the original ones do
  (`CallRel`) and the division helper meets `DivOK`.

The end of the file starts on the setup loop of `legFunc` (the representation of every local:
`SetupInv`, `forIn_inv`), which is not finished: `RepsOK` for `legFunc`'s map is not derived
here yet.
-/

namespace Clever.Flow.LegalizeSound

open Clever.Flow Clever.Flow.Legalize Clever.Flow.CallSem
open Clever.Flow.FlowSem (State Out opnd Res truncNat argsOk tyMap TyVal OpTy InstTy)
open Clever.Flow.Interp (binNat)

section Glue
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {call : Oracle}

/-- The pair rewrites a configuration needs beyond the `LegalizeLimb` algorithms: rotates,
the 4-limb high product and the division helper. -/
def HardOK (c : Cfg) (call : Oracle) : Prop :=
  PairBinOK c call .rotl ∧ PairBinOK c call .rotr ∧ PairBinOK c call .mulhiU ∧
    PairBinOK c call .udiv ∧ PairBinOK c call .urem

/-- `pairBin` rejects every other operation. -/
theorem pbok_lfail {op : BinOp} (h : ∀ a b s r s', ¬ pairBin op a b c s = .ok (r, s')) :
    PairBinOK c call op := by
  intro s a b r s' X Y old _ _ _ _ _ _ _ _ hrun; exact absurd hrun (h a b s r s')

theorem pbok_all {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} (hA : Agrees c nb o)
    (hP : PairOK c nb o) (hc : CfgOK c) (hh : HardOK c call) : ∀ op, PairBinOK c call op := by
  intro op
  cases op
  case add => exact pbok_add hA hP hc
  case sub => exact pbok_sub hA hP hc
  case mul => exact pbok_mul hA hP hc
  case and => exact pbok_and hA hP hc
  case or => exact pbok_or hA hP hc
  case xor => exact pbok_xor hA hP hc
  case shl => exact pbok_shl hA hP hc
  case lshr => exact pbok_lshr hA hP hc
  case rotl => exact hh.1
  case rotr => exact hh.2.1
  case mulhiU => exact hh.2.2.1
  case udiv => exact hh.2.2.2.1
  case urem => exact hh.2.2.2.2
  all_goals
    apply pbok_lfail
    intro a b s r s' h
    unfold Legalize.pairBin at h
    obtain ⟨c', s2, hc', h2⟩ := bind_ok.1 h
    obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
    simp only at h2; exact lfail_ok h2

theorem stepOK_all {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} {results : List VTy}
    (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) (hRO : RepsOK c tm reps N K)
    (hh : HardOK c call) (hrot : RotOK c) :
    ∀ i, Simple i → StepOK c tm reps K results call i := by
  intro i hi
  cases i <;> simp only [Simple] at hi
  case bin d op w a b => exact stepOK_bin hA hP hc hRO (pbok_all hA hP hc hh) hrot d op w a b
  case not d w a => exact stepOK_not hc hRO d w a
  case zext d f t a => exact stepOK_zext hc hRO d f t a
  case trunc d f t a => exact stepOK_trunc hc hRO d f t a
  case sext d f t a => exact stepOK_sext hc hRO d f t a
  case select d ty x a b => exact stepOK_select hc hRO d ty x a b
  case mov d a => exact stepOK_mov hc hRO d a

/-- The hard pair operations, discharged: the rotates and `mulhiU` for every configuration,
`udiv`/`urem` given the division helper's contract. -/
theorem hardOK (hc : CfgOK c) (hdiv : DivOK c call) : HardOK c call :=
  ⟨pbok_rotl hc, pbok_rotr hc, pbok_mulhiU hc, pbok_udiv hdiv, pbok_urem hdiv⟩

/-- The rewrite of every simple instruction simulates it, for both configurations. -/
theorem stepOK_cfg {results : List VTy} (hc : CfgOK c) (hRO : RepsOK c tm reps N K)
    (hdiv : DivOK c call) : ∀ i, Simple i → StepOK c tm reps K results call i := by
  rcases hc.shape with ⟨hl, hw, -⟩ | ⟨hl, hw, -⟩
  · exact stepOK_all (agrees64 c hl hc.boolW) (pairOK64 c hl hw) hc hRO (hardOK hc hdiv)
      (rotOK c)
  · exact stepOK_all (agrees32 c hl hc.boolW) (pairOK32 c hl hw) hc hRO (hardOK hc hdiv)
      (rotOK c)

end Glue

/-- **The rewrite of instruction lists is sound.** For a configuration of the limb rewrite
(`CfgOK`) and a representation map like the one `legFunc` builds (`RepsOK`): whenever a typed
instruction list runs (`execP`, at any fuel, to an outcome that is not `err`) and `legInsts`
rewrites it from a state with that map, the emitted code, run from a related state, reaches a
related outcome (`OutRel`: the same fall-through, branch or trap, the flattened results on
`ret`). The callees of the rewritten code must answer as the original ones do, flattened
(`CallRel`), and the division helper must compute `udiv`/`urem` at the split width (`DivOK`). -/
theorem legInsts_sim {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep}
    {N K : Nat} {sig : Sig} {results : List VTy} {call call' : Oracle} (hc : CfgOK c)
    (hRO : RepsOK c tm reps N K) (hcall : CallRel c sig call call') (hdiv : DivOK c call') :
    ∀ n, SimAt c tm reps K sig results call call' n :=
  sim_all hc hRO hcall (stepOK_cfg hc hRO hdiv)


section Setup
variable {c : Cfg}

/-- An invariant of a `for` loop over `full` whose body always continues. -/
theorem forIn_inv {body : Local → PUnit → LM (ForInStep PUnit)} (full : List Local)
    (P : List Local → LSt → Prop)
    (hstep : ∀ done l rest s r s', done ++ l :: rest = full → P done s →
      body l PUnit.unit c s = .ok (r, s') → r = .yield PUnit.unit ∧ P (done ++ [l]) s') :
    ∀ (ls done : List Local) (s s' : LSt) (u : PUnit), done ++ ls = full → P done s →
      (forIn ls PUnit.unit body : LM PUnit) c s = .ok (u, s') → P full s'
  | [], done, s, s', u, hf, hP, h => by
    simp only [List.forIn_nil] at h
    obtain ⟨-, rfl⟩ := pure_ok.1 h
    simpa [← hf] using hP
  | l :: ls, done, s, s', u, hf, hP, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, s2, h1, h2⟩ := bind_ok.1 h
    obtain ⟨rfl, hP2⟩ := hstep done l ls s r s2 hf hP h1
    simp only at h2
    exact forIn_inv full P hstep ls (done ++ [l]) s2 s' u (by simpa using hf) hP2 h2

/-- The type of `i`'s first declaration. -/
def firstTy (L : List Local) (i : LocalId) : Option VTy := (L.find? (·.id == i)).map (·.ty)

theorem firstTy_append_of {L L' : List Local} {i : LocalId} {t : VTy} (h : firstTy L i = some t) :
    firstTy (L ++ L') i = some t := by
  unfold firstTy at *
  rw [List.find?_append]
  cases hf : L.find? (·.id == i) with
  | none => rw [hf] at h; cases h
  | some x => rw [hf] at h; simpa using h

theorem firstTy_append_new {L : List Local} {x : Local} (h : ∀ y ∈ L, y.id ≠ x.id) :
    firstTy (L ++ [x]) x.id = some x.ty := by
  unfold firstTy
  rw [List.find?_append]
  have : L.find? (·.id == x.id) = none := by
    rw [List.find?_eq_none]; intro y hy; simpa using h y hy
  rw [this]; simp

/-- The rewritten declarations of a representation. -/
def repDecls (c : Cfg) : Rep → List (LocalId × VTy)
  | .one i w => [(i, .bv w)]
  | .ptr i => [(i, .ptr)]
  | .two lo hi => [(lo, .bv c.limb), (hi, .bv c.limb)]
  | .vec i t => [(i, t)]

/-- The state while `legFunc` sets up the representations of `done`. -/
structure SetupInv (c : Cfg) (N : Nat) (done : List Local) (s : LSt) : Prop where
  next : N ≤ s.next
  reps : ∀ (x : LocalId) r, s.reps[x]? = some r → ∃ l ∈ done, l.id = x ∧ RepFor c x l.ty r ∧
    ∀ lo hi, r = .two lo hi → N ≤ hi ∧ hi < s.next
  dom : ∀ l ∈ done, ∃ r, s.reps[l.id]? = some r
  inj : ∀ (x y lo lo' hi : LocalId), s.reps[x]? = some (.two lo hi) →
    s.reps[y]? = some (.two lo' hi) → x = y
  decl : ∀ (x : LocalId) r, s.reps[x]? = some r → ∀ i t, (i, t) ∈ repDecls c r →
    firstTy s.locals.toList i = some t
  below : ∀ x ∈ s.locals.toList, x.id < s.next ∧ (x.id < N → ∃ l ∈ done, l.id = x.id)

end Setup

end Clever.Flow.LegalizeSound
