import Clever.Backend.WasmDirect
import Clever.Backend.WasmProofs.Isel
import Clever.Backend.WasmProofs.Stackify
import Clever.Backend.WasmProofs.Coalesce
import Clever.Backend.WasmProofs.Peephole

/-!
# Clever.Backend.WasmSound — the direct Wasm emitter is correct

`clever wasm --direct` (`Clever/Backend/WasmDirect.lean`) compiles a function in four
steps, all proved here against the semantics of `Clever/Backend/WasmSem.lean`:

1. **instruction selection** (`selNaive`, with offset folding and the four-multiply
   `mulhiU 64`) against the Flow semantics of `Clever/Backend/WasmProofs/Src.lean`, for
   every function in the fragment `inFragment` (`WasmProofs/Isel.lean`: `sel_list`);
2. **stackification** (`WasmProofs/Stackify.lean`: `stackify_fref`),
3. **local coalescing** (`WasmProofs/Coalesce.lean`: `coalesce_fref`) and
4. **the peephole rewrites** (`WasmProofs/Peephole.lean`: `peephole_fref`), for every function
   and every caller, whatever it is: they are Wasm-to-Wasm refinements, so they hold for
   code outside the fragment too (vectors, calls, bulk memory, frames).

`emitWasm_sound`: when the emitter compiles a function of the fragment, every return or trap
of the Flow function is the compiled function's, with the same values and the same memory,
under every call oracle (the fragment makes no calls) and for every argument list of the
parameters' types and every memory of at most 4 GiB.

Not covered: the binary encoding of the syntax (`encodeModule`; checked by `wasm-validate`
and V8 on every program of `tools/difftest.py`), instructions outside the fragment (their
selection is tested, not proved), the agreement of `Src` with the interpreter (a reading of
the same definitions, as `ValidateSem` is), and the Flow pipeline before the emitter.
-/

namespace Clever.Backend.WasmDirect.Proof

open Clever.Flow
open Clever.Backend.Wasm

theorem FRef.trans {f g h : Fn} (h1 : FRef f g) (h2 : FRef g h) : FRef f h := by
  refine ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], ?_⟩
  intro C C' hC n args m gl hf
  have e1 := h1.2.2 C C' hC n args m gl hf
  have hne : runFn C' n g args m gl ≠ .err := by rw [e1]; exact hf
  rw [h2.2.2 C' C' (CRef.refl C') n args m gl hne, e1]

/-- Steps 2 to 4, stackification, coalescing and the peephole rewrites, refine every
function. -/
theorem optimizeFn_fref (w : Nat) (fn : Fn) : FRef fn (optimizeFn w fn) := by
  have h1 := stackify_fref w fn
  have h2 := coalesce_fref fn.params fn.results fn.locals (stackify w fn.body)
  have h3 := peephole_fref ⟨fn.params, fn.results,
    (coalesce fn.params fn.locals (stackify w fn.body)).1,
    (coalesce fn.params fn.locals (stackify w fn.body)).2⟩
  exact FRef.trans (FRef.trans h1 h2) h3

/-! ## Instruction selection, at the level of a function -/

/-- The result of a Flow call, as a Wasm call result with globals `g`. -/
def toCOut (g : Nat → Nat) : Src.Res → COut
  | .ret vs m => .ret vs m g
  | .trap => .trap

/-- One argument per parameter, each within its type. -/
def ArgsOk (params : List VT) (args : List Nat) : Prop :=
  args.length = params.length ∧
    ∀ (k : Nat) (t : VT) (v : Nat), params[k]? = some t → args[k]? = some v → v < 2 ^ t.bits

/-- The function is in the proven fragment: no frame (no `alloca`), and every instruction is
one `sel_list` covers. The emitter can evaluate it (`clever wasm --direct` reports the
proven share of a module). -/
def inFragment (mc : ModCtx) (f : Func) : Bool :=
  match envOf mc f with
  | .ok (E, _, _) => E.frame.isNone && fragLB E f.body
  | .error _ => false

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α} {a b : α}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: l, a, b, hn, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    obtain ⟨hc, hn⟩ := hn
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd he.symm (hc b hb)
    · exact absurd he (hc a ha)
    · exact nodup_map_inj hn ha hb he

theorem pairwise_of_ascending : ∀ {l : List Nat}, ascending l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_ascending h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

theorem nodup_of_nodupB {l : List Nat} (h : nodupB l = true) : l.Nodup :=
  (List.mergeSort_perm l (fun a b => decide (a ≤ b))).nodup_iff.mp
    ((pairwise_of_ascending h).imp Nat.ne_of_lt)

theorem good_of_checks {E : Env} {f : Func} {params : List VT} (h : envChecks E f params = true) :
    Good E := by
  simp only [envChecks, slotsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hnd⟩, _⟩, hp⟩, _⟩, _⟩, _⟩ := h
  replace hnd := nodup_of_nodupB hnd
  refine { inj := ?_, below := ?_, p10 := hp }
  · intro x y i t t' hx hy
    have mx : (x, (i, t)) ∈ E.slots.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hx
    have my : (y, (i, t')) ∈ E.slots.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hy
    have := nodup_map_inj (f := fun (p : Nat × Nat × VT) => p.2.1) hnd mx my rfl
    simp at this; exact this.1
  · intro x i t hx
    have mx : (x, (i, t)) ∈ E.slots.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hx
    exact hb i (List.mem_map.mpr ⟨_, mx, rfl⟩)

/-- Instruction selection is correct for a function of the fragment. -/
theorem selNaive_sound (mc : ModCtx) (f : Func) (fn : Fn) (h : selNaive mc f = .ok fn)
    (hfrag : inFragment mc f = true) (Γ : Src.Ctx) (fuel : Nat) (args : List Nat) (m : Mem)
    (hargs : ArgsOk fn.params args) (hm : m.size ≤ 2 ^ 32) (r : Src.Res)
    (hrun : Src.run Γ fuel f args m = some r) (C : Ctx) (g : Nat → Nat) :
    runFn C fuel fn args m g = toCOut g r := by
  simp only [selNaive] at h
  rw [bind_ok] at h; obtain ⟨⟨E, params, declared⟩, henv, h⟩ := h
  simp only [inFragment, henv, Bool.and_eq_true, Option.isNone_iff_eq_none] at hfrag
  obtain ⟨hf, hfl⟩ := hfrag
  by_cases hchk : envChecks E f params = true
  · simp only [hchk] at h
    simp at h
    rw [bind_ok] at h; obtain ⟨body, hbody, h⟩ := h
    simp at h; subst h
    have hG := good_of_checks hchk
    have hchk' := hchk
    simp only [envChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk'
    obtain ⟨⟨⟨⟨_, _⟩, hplen⟩, hpar⟩, hres⟩ := hchk'
    -- the start: the arguments in the parameters' slots
    have hr0 : Rel E g { env := Src.initEnv f.params args, mem := m }
        { stack := [], locals := initLocals args, globals := g, mem := m } := by
      refine { mem := rfl, size := hm, stack := rfl, glob := rfl, loc := ?_ }
      intro x v hx
      simp only [Src.initEnv] at hx
      cases hk : f.params.idxOf? x with
      | none => rw [hk] at hx; cases hx
      | some k =>
        rw [hk] at hx
        have hkx : f.params[k]? = some x := by
          have := List.idxOf?_eq_some_iff.mp hk
          exact List.getElem?_eq_some_iff.mpr ⟨this.1, this.2.1⟩
        have hklt : k < f.params.length := (List.getElem?_eq_some_iff.mp hkx).1
        have hkp : k < params.length := by omega
        have hp := hpar ((x, params[k]), k) (by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_zip_eq_some, hkx, List.getElem?_eq_getElem hkp])
        simp at hp
        refine ⟨k, params[k], hp, ?_, ?_⟩
        · simp [initLocals, hx]
        · exact hargs.2 k _ v (List.getElem?_eq_getElem hkp) hx
    have hsim := sel_list hG hf Γ fuel f.body [] body hbody (fragLB_sound E f.body hfl) g _ _ C hr0
    simp only [Src.run] at hrun
    simp only [runFn]
    simp only [hf, List.nil_append]
    rw [execL_append]
    generalize hfo : Src.execL Γ fuel f.body { env := Src.initEnv f.params args, mem := m } = fo at hsim hrun
    generalize hwo : execL C fuel body { stack := [], locals := initLocals args, globals := g, mem := m } = wo at hsim
    cases fo <;> cases wo <;> simp only [ORel] at hsim <;> simp at hrun
    · -- fell off the end of a function without results
      rename_i σ c
      obtain ⟨hnil, hrr⟩ := hrun
      subst hrr
      have hEr : E.results = [] := by
        rw [← List.length_eq_zero_iff, hres]; exact List.length_eq_zero_iff.mpr hnil
      have hrs : restoreSp E = [] := by simp [restoreSp, hf]
      simp only [hEr, ite_true, hrs, Out.bind_next, execL_nil, Out.exitBlock, results]
      simp [hsim.stack, toCOut, hsim.mem, hsim.glob]
    · -- returned
      rename_i vs m' c
      subst hrun
      obtain ⟨hst, hmem, hgl, hlen⟩ := hsim
      simp only [Out.bind_ret, Out.exitBlock, results, hst, List.length_reverse, hlen]
      simp only [toCOut, hmem, hgl]
      rw [← hlen, ← List.length_reverse, List.take_length, List.reverse_reverse]
      simp
    · -- trapped
      subst hrun
      simp [Out.bind_trap, Out.exitBlock, toCOut]
  · revert h
    simp [hchk, throw, throwThe, MonadExceptOf.throw]

/-! ## The emitter -/

/-- **The direct Wasm emitter is correct.** For a function of the fragment, every return or
trap of the Flow function is that of the function `clever wasm --direct` emits, after
instruction selection (offset folding, `mulhiU 64`), stackification and local coalescing,
under every call oracle, from every memory of at most 4 GiB and every argument list of the
parameters' types. -/
theorem emitWasm_sound (mc : ModCtx) (f : Func) (fn : Fn) (h : selFunc mc f = .ok fn)
    (hfrag : inFragment mc f = true) (Γ : Src.Ctx) (fuel : Nat) (args : List Nat) (m : Mem)
    (hargs : ArgsOk fn.params args) (hm : m.size ≤ 2 ^ 32) (r : Src.Res)
    (hrun : Src.run Γ fuel f args m = some r) (C : Ctx) (g : Nat → Nat) :
    runFn C fuel fn args m g = toCOut g r := by
  simp only [selFunc] at h
  rw [bind_ok] at h; obtain ⟨fn0, h0, h⟩ := h
  simp at h; subst h
  by_cases hp : mc.opts.passes = true
  · simp only [hp, ite_true] at hargs ⊢
    have hfr := optimizeFn_fref mc.opts.window fn0
    have hargs0 : ArgsOk fn0.params args := hargs
    have e0 := selNaive_sound mc f fn0 h0 hfrag Γ fuel args m hargs0 hm r hrun C g
    have hne : runFn C fuel fn0 args m g ≠ .err := by rw [e0]; cases r <;> simp [toCOut]
    rw [hfr.2.2 C C (CRef.refl C) fuel args m g hne, e0]
  · simp only [hp, Bool.false_eq_true, ite_false] at hargs ⊢
    exact selNaive_sound mc f fn0 h0 hfrag Γ fuel args m hargs hm r hrun C g

end Clever.Backend.WasmDirect.Proof
