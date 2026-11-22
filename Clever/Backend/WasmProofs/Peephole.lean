import Clever.Backend.WasmPasses.Peephole
import Clever.Backend.WasmProofs.Stackify

/-!
# Clever.Backend.WasmProofs.Peephole — the peephole rewrites are sound

`peephole_fref`: replacing a function's body by `WasmDirect.peephole body` refines it
(`FRef`, `Clever/Backend/WasmProofs/Base.lean`). Both rewrites of
`Clever/Backend/WasmPasses/Peephole.lean` are exact equivalences:

* `const0_eq_sref`: `iN.const 0; iN.eq` and `iN.eqz` end alike from every configuration
  where the first does not fail (the operands are read modulo `2^N` by both);
* `exitBlock_trimBr`: leaving a `block` (or an arm of an `if`), a list and the list without
  its last `br 0` end alike, since the branch leaves to just after the block, where falling
  off its end goes too.
-/

namespace Clever.Backend.Wasm

open Clever.Backend.WasmDirect

/-! ## `iN.const 0; iN.eq` → `iN.eqz` -/

theorem const0_eq_sref (t : VT) (w : IW) :
    SRef [.const t 0, .num (.irel w .eq)] [.num (.eqz w)] := by
  intro C n c h
  obtain ⟨st, L, g, m⟩ := c
  cases st with
  | nil =>
    exfalso; apply h
    simp [execL, execI, step, popN, NumOp.arity, Cfg.push]
  | cons a s =>
    simp [execL, execI, step, popN, NumOp.arity, NumOp.eval, ROp.eval, Cfg.push]

/-! ## A last `br 0` of a block -/

theorem exitBlock_trimBr (C : Ctx) (n : Nat) (l : List Instr) (c : Cfg) :
    (execL C n (trimBr l) c).exitBlock = (execL C n l c).exitBlock := by
  unfold trimBr
  split
  · rename_i hl
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    rw [List.dropLast_concat, execL_append]
    cases execL C n ys c with
    | next c' => simp [execL_single, execI, step, Out.exitBlock]
    | br d c' => rfl
    | ret c' => rfl
    | trap => rfl
    | err => rfl
  · rfl

theorem IRef.block_trim {b b' : List Instr} (h : PRef b b') :
    IRef (.block b) (.block (trimBr b')) := by
  intro C C' hC n c hx
  simp only [execI] at hx ⊢
  rw [exitBlock_trimBr, h C C' hC n c (exitBlock_err hx)]

theorem IRef.ite_trim {t t' e e' : List Instr} (ht : PRef t t') (he : PRef e e') :
    IRef (.ite t e) (.ite (trimBr t') (trimBr e')) := by
  intro C C' hC n c hx
  simp only [execI] at hx ⊢
  cases hs : c.stack with
  | nil => rfl
  | cons v s =>
    rw [hs] at hx
    simp only at hx ⊢
    by_cases hv : v % 2 ^ 32 ≠ 0
    · simp only [if_pos hv] at hx ⊢
      rw [exitBlock_trimBr, ht C C' hC n _ (exitBlock_err hx)]
    · simp only [if_neg hv] at hx ⊢
      rw [exitBlock_trimBr, he C C' hC n _ (exitBlock_err hx)]

/-! ## The pass -/

theorem peepAcc_ref (L : List Instr) :
    ∀ (acc I : List Instr), PRef I acc.reverse → PRef (I ++ L) (peepAcc L acc) := by
  match L with
  | [] => intro acc I h; simpa [peepAcc] using h
  | i :: is =>
    intro acc I h
    have gen : ∀ j : Instr, peepAcc (i :: is) acc = peepAcc is (j :: acc) → j = i →
        PRef (I ++ i :: is) (peepAcc (i :: is) acc) := by
      intro j hj hji
      subst hji
      rw [hj]
      have := peepAcc_ref is (j :: acc) (I ++ [j]) (by simpa using PRef.append h (PRef.refl [j]))
      simpa using this
    cases i with
    | num op =>
      cases op with
      | irel w r =>
        cases r with
        | eq =>
          cases acc with
          | nil => exact gen _ (by simp [peepAcc]) rfl
          | cons a acc' =>
            cases a with
            | const t k =>
              cases k with
              | zero =>
                have hI : PRef (I ++ [.num (.irel w .eq)]) (Instr.num (.eqz w) :: acc').reverse := by
                  refine PRef.trans (PRef.append h (PRef.refl [.num (.irel w .eq)])) ?_
                  have := SRef.append_left acc'.reverse (const0_eq_sref t w)
                  simpa using this
                have := peepAcc_ref is (.num (.eqz w) :: acc') (I ++ [.num (.irel w .eq)]) hI
                simpa [peepAcc] using this
              | succ k => exact gen _ (by simp [peepAcc]) rfl
            | _ => exact gen _ (by simp [peepAcc]) rfl
        | _ => exact gen _ (by simp [peepAcc]) rfl
      | _ => exact gen _ (by simp [peepAcc]) rfl
    | block b =>
      simp only [peepAcc]
      have hb := peepAcc_ref b [] [] (PRef.refl [])
      have := peepAcc_ref is (.block (trimBr (peepAcc b [])) :: acc) (I ++ [.block b])
        (by simpa using PRef.append h (PRef.cons (IRef.block_trim (by simpa using hb)) (PRef.refl [])))
      simpa using this
    | loop b =>
      simp only [peepAcc]
      have hb := peepAcc_ref b [] [] (PRef.refl [])
      have := peepAcc_ref is (.loop (peepAcc b []) :: acc) (I ++ [.loop b])
        (by simpa using PRef.append h (PRef.cons (IRef.loop (by simpa using hb)) (PRef.refl [])))
      simpa using this
    | ite t e =>
      simp only [peepAcc]
      have ht := peepAcc_ref t [] [] (PRef.refl [])
      have he := peepAcc_ref e [] [] (PRef.refl [])
      have := peepAcc_ref is (.ite (trimBr (peepAcc t [])) (trimBr (peepAcc e [])) :: acc)
        (I ++ [.ite t e])
        (by simpa using PRef.append h (PRef.cons
          (IRef.ite_trim (by simpa using ht) (by simpa using he)) (PRef.refl [])))
      simpa using this
    | _ => exact gen _ (by simp only [peepAcc]) rfl
termination_by sizeOf L

theorem peephole_pref (body : List Instr) : PRef body (peephole body) := by
  simpa [peephole] using peepAcc_ref body [] [] (PRef.refl [])

/-- **The peephole pass is sound**: the rewritten body refines the body. -/
theorem peephole_fref (f : Fn) : FRef f { f with body := WasmDirect.peephole f.body } :=
  FRef.of_body rfl rfl (peephole_pref f.body)

end Clever.Backend.Wasm
