/-
Gate 0, part 6: the fragment rules (docs/VISION.md, "Two fragments").

* The **logic fragment** is the book of `Gate0.Kernel`: every term denotes (`den` is a total
  function), recursion only through `natRec` / `listRec`, calls only to earlier logic
  definitions (`Book.wf`).
* The **program fragment** (`PTm`) adds general recursion (a program definition may call any
  program definition, itself included), so it may diverge, and `abort`. Its semantics `runP` is
  partial: fuel-indexed, `none` for "no result with this fuel" (divergence or a trap).
* **Program may call logic** (`PTm.logic`): a logic term inside a program computes its logic
  meaning, so every law the kernel proves holds of what programs compute
  (`law_holds_in_programs`).
* **Logic never calls program**: there is no logic term that names a program definition, and
  the kernel (`check`) is a function of the logic book alone. `bad_book_proves_false` shows the
  rule is load-bearing: if a definition with program-style recursion (here `loop = loop + 1`, a
  diverging program whose contract "result + 1 = result" holds vacuously) were admitted to the
  logic book, the unchanged checker would accept a proof of `False`. `Book.wf` rejects that
  book, and `consistent` needs `Book.wf`.
-/
import Gate0.Examples

namespace Gate0

/-! ## The program fragment -/

inductive PTm where
  /-- a logic term (it may call logic definitions) -/
  | logic (t : Tm)
  /-- a call of a program definition -/
  | pcall (k : String) (a b : PTm)
  | ite (c : Tm) (a b : PTm)
  /-- `let x = a; b` (`b` sees `var 0` = the value of `a`) -/
  | bind (a b : PTm)
  | abort
  deriving Repr

/-- Partial semantics with fuel: `some v` if the program returns `v` within the fuel. -/
def runP (bk : Book) (P : String → Option PTm) : Nat → PTm → (Nat → Val) → Option Val
  | 0, _, _ => none
  | _ + 1, .logic t, ρ => some (den (Book.fns bk) t ρ)
  | f + 1, .pcall k a b, ρ =>
    match P k, runP bk P f a ρ, runP bk P f b ρ with
    | some body, some va, some vb => runP bk P f body (env2 va vb)
    | _, _, _ => none
  | f + 1, .ite c a b, ρ =>
    if (den (Book.fns bk) c ρ).toBool then runP bk P f a ρ else runP bk P f b ρ
  | f + 1, .bind a b, ρ =>
    match runP bk P f a ρ with
    | some v => runP bk P f b (scons v ρ)
    | none => none
  | _ + 1, .abort, _ => none

/-- Program calls logic: a logic term inside a program computes its logic meaning. -/
theorem runP_logic (bk : Book) (P : String → Option PTm) (f : Nat) (t : Tm) (ρ : Nat → Val) :
    runP bk P (f + 1) (.logic t) ρ = some (den (Book.fns bk) t ρ) := rfl

/-- Every law the kernel proves holds of the values programs compute: for a checked closed
equation `a = b`, the program `a` and the program `b` return the same value. -/
theorem law_holds_in_programs (bk : Book) (hbk : bk.wf = true) (ev : Tm → Option Val)
    (hev : EvSound bk ev) (p : Prf) (a b : Tm) (h : check bk ev [] [] p = some (.eq a b))
    (P : String → Option PTm) (f : Nat) (ρ : Nat → Val)
    (ha : a.closedAt 0 = true) (hb : b.closedAt 0 = true) :
    runP bk P (f + 1) (.logic a) ρ = runP bk P (f + 1) (.logic b) ρ := by
  have e := check_sound bk hbk ev hev p [] [] _ junk h (by intro i τ hi; simp at hi) (by simp)
  simp only [Fm.sat] at e
  simp only [runP_logic, den_closed _ a ha ρ junk, den_closed _ b hb ρ junk, e]

/-! ## A diverging program and its vacuous contract -/

/-- `loop(a, b) = loop(a, b) + 1`: general recursion, legal in the program fragment. -/
def loopBody : PTm := .bind (.pcall "loop" (.logic (.var 1)) (.logic (.var 0))) (.logic (.succ (.var 0)))
def loopP : String → Option PTm := fun k => if k = "loop" then some loopBody else none

/-- `loop` never returns, with any fuel. -/
theorem loop_diverges (bk : Book) : ∀ f ρ v, runP bk loopP f loopBody ρ ≠ some v := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro ρ v h
    match f, h with
    | 0, h => simp [runP] at h
    | 1, h => simp [runP, loopBody] at h
    | f + 2, h =>
      simp only [loopBody, runP] at h
      split at h
      · rename_i w hw
        simp only [loopP, ite_true] at hw
        split at hw
        · rename_i body va vb hk _ _
          simp at hk; subst hk
          exact ih f (by omega) _ _ hw
        · simp at hw
      · simp at h

/-- Its contract "result + 1 = result" holds, vacuously (partial correctness). -/
theorem loop_contract (bk : Book) (f : Nat) (ρ : Nat → Val) (v : Val)
    (h : runP bk loopP f loopBody ρ = some v) : v.toNat + 1 = v.toNat :=
  absurd h (loop_diverges bk f ρ v)

/-! ## Why logic must not call program -/

/-- A book that admits `loop` into the logic, with its recursive equation as its body. -/
def badBook : Book := [⟨"loop", (.unit, .unit, .nat), .succ (.call "loop" (.var 1) (.var 0))⟩]

/-- `Book.wf` rejects it: the body calls a definition that is not older than itself. -/
theorem badBook_not_wf : badBook.wf = false := by decide

/-- `∀ n : nat, n = n + 1 → False`, by induction (succ is injective, 0 ≠ 1 by evaluation). -/
def noFixφ : Fm := .imp (.eq (.var 0) (.succ (.var 0))) .fls
def noFixProof : Prf :=
  .ind noFixφ
    (.impI (.eq (.lit 0) (.succ (.lit 0))) (.discr (.hyp 0)))
    (.allI .nat (.impI noFixφ
      (.impI (.eq (.succ (.var 0)) (.succ (.succ (.var 0))))
        (.impE (.hyp 1) (.succInj (.hyp 0))))))

/-- With `loop` in the logic, unfolding it gives `loop = loop + 1`, hence `False`. -/
def badProof : Prf :=
  .impE (.allE noFixProof (.call "loop" .unit .unit)) (.unfold "loop" .unit .unit)

/-- **The unchanged checker accepts a proof of `False` from the bad book.** So the
"logic never calls program" rule (enforced by `Book.wf`) is needed for consistency. -/
theorem bad_book_proves_false : check badBook (evRef badBook) [] [] badProof = some .fls := by
  decide

/-- The same proof idea is rejected for every well-formed book: `consistent`. -/
example (bk : Book) (hbk : bk.wf = true) : check bk (evRef bk) [] [] badProof ≠ some .fls :=
  consistent_ref bk hbk badProof

end Gate0
