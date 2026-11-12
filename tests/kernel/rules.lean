import Clever.Kernel.Kernel

/-! Proof objects the tactics never build, handed to the kernel directly (SPEC-v3 §9.3): the
kernel must refuse every wrong one, whatever the untrusted side produced. Run by
tests/kernel/run.sh (no error allowed). -/

open Clever.Kernel

def x : Tm (.bv 8) := .var 0 8
def y : Tm (.bv 8) := .var 1 8
def ok? (Γ : List (Tm .bool)) (c : Tm .bool) (p : Proof) : Bool := (checkLaw Γ c p).isOk

-- refl: `x == x` yes, `x == y` no, and not for a term that may trap
#guard ok? [] (.cmp .eq x x) (.refl 8 x)
#guard !ok? [] (.cmp .eq x y) (.refl 8 x)
#guard !ok? [] (.cmp .eq (.assert (.blit false) x) (.assert (.blit false) x)) (.refl 8 (.assert (.blit false) x))
-- hyp: only a law of the context, and only that law
#guard ok? [.cmp .eq x x] (.cmp .eq x x) (.hyp 0)
#guard !ok? [] (.cmp .eq x x) (.hyp 0)
#guard !ok? [.cmp .eq x x] (.cmp .eq y y) (.hyp 0)
-- inst: the instance of the context law, not another term; not with an argument that may trap
#guard ok? [.cmp .eq x x] (.cmp .eq y y) (.inst (.hyp 0) 0 8 y)
#guard !ok? [.cmp .eq x x] (.cmp .eq y x) (.inst (.hyp 0) 0 8 y)
#guard !ok? [.cmp .eq x x] (.cmp .eq (.assert (.blit false) y) (.assert (.blit false) y))
  (.inst (.hyp 0) 0 8 (.assert (.blit false) y))
-- eval: closed and true only
#guard ok? [] (.cmp .ult (.lit 8 1) (.lit 8 2)) (.eval (.cmp .ult (.lit 8 1) (.lit 8 2)))
#guard !ok? [] (.cmp .ult (.lit 8 2) (.lit 8 1)) (.eval (.cmp .ult (.lit 8 2) (.lit 8 1)))
#guard !ok? [] (.cmp .ult x (.lit 8 1)) (.eval (.cmp .ult x (.lit 8 1)))
-- enum: needs every case (here 255 of 256 given)
#guard !ok? [] (.cmp .ule x (.lit 8 255))
  (.enum (.cmp .ule x (.lit 8 255)) 0 8
    ((List.range 255).map fun n => .eval (.cmp .ule (.lit 8 n) (.lit 8 255))))
#guard ok? [] (.cmp .ule x (.lit 8 255))
  (.enum (.cmp .ule x (.lit 8 255)) 0 8
    ((List.range 256).map fun n => .eval (.cmp .ule (.lit 8 n) (.lit 8 255))))
-- rw: the equation must be a law; a context law `x == y` rewrites `x` to `y`
#guard ok? [.cmp .eq x y, .cmp .eq y y] (.cmp .eq x y)
  (.rw (.cmp .eq (.var 5 8) y) 5 8 x y (.hyp 0) (.hyp 1))
#guard !ok? [.cmp .eq y y] (.cmp .eq x y)
  (.rw (.cmp .eq (.var 5 8) y) 5 8 x y (.refl 8 x) (.hyp 0))
-- mp and cases need the exact shapes
#guard !ok? [.bor (.bnot (.cmp .eq x y)) (.blit true)] (.blit true) (.mp (.hyp 0) (.refl 8 x))
#guard ok? [.bor (.bnot (.cmp .eq x x)) (.cmp .eq y y)] (.cmp .eq y y) (.mp (.hyp 0) (.refl 8 x))
-- induct: base and step must be the ones of the claim
#guard !ok? [] (.cmp .eq x (.lit 8 0))
  (.induct (.cmp .eq x (.lit 8 0)) 0 8 (.eval (.cmp .eq (.lit 8 0) (.lit 8 0)))
    (.eval (.cmp .eq (.lit 8 0) (.lit 8 0))))
