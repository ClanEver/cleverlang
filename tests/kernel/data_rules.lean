import Clever.Kernel.Rec.Sound

/-! Proof objects handed to the data kernel directly (SPEC-v3 §9.3 K1): it must refuse every
wrong one, whatever the untrusted tactics produced. Run by tests/kernel/run.sh (no output
allowed). The signature is a list of bytes with its length. -/

open Clever.Kernel.Rec

def listT : Ty := .data 0
def u8 : Ty := .bv 8
def u64 : Ty := .bv 64
def n64 (n : Nat) : Tm := .bvLit 64 n
def nil : Tm := .op1 (.tag 0 0) (.lit .unit)
def cons (h t : Tm) : Tm := .op1 (.tag 0 1) (.op2 .pair h t)
def len (t : Tm) : Tm := .call 0 t
def add (a b : Tm) : Tm := .op2 (.bin .add) a b

/-- `len(xs) = if xs is Nil then 0 else 1 +% len(tail)`. -/
def lenBody : Tm :=
  .ite (.op1 (.isTag 0) (.var 0)) (n64 0)
    (add (n64 1) (.call 0 (.op1 .snd (.op1 (.untag 1) (.var 0)))))

def S : Sig := { datas := [[.unit, .pair u8 listT]], fns := [{ arg := listT, ret := u64, body := lenBody }] }

def ok? (Δ : List Law) (Γ : List Ty) (c : Tm) (p : Proof) : Bool :=
  checkLaw S Δ { tys := Γ, claim := c } p

#guard S.ok
-- a signature whose body has another type than declared is not checked
#guard !({ S with fns := [{ arg := listT, ret := u8, body := lenBody }] } : Sig).ok

-- eval: closed and true only; the fuel must suffice
#guard ok? [] [] (.eq (len (cons (.bvLit 8 7) nil)) (n64 1)) (.eval 5)
#guard !ok? [] [] (.eq (len (cons (.bvLit 8 7) nil)) (n64 2)) (.eval 5)
#guard !ok? [] [] (.eq (len (cons (.bvLit 8 7) nil)) (n64 1)) (.eval 1)
#guard !ok? [] [listT] (.eq (len (.var 0)) (len (.var 0))) (.eval 5)

-- hyp: there is none in a law without hypotheses
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.hyp 0)

-- simpleDef: a well-typed term without calls evaluates; a call is not shown to, an ill-typed
-- term neither, a payload read neither
#guard ok? [] [u8] (Tm.defined (.var 0)) .simpleDef
#guard ok? [] [u8, listT] (Tm.defined (cons (.var 0) (.var 1))) .simpleDef
#guard !ok? [] [listT] (Tm.defined (len (.var 0))) .simpleDef
#guard !ok? [] [u8] (Tm.defined (cons (.var 0) (.var 0))) .simpleDef
#guard !ok? [] [listT] (Tm.defined (.op1 (.untag 1) (.var 0))) .simpleDef
#guard !ok? [] [u8] (.eq (.var 0) (.bvLit 8 0)) .simpleDef

-- norm: claims with one normal form; `x == y` is not `true`
#guard ok? [] [u8, u8] (.eq (.op1 .fst (.op2 .pair (.var 0) (.var 1))) (.var 0)) (.norm .tt (.eval 0))
#guard !ok? [] [u8, u8] (.eq (.var 0) (.var 1)) (.norm .tt (.eval 0))
-- the second component is dropped only when it is a value: a call may trap
#guard !ok? [] [u8, listT] (.eq (.op1 .fst (.op2 .pair (.var 0) (len (.var 1)))) (.var 0))
  (.norm .tt (.eval 0))

-- unfold: the body at the argument, nothing else; the argument must be shown to evaluate
#guard ok? [] [] (.eq (len nil) (n64 0))
  (.unfold false (.eq (.var 9) (n64 0)) 9 0 nil .simpleDef (.norm .tt (.eval 0)))
#guard !ok? [] [] (.eq (len nil) (n64 1))
  (.unfold false (.eq (.var 9) (n64 1)) 9 0 nil .simpleDef (.norm .tt (.eval 0)))
#guard !ok? [] [listT] (.eq (len (.op1 (.untag 1) (.var 0))) (n64 0))
  (.unfold false (.eq (.var 9) (n64 0)) 9 0 (.op1 (.untag 1) (.var 0)) .simpleDef (.eval 0))
-- no function 3
#guard !ok? [] [] (.eq (.call 3 nil) (n64 0))
  (.unfold false (.eq (.var 9) (n64 0)) 9 3 nil .simpleDef (.norm .tt (.eval 0)))

-- inst: a lemma at well-typed arguments shown to evaluate; its claim, not another
def refl8 : Law := { tys := [u8], claim := .eq (.var 0) (.var 0) }
#guard ok? [refl8] [u8] (.eq (.var 0) (.var 0)) (.inst 0 [.var 0] [.simpleDef] [])
#guard !ok? [refl8] [u8, u8] (.eq (.var 0) (.var 1)) (.inst 0 [.var 0] [.simpleDef] [])
-- an argument of another type
#guard !ok? [refl8] [listT] (.eq (.var 0) (.var 0)) (.inst 0 [.var 0] [.simpleDef] [])
-- an argument not shown to evaluate
#guard !ok? [{ tys := [u64], claim := .eq (.var 0) (.var 0) }] [listT]
  (.eq (len (.var 0)) (len (.var 0))) (.inst 0 [len (.var 0)] [.simpleDef] [])
-- no lemma 1; too few arguments
#guard !ok? [refl8] [u8] (.eq (.var 0) (.var 0)) (.inst 1 [.var 0] [.simpleDef] [])
#guard !ok? [refl8] [u8] (.eq (.var 0) (.var 0)) (.inst 0 [] [] [])
-- a lemma with a rigid variable is not a law (`checkLaw` refuses the context)
#guard !ok? [{ refl8 with rigid := [0] }] [u8] (.eq (.var 0) (.var 0)) (.inst 0 [.var 0] [.simpleDef] [])

-- rw: only with a proved equation
#guard !ok? [] [u8, u8] (.eq (.var 0) (.var 1))
  (.rw false (.eq (.var 9) (.var 1)) 9 (.var 0) (.var 1) (.hyp 0) .simpleDef)

-- cases: both cases are needed, on a term shown to be a Boolean
#guard ok? [] [.bool] (.eq (.var 0) (.var 0)) (.cases (.var 0) .simpleDef .simpleDef .simpleDef)
#guard !ok? [] [.bool] (.eq (.var 0) (.var 0)) (.cases (.var 0) .simpleDef .simpleDef (.hyp 7))
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.cases (.var 0) .simpleDef .simpleDef .simpleDef)

-- induction: one proof per constructor, on a variable of a datatype, generalizing it
#guard ok? [] [listT] (.eq (.var 0) (.var 0)) (.induct 0 [0] [.simpleDef, .simpleDef])
#guard !ok? [] [listT] (.eq (.var 0) (.var 0)) (.induct 0 [0] [.simpleDef])
#guard !ok? [] [listT] (.eq (.var 0) (.var 0)) (.induct 0 [] [.simpleDef, .simpleDef])
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.induct 0 [0] [.simpleDef, .simpleDef])
-- the induction hypothesis is the claim at the tail (variable 2 of the second case), not at
-- any list: `len(xs) == 0` is false, and its "proof" by the hypothesis at the whole list fails
#guard !ok? [] [listT] (.eq (len (.var 0)) (n64 0))
  (.induct 0 [0] [.unfold false (.eq (.var 9) (n64 0)) 9 0 nil .simpleDef (.norm .tt (.eval 0)),
    .inst 0 [cons (.var 1) (.var 2), .var 1, .var 2] [.simpleDef, .simpleDef, .simpleDef] []])

-- bv: a certificate is checked; the claim must be over words
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.bv "")
#guard !ok? [] [listT] (.eq (.var 0) (.var 0)) (.bv "")

-- absurd needs a proof of `false`; nothing proves the closed claim `false`
#guard !ok? [] [] .ff (.eval 0)
#guard !ok? [] [] .ff (.absurd (.eval 0))
#guard !ok? [] [] .ff (.norm .tt (.eval 0))
#guard !ok? [] [] .ff .simpleDef
