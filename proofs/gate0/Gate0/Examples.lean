/-
Gate 0, part 5: the kernel at work on concrete laws (each checked by Lean's kernel running
`check`, with `decide`).

* The standard book (`stdBook`) is well formed.
* Small closed laws check with both evaluators, and they agree (`check_acc_eq_ref`).
* `u64.add (2^64 - 1) 1 = 0` and a Bytes law check with the accelerated evaluator. With the
  reference evaluator the same `check` call is the same function (`check_acc_eq_ref`), but
  running it means 2^64 unary steps: that is the wall acceleration removes.
* A ∀-law proved by induction, checked by the kernel.
-/
import Gate0.Accel

namespace Gate0

def stdBook : Book :=
  [ ⟨"bytes.length", (.list .nat, .unit, .nat), bytesLengthBody⟩
  , ⟨"bytes.append", (.list .nat, .list .nat, .list .nat), bytesAppendBody⟩
  , ⟨"u64.mul", (.nat, .nat, .nat), u64MulBody⟩
  , ⟨"u64.add", (.nat, .nat, .nat), u64AddBody⟩
  , ⟨"nat.mul", (.nat, .nat, .nat), natMulBody⟩
  , ⟨"nat.add", (.nat, .nat, .nat), natAddBody⟩ ]

theorem stdBook_wf : stdBook.wf = true := by decide

/-- The accelerated kernel and the reference kernel. -/
def kAcc := check stdBook (evAcc stdAccel stdBook) [] []
def kRef := check stdBook (evRef stdBook) [] []

def lit3 (a b c : Nat) : Tm := .cons (.lit a) (.cons (.lit b) (.cons (.lit c) (.nil .nat)))

-- 2 + 3 = 5 in U64: both evaluators (the reference one iterates 5 times, then up to 5 more
-- per step for the wrap test)
theorem u64_small_ref :
    kRef (.compute (.call "u64.add" (.lit 2) (.lit 3)) (.lit 5)) =
      some (.eq (.call "u64.add" (.lit 2) (.lit 3)) (.lit 5)) := by decide

theorem u64_small_acc :
    kAcc (.compute (.call "u64.add" (.lit 2) (.lit 3)) (.lit 5)) =
      some (.eq (.call "u64.add" (.lit 2) (.lit 3)) (.lit 5)) := by decide

-- the wrap: (2^64 - 1) + 1 = 0. Accelerated: machine add. Reference: 2^64 unary steps.
theorem u64_wrap_acc :
    kAcc (.compute (.call "u64.add" (.lit (W - 1)) (.lit 1)) (.lit 0)) =
      some (.eq (.call "u64.add" (.lit (W - 1)) (.lit 1)) (.lit 0)) := by decide

-- binary Nat: 2^64 * 2^64 = 2^128, beyond any machine word
set_option maxRecDepth 20000 in
theorem nat_big_acc :
    kAcc (.compute (.call "nat.mul" (.lit W) (.lit W)) (.lit (W * W))) =
      some (.eq (.call "nat.mul" (.lit W) (.lit W)) (.lit (W * W))) := by decide

-- a false closed equation is refuted, not proved
theorem u64_wrong_acc :
    kAcc (.compute (.call "u64.add" (.lit (W - 1)) (.lit 1)) (.lit W)) = none := by decide

-- Bytes as a buffer: length ([1,2,3] ++ [4,5,6]) = 6
theorem bytes_acc :
    kAcc (.compute (.call "bytes.length" (.call "bytes.append" (lit3 1 2 3) (lit3 4 5 6)) .unit)
      (.lit 6)) =
      some (.eq (.call "bytes.length" (.call "bytes.append" (lit3 1 2 3) (lit3 4 5 6)) .unit)
        (.lit 6)) := by decide

-- and the same law through the reference evaluator (list recursion is cheap here)
theorem bytes_ref :
    kRef (.compute (.call "bytes.length" (.call "bytes.append" (lit3 1 2 3) (lit3 4 5 6)) .unit)
      (.lit 6)) =
      some (.eq (.call "bytes.length" (.call "bytes.append" (lit3 1 2 3) (lit3 4 5 6)) .unit)
        (.lit 6)) := by decide

/-! A ∀-law by induction: `canon` is the identity on nats. -/

def canonT (x : Tm) : Tm := .natRec x (.lit 0) (.succ (.var 0))
def canonLaw : Fm := .eq (canonT (.var 0)) (.var 0)

def canonProof : Prf :=
  .ind canonLaw
    (.iotaZ (.lit 0) (.succ (.var 0)))
    (.allI .nat (.impI canonLaw
      (.trans (.iotaS (.var 0) (.lit 0) (.succ (.var 0)))
        (.rewrite (.eq (.succ (canonT (.var 1))) (.succ (.var 0))) (.hyp 0)
          (.refl (.succ (canonT (.var 0))))))))

theorem canon_checks : kAcc canonProof = some (.all .nat canonLaw) := by decide

/-- What the checked law means, by `check_sound`. -/
example : ∀ n, den (Book.fns stdBook) (canonT (.var 0)) (scons (.nat n) junk) = .nat n := by
  intro n
  have h := check_sound stdBook stdBook_wf _ (evAcc_sound stdAccel stdBook) canonProof [] [] _
    junk canon_checks (by intro i τ hi; simp at hi) (by simp)
  exact h (.nat n) (by simp [HasTy])

end Gate0
