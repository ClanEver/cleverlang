import Clever.Kernel.Kernel

/-!
Executable soundness and functional tests for the verified `linear` (`Clever/Kernel/Linear.lean`)
and `ring` (`Clever/Kernel/Ring.lean`) kernel certificate checkers.
-/

open Clever.Kernel

private def x64 : Tm (.bv 64) := .var 0 64
private def y64 : Tm (.bv 64) := .var 1 64
private def z64 : Tm (.bv 64) := .var 2 64

private def x128 : Tm (.bv 128) := .var 0 128
private def y128 : Tm (.bv 128) := .var 1 128

private def imp (h c : Tm .bool) : Tm .bool := .bor (.bnot h) c

private def checkLinProved (claim : Tm .bool) : Bool :=
  match proveLinear? claim with
  | some cert => (checkLaw [] claim (.linear claim cert)).isOk
  | none => false

private def checkRingProved (claim : Tm .bool) (cert : RingCert := []) : Bool :=
  (checkLaw [] claim (.ring claim cert)).isOk

-- 1. Linear arithmetic over 64-bit and 128-bit words (wrapping add/sub, mul-const,
--    div/rem-const, shift-const, widening/narrowing casts, traps via `assert`).

-- Transitivity of unsigned inequalities (64-bit)
#guard checkLinProved
  (imp (.band (.cmp .ult x64 y64) (.cmp .ult y64 z64)) (.cmp .ult x64 z64))

-- Non-wrapping addition bound: x < 1000 && y < 2000 => x +% y < 3000
#guard checkLinProved
  (imp (.band (.cmp .ult x64 (.lit 64 1000)) (.cmp .ult y64 (.lit 64 2000)))
    (.cmp .ult (.bin .add x64 y64) (.lit 64 3000)))

-- Non-wrapping subtraction roundtrip: y <= x => (x -% y) +% y == x
#guard checkLinProved
  (imp (.cmp .ule y64 x64) (.cmp .eq (.bin .add (.bin .sub x64 y64) y64) x64))

-- Constant multiplication & shift equivalence: x < 2^60 => (x << 3) == 8 *% x
#guard checkLinProved
  (imp (.cmp .ult x64 (.lit 64 (2 ^ 60)))
    (.cmp .eq (.bin .shl x64 (.lit 64 3)) (.bin .mul (.lit 64 8) x64)))

-- Division + remainder reconstruction (64-bit): (x / 64) *% 64 +% (x % 64) == x
#guard checkLinProved
  (.cmp .eq
    (.bin .add (.bin .mul (.bin .udiv x64 (.lit 64 64)) (.lit 64 64)) (.bin .urem x64 (.lit 64 64)))
    x64)

-- Logical right shift vs division: (x >> 6) == x / 64 (BLAKE2b / SHA-512 block count)
#guard checkLinProved
  (.cmp .eq (.bin .lshr x64 (.lit 64 6)) (.bin .udiv x64 (.lit 64 64)))

-- Widening cast preserves range (64-bit -> 128-bit): cast128(x) + cast128(y) < 2^65
#guard checkLinProved
  (.cmp .ult (.bin .add (.cast 128 x64) (.cast 128 y64)) (.lit 128 (2 ^ 65)))

-- Narrowing cast after bound: x < 256 => cast64(cast8(x)) == x
#guard checkLinProved
  (imp (.cmp .ult x64 (.lit 64 256)) (.cmp .eq (.cast 64 (.cast 8 x64)) x64))

-- Checked arithmetic guard (`assert`): x < 2^63 && y < 2^63 => assert(x +% y >= x, x +% y < 2^64)
#guard checkLinProved
  (imp (.band (.cmp .ult x64 (.lit 64 (2 ^ 63))) (.cmp .ult y64 (.lit 64 (2 ^ 63))))
    (.assert (.cmp .ule x64 (.bin .add x64 y64)) (.cmp .ule (.bin .add x64 y64) (.lit 64 (2 ^ 64 - 2)))))

-- ML-KEM style 16-bit Barrett range: x < 3329 && y < 3329 => x +% y < 6658
private def x16 : Tm (.bv 16) := .var 0 16
private def y16 : Tm (.bv 16) := .var 1 16
#guard checkLinProved
  (imp (.band (.cmp .ult x16 (.lit 16 3329)) (.cmp .ult y16 (.lit 16 3329)))
    (.cmp .ult (.bin .add x16 y16) (.lit 16 6658)))

-- 128-bit arithmetic: x < 2^120 && y < 2^120 => x +% y < 2^121
#guard checkLinProved
  (imp (.band (.cmp .ult x128 (.lit 128 (2 ^ 120))) (.cmp .ult y128 (.lit 128 (2 ^ 120))))
    (.cmp .ult (.bin .add x128 y128) (.lit 128 (2 ^ 121))))

-- Negative tests for `linear`: false / trapping claims MUST be rejected!
#guard (proveLinear? (.cmp .ult x64 (.lit 64 10))).isNone
#guard (proveLinear? (.cmp .eq (.bin .add x64 (.lit 64 1)) x64)).isNone
#guard !(checkLinear (.blit false) [])
#guard !(checkLinear (.assert (.cmp .ult x64 (.lit 64 10)) (.blit true)) [])
-- Forged empty/bad certificate rejected even on valid claim:
#guard !(checkLinear (imp (.cmp .ult x64 (.lit 64 5)) (.cmp .ult x64 (.lit 64 10))) [])
#guard !(checkLaw [] (.blit false) (.linear (.blit false) [[]])).isOk

-- 2. Multivariate polynomial ring identities over BitVec w (64-bit & 128-bit)

-- Difference of squares (64-bit): (x +% y) *% (x -% y) == x *% x -% y *% y
#guard checkRingProved
  (.cmp .eq
    (.bin .mul (.bin .add x64 y64) (.bin .sub x64 y64))
    (.bin .sub (.bin .mul x64 x64) (.bin .mul y64 y64)))

-- Montgomery inverse identity mod 2^64 (Curve25519 / Pasta / Safegcd):
-- m0 = 0xFFFFFFFFFFFFFFED (= -19 mod 2^64), inv = 0x79435E50D79435E5 => (x *% m0) *% inv == x
private def p25519_m0 : Nat := 0xFFFFFFFFFFFFFFED
private def p25519_inv64 : Nat := 0x79435E50D79435E5
#guard (p25519_m0 * p25519_inv64) % (2 ^ 64) == 1
#guard checkRingProved
  (.cmp .eq
    (.bin .mul (.bin .mul x64 (.lit 64 p25519_m0)) (.lit 64 p25519_inv64))
    x64)

-- Distributive & associative quadratic identity (128-bit):
-- (x +% y) *% (x +% y) == x *% x +% (2 *% x *% y) +% y *% y
#guard checkRingProved
  (.cmp .eq
    (.bin .mul (.bin .add x128 y128) (.bin .add x128 y128))
    (.bin .add (.bin .add (.bin .mul x128 x128) (.bin .mul (.bin .mul (.lit 128 2) x128) y128))
      (.bin .mul y128 y128)))

-- Conditional ideal-membership certificate:
-- x == y => x *% x == y *% y  with cofactor c₀ = x + y (atoms: 0 = x, 1 = y)
#guard checkRingProved
  (imp (.cmp .eq x64 y64) (.cmp .eq (.bin .mul x64 x64) (.bin .mul y64 y64)))
  [[([(0, 1)], 1), ([(1, 1)], 1)]]

-- Negative tests for `ring`: false identities, wrong cofactors, and trapping claims rejected!
#guard !checkRingProved (.cmp .eq (.bin .add x64 y64) (.bin .mul x64 y64))
#guard !checkRingProved (.cmp .eq x64 (.bin .add x64 (.lit 64 1)))
#guard !checkRingProved
  (imp (.cmp .eq x64 y64) (.cmp .eq (.bin .mul x64 x64) (.bin .mul y64 y64)))
  [[([(0, 1)], 1)]]
-- Trapping claim rejected even if algebraically equal:
#guard !checkRingProved (.cmp .eq (.assert (.cmp .ult x64 (.lit 64 10)) x64) x64)

def main : IO Unit := IO.println "linear_ring: ok"
