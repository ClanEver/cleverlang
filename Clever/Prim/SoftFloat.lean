/-!
# Clever.Prim.SoftFloat — IEEE 754 binary32/binary64 on bit patterns (SPEC-v3 §5.7)

The reference semantics of every float operation, on the bit patterns (`Nat`s below 2^32 or
2^64) that floats are in Flow: round to nearest, ties to even, no contraction, subnormals
kept, and every NaN result the canonical quiet NaN (`0x7FC00000` / `0x7FF8000000000000`,
the payload is never observable, §5.7). Each operation computes the exact result (an
integer times a power of two, or for `/` and `sqrt` a truncated one with a sticky bit) and
rounds it once, so the reference does not depend on the host's floating-point unit.

This file imports nothing: the Lean model (`Clever/Backend/LeanModel.lean`) prints its text
into every model that uses floats, so the interpreter and the model run the same
definitions. Keep it free of `import`s and of anything outside core Lean.
-/

namespace Clever.SoftFloat

/-- A binary interchange format: exponent bits and stored fraction bits. -/
structure Fmt where
  eb : Nat
  mb : Nat

def f32 : Fmt := ⟨8, 23⟩
def f64 : Fmt := ⟨11, 52⟩

namespace Fmt
def bias (f : Fmt) : Nat := 2 ^ (f.eb - 1) - 1
def expMax (f : Fmt) : Nat := 2 ^ f.eb - 1
def signBit (f : Fmt) : Nat := 2 ^ (f.eb + f.mb)
def qnan (f : Fmt) : Nat := f.expMax * 2 ^ f.mb + 2 ^ (f.mb - 1)
def inf (f : Fmt) (neg : Bool) : Nat := (if neg then f.signBit else 0) + f.expMax * 2 ^ f.mb
def zero (f : Fmt) (neg : Bool) : Nat := if neg then f.signBit else 0
end Fmt

/-- A decoded float. A finite value is `(-1)^neg * m * 2^e` (`m = 0` is a signed zero). -/
inductive Cls where
  | nan
  | inf (neg : Bool)
  | fin (neg : Bool) (m : Nat) (e : Int)

def decode (f : Fmt) (x : Nat) : Cls :=
  let neg := (x / f.signBit) % 2 == 1
  let ef := (x / 2 ^ f.mb) % 2 ^ f.eb
  let fr := x % 2 ^ f.mb
  if ef == f.expMax then (if fr == 0 then .inf neg else .nan)
  else if ef == 0 then .fin neg fr (1 - (f.bias : Int) - f.mb)
  else .fin neg (fr + 2 ^ f.mb) ((ef : Int) - f.bias - f.mb)

/-- Number of bits of `n` (`0` for `0`). -/
def bitLen (n : Nat) : Nat := Nat.log2 n + (if n == 0 then 0 else 1)

def pow2 (k : Int) : Nat := 2 ^ k.toNat

/-- Round `(-1)^neg * m * 2^e` to the format, ties to even. -/
def round (f : Fmt) (neg : Bool) (m : Nat) (e : Int) : Nat :=
  if m == 0 then f.zero neg else
  let top : Int := e + bitLen m - 1
  let emin : Int := 1 - (f.bias : Int)
  -- the exponent of the last kept bit
  let q : Int := max (top - f.mb) (emin - f.mb)
  let (m', q) :=
    if q ≤ e then (m * pow2 (e - q), q)
    else
      let s := (q - e).toNat
      let k := m / 2 ^ s
      let r := m % 2 ^ s
      let half := 2 ^ (s - 1)
      let k := if r > half || (r == half && k % 2 == 1) then k + 1 else k
      if k == 2 ^ (f.mb + 1) then (k / 2, q + 1) else (k, q)
  let sgn := if neg then f.signBit else 0
  if m' < 2 ^ f.mb then sgn + m'   -- subnormal (q = emin - mb) or zero
  else
    let be : Int := q + f.mb + f.bias
    if be ≥ f.expMax then f.inf neg
    else sgn + be.toNat * 2 ^ f.mb + (m' - 2 ^ f.mb)

/-- Exact `x + y` of two finite values, then rounded. -/
def addFin (f : Fmt) (nx : Bool) (mx : Nat) (ex : Int) (ny : Bool) (my : Nat) (ey : Int) : Nat :=
  let e := min ex ey
  let x : Int := (mx * pow2 (ex - e) : Nat)
  let y : Int := (my * pow2 (ey - e) : Nat)
  let s := (if nx then -x else x) + (if ny then -y else y)
  if s == 0 then f.zero (nx && ny)   -- exact zero: -0 only for (-0) + (-0)
  else round f (s < 0) s.natAbs e

def add (f : Fmt) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => f.qnan
  | .inf na, .inf nb => if na == nb then f.inf na else f.qnan
  | .inf na, _ => f.inf na
  | _, .inf nb => f.inf nb
  | .fin na ma ea, .fin nb mb eb => addFin f na ma ea nb mb eb

def neg (f : Fmt) (a : Nat) : Nat := (a + f.signBit) % (2 * f.signBit)
def abs (f : Fmt) (a : Nat) : Nat := a % f.signBit

def sub (f : Fmt) (a b : Nat) : Nat := add f a (neg f b)

def mul (f : Fmt) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => f.qnan
  | .inf na, .inf nb => f.inf (na != nb)
  | .inf na, .fin nb m _ | .fin nb m _, .inf na => if m == 0 then f.qnan else f.inf (na != nb)
  | .fin na ma ea, .fin nb mb eb => round f (na != nb) (ma * mb) (ea + eb)

def div (f : Fmt) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => f.qnan
  | .inf _, .inf _ => f.qnan
  | .inf na, .fin nb _ _ => f.inf (na != nb)
  | .fin na _ _, .inf nb => f.zero (na != nb)
  | .fin na ma ea, .fin nb mb eb =>
    let n := na != nb
    if mb == 0 then (if ma == 0 then f.qnan else f.inf n)
    else if ma == 0 then f.zero n
    else
      -- a quotient of at least mb + 4 bits, then a sticky bit
      let k := f.mb + 4 + bitLen mb
      let num := ma * 2 ^ k
      let qt := num / mb
      let r := num % mb
      let e : Int := ea - eb - k
      if r == 0 then round f n qt e else round f n (2 * qt + 1) (e - 1)

/-- `⌊√n⌋` (Newton's method from above). -/
def isqrt (n : Nat) : Nat :=
  if n < 2 then n else
  let rec go (x : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => x
    | fuel + 1 =>
      let y := (x + n / x) / 2
      if y ≥ x then x else go y fuel
  go (2 ^ ((bitLen n + 1) / 2)) (bitLen n + 8)

def sqrt (f : Fmt) (a : Nat) : Nat :=
  match decode f a with
  | .nan => f.qnan
  | .inf true => f.qnan
  | .inf false => f.inf false
  | .fin n m e =>
    if m == 0 then a   -- √±0 = ±0
    else if n then f.qnan
    else
      let (m, e) := if e % 2 == 0 then (m, e) else (2 * m, e - 1)
      let k := f.mb + 4
      let num := m * 4 ^ k
      let s := isqrt num
      let e' : Int := e / 2 - k
      if s * s == num then round f false s e' else round f false (2 * s + 1) (e' - 1)

/-- `a * b + c` with one rounding. -/
def fma (f : Fmt) (a b c : Nat) : Nat :=
  match decode f a, decode f b, decode f c with
  | .nan, _, _ | _, .nan, _ | _, _, .nan => f.qnan
  | .inf _, .fin _ 0 _, _ | .fin _ 0 _, .inf _, _ => f.qnan
  | .inf na, .inf nb, cc | .inf na, .fin nb _ _, cc | .fin na _ _, .inf nb, cc =>
    let np := na != nb
    match cc with
    | .inf nc => if nc == np then f.inf np else f.qnan
    | _ => f.inf np
  | .fin _ _ _, .fin _ _ _, .inf nc => f.inf nc
  | .fin na ma ea, .fin nb mb eb, .fin nc mc ec =>
    addFin f (na != nb) (ma * mb) (ea + eb) nc mc ec

/-- IEEE comparisons (`false` when either side is NaN, except `ne`). -/
def cmpFin (nx : Bool) (mx : Nat) (ex : Int) (ny : Bool) (my : Nat) (ey : Int) : Ordering :=
  let e := min ex ey
  let x : Int := (mx * pow2 (ex - e) : Nat)
  let y : Int := (my * pow2 (ey - e) : Nat)
  compare (if nx then -x else x) (if ny then -y else y)

/-- `none` if unordered (a NaN), else the order of `a` and `b`. -/
def cmp (f : Fmt) (a b : Nat) : Option Ordering :=
  let val : Cls → Option (Bool × Nat × Int × Bool)   -- (neg, m, e, isInf)
    | .nan => none
    | .inf n => some (n, 0, 0, true)
    | .fin n m e => some (n, m, e, false)
  match val (decode f a), val (decode f b) with
  | some (na, ma, ea, ia), some (nb, mb, eb, ib) =>
    if ia || ib then
      let r (n i : Bool) : Int := if i then (if n then -1 else 1) else 0
      if ia && ib then some (compare (r na ia) (r nb ib))
      else if ia then some (if na then .lt else .gt)
      else some (if nb then .gt else .lt)
    else some (cmpFin na ma ea nb mb eb)
  | _, _ => none

def eq (f : Fmt) (a b : Nat) : Bool := cmp f a b == some .eq
def ne (f : Fmt) (a b : Nat) : Bool := !(eq f a b)
def lt (f : Fmt) (a b : Nat) : Bool := cmp f a b == some .lt
def le (f : Fmt) (a b : Nat) : Bool := cmp f a b == some .lt || cmp f a b == some .eq
def gt (f : Fmt) (a b : Nat) : Bool := cmp f a b == some .gt
def ge (f : Fmt) (a b : Nat) : Bool := cmp f a b == some .gt || cmp f a b == some .eq

/-- Format conversion (`F32 ↔ F64`); exact when widening. -/
def cvt (src dst : Fmt) (a : Nat) : Nat :=
  match decode src a with
  | .nan => dst.qnan
  | .inf n => dst.inf n
  | .fin n m e => round dst n m e

/-- The integer `v` (`neg` for a negative one, `v` its magnitude) in the format. -/
def ofInt (f : Fmt) (neg : Bool) (v : Nat) : Nat := if v == 0 then 0 else round f neg v 0

/-- The exact rational `num / den` (`den > 0`) in the format. -/
def ofRat (f : Fmt) (neg : Bool) (num den : Nat) : Nat :=
  if num == 0 then f.zero neg else
  let k := f.mb + 4 + bitLen den
  let n := num * 2 ^ k
  let q := n / den
  if n % den == 0 then round f neg q (-(k : Int)) else round f neg (2 * q + 1) (-(k : Int) - 1)

/-- A decimal literal `mant * 10^e10` in the format, rounded to nearest even. -/
def ofDecimal (f : Fmt) (neg : Bool) (mant : Nat) (e10 : Int) : Nat :=
  if e10 ≥ 0 then ofRat f neg (mant * 10 ^ e10.toNat) 1
  else ofRat f neg mant (10 ^ (-e10).toNat)

/-- Truncation toward zero: `(neg, magnitude)` of the integer part, `none` for NaN and ±∞. -/
def truncInt (f : Fmt) (a : Nat) : Option (Bool × Nat) :=
  match decode f a with
  | .fin n m e => some (n, if e ≥ 0 then m * pow2 e else m / pow2 (-e))
  | _ => none

/-- Does `a` truncate to an integer of `bits` bits (signed or not)? -/
def toIntOk (f : Fmt) (signed : Bool) (bits : Nat) (a : Nat) : Bool :=
  match truncInt f a with
  | none => false
  | some (n, v) =>
    if v == 0 then true
    else if signed then (if n then v ≤ 2 ^ (bits - 1) else v < 2 ^ (bits - 1))
    else !n && v < 2 ^ bits

/-- The truncated integer as `bits`-bit two's complement; `0` when it does not fit. -/
def toInt (f : Fmt) (signed : Bool) (bits : Nat) (a : Nat) : Nat :=
  if !toIntOk f signed bits a then 0 else
  match truncInt f a with
  | some (true, v) => (2 ^ bits - v) % 2 ^ bits
  | some (false, v) => v
  | none => 0

/-- `toBits()`: the bits, with every NaN the canonical quiet NaN. -/
def canon (f : Fmt) (a : Nat) : Nat :=
  match decode f a with
  | .nan => f.qnan
  | _ => a

/-- Render as `clever run` does (SPEC-v3 §0.8 F7): `f32:0x3fc00000`. -/
def render (f : Fmt) (a : Nat) : String :=
  let digits := (f.eb + f.mb + 1) / 4
  let h := String.ofList (Nat.toDigits 16 (canon f a))
  s!"f{f.eb + f.mb + 1}:0x" ++ String.ofList (List.replicate (digits - h.length) '0') ++ h

end Clever.SoftFloat
