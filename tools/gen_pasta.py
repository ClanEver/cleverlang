#!/usr/bin/env python3
"""Writes lib/crypto/pasta.clv: the two Pasta fields, Fp (Pallas base field = Vesta scalar
field) and Fq (Vesta base field = Pallas scalar field), from one template.

Both moduli are 2^254 + c with c below 2^126 and have limbs [p0, p1, 0, 2^62]; only p0, p1,
-p^-1 mod 2^64 and R^2 mod p differ, so the field code is written once (Clever has no
generics) and instantiated twice. The constants are computed here, not copied.

  python3 tools/gen_pasta.py            # rewrite lib/crypto/pasta.clv
  python3 tools/gen_pasta.py --check    # exit 1 if it is out of date (tests/run.sh)
"""
import os, sys

FIELDS = [
    ("fp", "FP", "Fp", 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001,
     "the Pallas base field (Vesta's scalar field)"),
    ("fq", "FQ", "Fq", 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001,
     "the Vesta base field (Pallas's scalar field)"),
]

TEMPLATE = r'''const @U@_P0: U64 = @p0@
const @U@_P1: U64 = @p1@
const @U@_P3: U64 = 0x4000000000000000
const @U@_PINV: U64 = @pinv@                    // -p^-1 mod 2^64
const @U@_R2: Array<U64, 4> = @r2@           // R^2 mod p

// t[i..i+4] += a * bi, where t[i+4] is zero on entry.
inline fun @F@Row(t: &mut Array<U64, 8>, a: &Array<U64, 4>, bi: U64, i: U32) {
  var c = false
  for (j in 0u32 until 4) {
    val (s, co) = addCarry(t[i + j], a[j] *% bi, c)
    t[i + j] = s
    c = co
  }
  val (hi0, _) = addCarry(mulHi(a[3], bi), 0, c)
  var d = false
  for (j in 0u32 until 3) {
    val (s, co) = addCarry(t[i + j + 1], mulHi(a[j], bi), d)
    t[i + j + 1] = s
    d = co
  }
  val (hi, _) = addCarry(hi0, 0, d)
  t[i + 4] = hi
}

// One Montgomery round on the four live limbs [r0, r1, r2, r3] (the low half of the
// product, as in zakura-pasta-curves' montgomery_reduce_low_lazy): k = r0 * (-1/p), then
// (r + k p) / 2^64. Limb 2 of p is zero and limb 3 is 2^62, so k p costs two multiplies.
inline fun @F@Round(r: &mut Array<U64, 4>) {
  val k = r[0] *% @U@_PINV
  val (_, c0) = addCarry(r[0], k *% @U@_P0, false)
  val (s0, c1) = addCarry(r[1], k *% @U@_P1, c0)
  val (s1, c2) = addCarry(r[2], 0, c1)
  val (s2, c3) = addCarry(r[3], k << 62, c2)
  val top = (k >> 2) +% select(c3, 1u64, 0u64)
  // the high halves of k p0 and k p1, one limb up
  val (u0, d0) = addCarry(s0, mulHi(k, @U@_P0), false)
  val (u1, d1) = addCarry(s1, mulHi(k, @U@_P1), d0)
  val (u2, d2) = addCarry(s2, 0, d1)
  val (u3, _) = addCarry(top, 0, d2)
  r[0] = u0
  r[1] = u1
  r[2] = u2
  r[3] = u3
}

// a - p if a >= p, else a (for a < 2 p).
inline fun @F@Canon(a: Array<U64, 4>): Array<U64, 4> {
  val (d0, b0) = subBorrow(a[0], @U@_P0, false)
  val (d1, b1) = subBorrow(a[1], @U@_P1, b0)
  val (d2, b2) = subBorrow(a[2], 0, b1)
  val (d3, b3) = subBorrow(a[3], @U@_P3, b2)
  [select(b3, a[0], d0), select(b3, a[1], d1), select(b3, a[2], d2), select(b3, a[3], d3)]
}

// Montgomery reduction of t < p R: t / R mod p, canonical. The low half is cancelled in
// four rounds on four limbs, then the high half is added once:
// (t_lo + Q p) / R <= p and t_hi < p, so the sum is below 2 p and fits four limbs.
inline fun @F@Reduce(t: &Array<U64, 8>): Array<U64, 4> {
  var r: Array<U64, 4> = [t[0], t[1], t[2], t[3]]
  for (i in 0u32 until 4) { @F@Round(r) }
  val (s0, c0) = addCarry(r[0], t[4], false)
  val (s1, c1) = addCarry(r[1], t[5], c0)
  val (s2, c2) = addCarry(r[2], t[6], c1)
  val (s3, _) = addCarry(r[3], t[7], c2)
  @F@Canon([s0, s1, s2, s3])
}

// a * b / R mod p (the Montgomery product), for canonical a and b.
inline fun @F@Mul(a: Array<U64, 4>, b: Array<U64, 4>): Array<U64, 4> {
  var t: Array<U64, 8> = [0; 8]
  for (i in 0u32 until 4) { @F@Row(t, a, b[i], i) }
  @F@Reduce(t)
}

// a * a / R mod p: the six cross products once, doubled, plus the squares.
inline fun @F@Sq(a: Array<U64, 4>): Array<U64, 4> {
  val p01 = mulWide(a[0], a[1])
  val p02 = mulWide(a[0], a[2])
  val p03 = mulWide(a[0], a[3])
  val p12 = mulWide(a[1], a[2])
  val p13 = mulWide(a[1], a[3])
  val p23 = mulWide(a[2], a[3])
  val x1 = p01.truncU64()
  val (x2, e2) = addCarry((p01 >> 64).truncU64(), p02.truncU64(), false)
  val (x3, e3) = addCarry((p02 >> 64).truncU64(), p03.truncU64(), e2)
  val (x4, e4) = addCarry((p03 >> 64).truncU64(), p13.truncU64(), e3)
  val (x5, e5) = addCarry((p13 >> 64).truncU64(), p23.truncU64(), e4)
  val (x6, e6) = addCarry((p23 >> 64).truncU64(), 0, e5)
  val (y3, f3) = addCarry(x3, p12.truncU64(), false)
  val (y4, f4) = addCarry(x4, (p12 >> 64).truncU64(), f3)
  val (y5, f5) = addCarry(x5, 0, f4)
  val (y6, f6) = addCarry(x6, 0, f5)
  val x7 = select(e6, 1u64, 0u64) +% select(f6, 1u64, 0u64)
  val s0 = mulWide(a[0], a[0])
  val s1 = mulWide(a[1], a[1])
  val s2 = mulWide(a[2], a[2])
  val s3 = mulWide(a[3], a[3])
  val (t1, g1) = addCarry(x1 << 1, (s0 >> 64).truncU64(), false)
  val (t2, g2) = addCarry((x2 << 1) | (x1 >> 63), s1.truncU64(), g1)
  val (t3, g3) = addCarry((y3 << 1) | (x2 >> 63), (s1 >> 64).truncU64(), g2)
  val (t4, g4) = addCarry((y4 << 1) | (y3 >> 63), s2.truncU64(), g3)
  val (t5, g5) = addCarry((y5 << 1) | (y4 >> 63), (s2 >> 64).truncU64(), g4)
  val (t6, g6) = addCarry((y6 << 1) | (y5 >> 63), s3.truncU64(), g5)
  val (t7, _) = addCarry((x7 << 1) | (y6 >> 63), (s3 >> 64).truncU64(), g6)
  val t: Array<U64, 8> = [s0.truncU64(), t1, t2, t3, t4, t5, t6, t7]
  @F@Reduce(t)
}

// a + b mod p, canonical.
inline fun @F@Add(a: Array<U64, 4>, b: Array<U64, 4>): Array<U64, 4> {
  val (s0, c0) = addCarry(a[0], b[0], false)
  val (s1, c1) = addCarry(a[1], b[1], c0)
  val (s2, c2) = addCarry(a[2], b[2], c1)
  val (s3, _) = addCarry(a[3], b[3], c2)     // a + b < 2 p < 2^256: no carry out
  @F@Canon([s0, s1, s2, s3])
}

// a - b mod p, canonical.
inline fun @F@Sub(a: Array<U64, 4>, b: Array<U64, 4>): Array<U64, 4> {
  val (d0, b0) = subBorrow(a[0], b[0], false)
  val (d1, b1) = subBorrow(a[1], b[1], b0)
  val (d2, b2) = subBorrow(a[2], b[2], b1)
  val (d3, b3) = subBorrow(a[3], b[3], b2)
  val m = 0u64 -% select(b3, 1u64, 0u64)     // add p back iff it borrowed
  val (e0, k0) = addCarry(d0, @U@_P0 & m, false)
  val (e1, k1) = addCarry(d1, @U@_P1 & m, k0)
  val (e2, k2) = addCarry(d2, 0, k1)
  val (e3, _) = addCarry(d3, @U@_P3 & m, k2)
  [e0, e1, e2, e3]
}

// To and from Montgomery form.
fun @F@ToMont(a: Array<U64, 4>): Array<U64, 4> = @F@Mul(a, @U@_R2)
fun @F@FromMont(a: Array<U64, 4>): Array<U64, 4> = @F@Mul(a, [1, 0, 0, 0])

'''

EXPORTS = r'''// ---------------------------------------------------------------------------------------
// Exports for tests and benchmarks (plain integers in, plain integers out).

export fun fp_mul(out: &mut Array<U64, 4>, a: &Array<U64, 4>, b: &Array<U64, 4>) {
  val r = fpFromMont(fpMul(fpToMont([a[0], a[1], a[2], a[3]]), fpToMont([b[0], b[1], b[2], b[3]])))
  for (i in 0u32 until 4) { out[i] = r[i] }
}

export fun fp_sq(out: &mut Array<U64, 4>, a: &Array<U64, 4>) {
  val r = fpFromMont(fpSq(fpToMont([a[0], a[1], a[2], a[3]])))
  for (i in 0u32 until 4) { out[i] = r[i] }
}

export fun fp_add(out: &mut Array<U64, 4>, a: &Array<U64, 4>, b: &Array<U64, 4>) {
  val r = fpAdd([a[0], a[1], a[2], a[3]], [b[0], b[1], b[2], b[3]])
  for (i in 0u32 until 4) { out[i] = r[i] }
}

export fun fp_sub(out: &mut Array<U64, 4>, a: &Array<U64, 4>, b: &Array<U64, 4>) {
  val r = fpSub([a[0], a[1], a[2], a[3]], [b[0], b[1], b[2], b[3]])
  for (i in 0u32 until 4) { out[i] = r[i] }
}

// Benchmarks on Montgomery-form values: x <- x * y, n times (latency), and four
// independent chains of n multiplies each (throughput); the same for squaring.
export fun fp_mul_chain(x: &mut Array<U64, 4>, y: &Array<U64, 4>, n: U32) {
  var a: Array<U64, 4> = [x[0], x[1], x[2], x[3]]
  val b: Array<U64, 4> = [y[0], y[1], y[2], y[3]]
  for (i in 0u32 until n) { a = fpMul(a, b) }
  for (i in 0u32 until 4) { x[i] = a[i] }
}

export fun fp_sq_chain(x: &mut Array<U64, 4>, n: U32) {
  var a: Array<U64, 4> = [x[0], x[1], x[2], x[3]]
  for (i in 0u32 until n) { a = fpSq(a) }
  for (i in 0u32 until 4) { x[i] = a[i] }
}

export fun fp_mul_tput(x: &mut Array<U64, 16>, y: &Array<U64, 4>, n: U32) {
  var a: Array<U64, 4> = [x[0], x[1], x[2], x[3]]
  var b: Array<U64, 4> = [x[4], x[5], x[6], x[7]]
  var c: Array<U64, 4> = [x[8], x[9], x[10], x[11]]
  var d: Array<U64, 4> = [x[12], x[13], x[14], x[15]]
  val m: Array<U64, 4> = [y[0], y[1], y[2], y[3]]
  for (i in 0u32 until n) {
    a = fpMul(a, m)
    b = fpMul(b, m)
    c = fpMul(c, m)
    d = fpMul(d, m)
  }
  for (i in 0u32 until 4) {
    x[i] = a[i]
    x[i + 4] = b[i]
    x[i + 8] = c[i]
    x[i + 12] = d[i]
  }
}
'''

HEADER = """// GENERATED by tools/gen_pasta.py; do not edit.
//
// The Pasta fields of Halo 2: Fp = GF(p) and Fq = GF(q), with
//   p = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001,
//   q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001.
// Elements are four 64-bit limbs in Montgomery form (x R mod m, R = 2^256), canonical (below
// m) between operations. Both moduli have limbs [m0, m1, 0, 2^62]: in the Montgomery rounds
// the product with limb 2 vanishes and the product with limb 3 is a shift, which the code
// spells out. Products are two carry chains per row (low halves `x *% y` through one
// `addCarry` chain, high halves `mulHi(x, y)` through another), as in lib/crypto/x25519.clv.
"""

def h(x):
    return "0x%016X" % x

def field(prefix, upper, name, m, what):
    limbs = [(m >> (64 * i)) & (2**64 - 1) for i in range(4)]
    assert limbs[2] == 0 and limbs[3] == 1 << 62 and m.bit_length() == 255
    pinv = (-pow(m, -1, 2**64)) % 2**64
    r2 = (2**512) % m
    r2l = [(r2 >> (64 * i)) & (2**64 - 1) for i in range(4)]
    r2s = "[%s, %s, %s,\n                           %s]" % tuple(h(x) for x in r2l)
    t = TEMPLATE
    for k, v in [("F", prefix), ("U", upper), ("p0", h(limbs[0])), ("p1", h(limbs[1])),
                 ("pinv", h(pinv)), ("r2", r2s)]:
        t = t.replace("@%s@" % k, v)
    return "\n// ======== %s: %s ========\n\n" % (name, what) + t

def exports(prefix, upper):
    e = EXPORTS.replace("fp_", prefix + "_")
    for f in ["Mul", "Sq", "Add", "Sub", "ToMont", "FromMont"]:
        e = e.replace("fp" + f, prefix + f)
    return e

def render():
    out = HEADER
    for f in FIELDS:
        out += field(*f)
    for f in FIELDS:
        out += "\n" + exports(f[0], f[1])
    return out

if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lib", "crypto", "pasta.clv")
    text = render()
    if "--check" in sys.argv:
        sys.exit(0 if open(path).read() == text else "lib/crypto/pasta.clv is out of date (python3 tools/gen_pasta.py)")
    open(path, "w").write(text)
