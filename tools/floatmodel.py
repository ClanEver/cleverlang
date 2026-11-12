"""IEEE 754 binary32/binary64 for the test models (SPEC-v3 §5.7), independent of the compiler.

Every operation computes its exact result as a `fractions.Fraction` (or, for `sqrt`, an exact
integer square root) and rounds it once to nearest, ties to even, with subnormals and
overflow to infinity. Values are bit patterns (ints); a NaN result is the canonical quiet NaN,
as `toBits` and every rendering show it. `render(w, bits)` is how `clever run` prints a float:
`f32:0x3fc00000`. Python's own `float` is used only through `struct` as a cross-check in
`selftest()`.
"""

from fractions import Fraction
import math
import struct

FMT = {32: (8, 23), 64: (11, 52)}


def qnan(w):
    eb, mb = FMT[w]
    return ((1 << eb) - 1) << mb | 1 << (mb - 1)


def inf(w, neg=False):
    eb, mb = FMT[w]
    return (int(neg) << (eb + mb)) | ((1 << eb) - 1) << mb


def sign_bit(w):
    eb, mb = FMT[w]
    return 1 << (eb + mb)


def decode(w, x):
    """('nan',) | ('inf', neg) | ('fin', neg, Fraction value magnitude)."""
    eb, mb = FMT[w]
    neg = bool(x >> (eb + mb) & 1)
    e = x >> mb & ((1 << eb) - 1)
    f = x & ((1 << mb) - 1)
    bias = (1 << (eb - 1)) - 1
    if e == (1 << eb) - 1:
        return ("nan",) if f else ("inf", neg)
    if e == 0:
        return ("fin", neg, Fraction(f) * Fraction(2) ** (1 - bias - mb))
    return ("fin", neg, Fraction(f | 1 << mb) * Fraction(2) ** (e - bias - mb))


def value(w, x):
    """The signed exact value of a finite float (a Fraction; -0 is 0)."""
    d = decode(w, x)
    assert d[0] == "fin"
    return -d[2] if d[1] else d[2]


def round_frac(w, q, neg_zero=False):
    """Round the exact rational `q` to the format, ties to even. `neg_zero`: the sign of an
    exact zero."""
    eb, mb = FMT[w]
    bias = (1 << (eb - 1)) - 1
    if q == 0:
        return sign_bit(w) if neg_zero else 0
    neg = q < 0
    a = -q if neg else q
    # exponent of the leading bit: 2^e <= a < 2^(e+1)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fraction(2) ** e > a:
        e -= 1
    elif Fraction(2) ** (e + 1) <= a:
        e += 1
    emin = 1 - bias
    quantum = max(e, emin) - mb          # exponent of the last kept bit
    scaled = a / Fraction(2) ** quantum  # the significand in units of the last kept bit
    m = scaled.numerator // scaled.denominator
    rem = scaled - m
    if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and m & 1):
        m += 1
    if m == 1 << (mb + 1):
        m >>= 1
        quantum += 1
    sg = sign_bit(w) if neg else 0
    if m < 1 << mb:
        return sg | m
    be = quantum + mb + bias
    if be >= (1 << eb) - 1:
        return inf(w, neg)
    return sg | be << mb | (m - (1 << mb))


def canon(w, x):
    return qnan(w) if decode(w, x)[0] == "nan" else x


def render(w, x):
    return f"f{w}:0x{canon(w, x):0{w // 4}x}"


def is_zero(w, x):
    d = decode(w, x)
    return d[0] == "fin" and d[2] == 0


def neg(w, x):
    return x ^ sign_bit(w)


def add(w, x, y):
    dx, dy = decode(w, x), decode(w, y)
    if dx[0] == "nan" or dy[0] == "nan":
        return qnan(w)
    if dx[0] == "inf" and dy[0] == "inf":
        return inf(w, dx[1]) if dx[1] == dy[1] else qnan(w)
    if dx[0] == "inf":
        return inf(w, dx[1])
    if dy[0] == "inf":
        return inf(w, dy[1])
    s = value(w, x) + value(w, y)
    return round_frac(w, s, neg_zero=(dx[1] and dy[1]))


def sub(w, x, y):
    return add(w, x, neg(w, y))


def mul(w, x, y):
    dx, dy = decode(w, x), decode(w, y)
    if dx[0] == "nan" or dy[0] == "nan":
        return qnan(w)
    n = dx[1] != dy[1]
    if dx[0] == "inf" or dy[0] == "inf":
        if is_zero(w, x) or is_zero(w, y):
            return qnan(w)
        return inf(w, n)
    return round_frac(w, value(w, x) * value(w, y), neg_zero=n)


def div(w, x, y):
    dx, dy = decode(w, x), decode(w, y)
    if dx[0] == "nan" or dy[0] == "nan":
        return qnan(w)
    n = dx[1] != dy[1]
    if dx[0] == "inf":
        return qnan(w) if dy[0] == "inf" else inf(w, n)
    if dy[0] == "inf":
        return sign_bit(w) if n else 0
    if dy[2] == 0:
        return qnan(w) if dx[2] == 0 else inf(w, n)
    return round_frac(w, value(w, x) / value(w, y), neg_zero=n)


def sqrt(w, x):
    d = decode(w, x)
    if d[0] == "nan":
        return qnan(w)
    if d[0] == "inf":
        return qnan(w) if d[1] else x
    if d[2] == 0:
        return x
    if d[1]:
        return qnan(w)
    # exact enough: floor(sqrt(v * 4^k)) with a sticky half unit
    v = d[2]
    k = 1200
    n = v * Fraction(4) ** k
    s = math.isqrt(n.numerator // n.denominator)
    exact = Fraction(s * s) == n
    r = Fraction(s) / Fraction(2) ** k
    if not exact:
        r += Fraction(1, 2 ** (k + 1))
    return round_frac(w, r)


def fma(w, x, y, z):
    dx, dy, dz = decode(w, x), decode(w, y), decode(w, z)
    if "nan" in (dx[0], dy[0], dz[0]):
        return qnan(w)
    if (dx[0] == "inf" and is_zero(w, y)) or (dy[0] == "inf" and is_zero(w, x)):
        return qnan(w)
    np_ = dx[1] != dy[1]
    if dx[0] == "inf" or dy[0] == "inf":
        if dz[0] == "inf" and dz[1] != np_:
            return qnan(w)
        return inf(w, np_)
    if dz[0] == "inf":
        return z
    s = value(w, x) * value(w, y) + value(w, z)
    return round_frac(w, s, neg_zero=(np_ and dz[1]))


def cmp(w, op, x, y):
    if decode(w, x)[0] == "nan" or decode(w, y)[0] == "nan":
        return op == "ne"

    def key(v):
        d = decode(w, v)
        if d[0] == "inf":
            return (1 if not d[1] else -1, 0)
        return (0, value(w, v))
    a, b = key(x), key(y)
    return {"eq": a == b, "ne": a != b, "lt": a < b, "le": a <= b, "gt": a > b, "ge": a >= b}[op]


def cvt(src, dst, x):
    d = decode(src, x)
    if d[0] == "nan":
        return qnan(dst)
    if d[0] == "inf":
        return inf(dst, d[1])
    return round_frac(dst, value(src, x), neg_zero=d[1])


def of_int(w, i):
    return round_frac(w, Fraction(i))


def trunc(w, x, signed, bits):
    """The integer `x` truncates to, or None (NaN, ±inf, out of range: the trap)."""
    d = decode(w, x)
    if d[0] != "fin":
        return None
    t = int(d[2])  # toward zero
    if d[1]:
        t = -t
    lo, hi = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
    return t if lo <= t <= hi else None


def bits(w, text):
    """The bits of a float argument or literal: `f32:0x..` or a decimal such as `-1.5e3`."""
    text = text.strip()
    pre = f"f{w}:"
    if text.startswith(pre):
        return int(text[len(pre):], 0)
    t = text.removesuffix(f"f{w}")
    if t in ("nan", "NaN"):
        return qnan(w)
    if t in ("inf", "-inf"):
        return inf(w, t.startswith("-"))
    q = Fraction(t)
    return round_frac(w, q, neg_zero=t.startswith("-"))


def selftest():
    import random
    rnd = random.Random(7)
    for _ in range(20000):
        a, b = rnd.getrandbits(64), rnd.getrandbits(64)
        fa, fb = struct.unpack("<d", struct.pack("<Q", a))[0], struct.unpack("<d", struct.pack("<Q", b))[0]
        for f, g in ((add, lambda: fa + fb), (mul, lambda: fa * fb), (sub, lambda: fa - fb)):
            want = struct.unpack("<Q", struct.pack("<d", g()))[0]
            assert canon(64, f(64, a, b)) == canon(64, want), (f.__name__, hex(a), hex(b))
        if fb != 0 or True:
            try:
                q = fa / fb
            except ZeroDivisionError:
                continue
            assert canon(64, div(64, a, b)) == canon(64, struct.unpack("<Q", struct.pack("<d", q))[0])
    print("floatmodel selftest ok")


if __name__ == "__main__":
    selftest()
