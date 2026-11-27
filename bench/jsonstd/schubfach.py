#!/usr/bin/env python3
"""Schubfach (Giulietti, "The Schubfach way to render doubles", 2020), shortest variant: the
model of lib/std/json.clvr's float printer (`jsonToDecimal`, `jsonPutF64`), its table, and a
check against Python's `repr` (shortest round-trip digits, the closest of them).

  schubfach.py SEED N     check 3 N doubles (random bits, random short decimals, decimals with
                          a fraction) and the special sets (every power of two and its two
                          neighbours, 1, 2, 5, 9, 12345 times every power of ten, the
                          subnormals 3 .. 4999 ulps) against repr
  schubfach.py --table    print json.clvr's JSON_G table

Checked 2026-11-17: seeds 1..4, 9.3 million doubles plus the special sets, no difference.
"""
import struct
M64 = (1 << 64) - 1
MASK63 = (1 << 63) - 1
K_MIN, K_MAX = -324, 292

def flog10pow2(q): return (q * 661971961083) >> 41
def flog10three4(q): return (q * 661971961083 - 274743187321) >> 41
def flog2pow10(k): return (k * 1741647) >> 19

def g_of(k):
    r = flog2pow10(k) - 125
    # floor(10^k * 2^-r) + 1
    if k >= 0:
        num, den = 10 ** k, 1
    else:
        num, den = 1, 10 ** (-k)
    if r >= 0: den <<= r
    else: num <<= -r
    g = num // den + 1
    assert (1 << 125) <= g < (1 << 126), k
    return g

G = {k: g_of(k) for k in range(-K_MAX, -K_MIN + 1)}

def mulhi(a, b): return (a * b) >> 64

def rop(g1, g0, cp):
    x1 = mulhi(g0, cp)
    y0 = (g1 * cp) & M64
    y1 = mulhi(g1, cp)
    z = ((y0 >> 1) + x1) & M64
    vbp = (y1 + (z >> 63)) & M64
    return vbp | ((((z & MASK63) + MASK63) & M64) >> 63)

def to_decimal(q, c):
    out = c & 1
    cb = c << 2
    cbr = cb + 2
    if c != (1 << 52) or q == -1074:
        cbl = cb - 2
        k = flog10pow2(q)
    else:
        cbl = cb - 1
        k = flog10three4(q)
    h = q + flog2pow10(-k) + 2
    g = G[-k]
    g1, g0 = g >> 63, g & MASK63
    vb = rop(g1, g0, cb << h)
    vbl = rop(g1, g0, cbl << h)
    vbr = rop(g1, g0, cbr << h)
    s = vb >> 2
    if s >= 10:
        sp10 = 10 * (s // 10)
        tp10 = sp10 + 10
        upin = vbl + out <= sp10 << 2
        wpin = (tp10 << 2) + out <= vbr
        if upin != wpin:
            return (sp10 if upin else tp10), k
    t = s + 1
    uin = vbl + out <= s << 2
    win = (t << 2) + out <= vbr
    if uin != win:
        return (s if uin else t), k
    cmp = vb - ((s + t) << 1)
    return (s if cmp < 0 or (cmp == 0 and (s & 1) == 0) else t), k

def shortest(x):
    """(digits, k) with |x| = 0.digits * 10^k, or None for 0/inf/nan/tiny subnormals"""
    bits = struct.unpack("<Q", struct.pack("<d", x))[0]
    t = bits & ((1 << 52) - 1)
    bq = (bits >> 52) & 0x7FF
    if bq == 0x7FF: return None
    if bq != 0:
        mq = 1075 - bq
        c = (1 << 52) | t
        if 0 < mq < 53 and (c >> mq) << mq == c:
            f, e = c >> mq, 0
        else:
            f, e = to_decimal(-mq, c)
    else:
        if t < 3: return None
        f, e = to_decimal(-1074, t)
    while f % 10 == 0:
        f //= 10; e += 1
    d = str(f)
    return d, e + len(d)

def ref(x):
    """shortest digits by Python's repr"""
    r = repr(abs(x))
    if 'e' in r: m, ex = r.split('e'); ex = int(ex)
    else: m, ex = r, 0
    if '.' in m: a, b = m.split('.')
    else: a, b = m, ''
    if b == '0': b = ''
    digits = (a + b).lstrip('0')
    k = ex + len(a) if a != '0' else ex - (len(b) - len(b.lstrip('0')))
    digits = digits.rstrip('0') if digits else digits
    return digits, k

if __name__ == "__main__":
    import random, sys
    if sys.argv[1:] == ["--table"]:
        words = []
        for e in range(-K_MAX, -K_MIN + 1):
            words += [G[e] >> 63, G[e] & MASK63]
        rows = ["  " + ", ".join("0x%016xu64" % w for w in words[i:i + 4]) for i in range(0, len(words), 4)]
        print("private const JSON_G: Array<U64, %d> = [\n%s\n]" % (len(words), ",\n".join(rows)))
        sys.exit(0)
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    bad = 0
    def chk(x):
        global bad
        if x == 0 or x != x or x in (float('inf'), float('-inf')): return
        s = shortest(x)
        if s is None: return
        r = ref(x)
        if s != r:
            bad += 1
            if bad < 10: print("diff", repr(x), s, r)
    for i in range(n):
        chk(struct.unpack("<d", struct.pack("<Q", rnd.getrandbits(64)))[0])
        chk(float(f"{rnd.randint(1, 10**rnd.randint(1,17))}e{rnd.randint(-330, 310)}"))
        chk(float(f"{rnd.randint(1, 999)}.{rnd.randint(0, 999)}e{rnd.randint(-30, 30)}"))
    for e in range(-1074, 1024):
        chk(2.0 ** e)
        x = 2.0 ** e
        import math
        chk(math.nextafter(x, 0)); chk(math.nextafter(x, math.inf))
    for e in range(-325, 309):
        for m in (1, 2, 5, 9, 12345):
            try: chk(float(f"{m}e{e}"))
            except OverflowError: pass
    for t in range(3, 5000): chk(struct.unpack("<d", struct.pack("<Q", t))[0])
    print("bad", bad, "of", 3 * n, "+ specials")
