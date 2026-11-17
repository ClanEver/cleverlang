#!/usr/bin/env python3
"""The power-of-ten tables of lib/std/floattext.clv (SPEC-v3 §17.2), from exact integers.

  python3 tests/models/floattext_tables.py table   print the tables as Clever constants
  python3 tests/models/floattext_tables.py check   exit 1 unless floattext.clv holds them

FT_G (Schubfach, Giulietti, "The Schubfach way to render doubles", 2021, §9.8.3, as in the
JDK's DoubleToDecimal): for k = -324 .. 292, g = floor(10^-k * 2^(125 - floor(-k log2 10))) + 1,
in [2^125, 2^126), stored as two words g1 = g >> 63 and g0 = g mod 2^63 at FT_G[2 (k + 324)]
and FT_G[2 (k + 324) + 1].

FT_P5 (Eisel-Lemire, Lemire 2021, and fast_float's table): for q = -342 .. 308, 5^q as 128
bits with the top bit set, truncated for q >= 0 and rounded up from 2^b / 5^-q for q < 0, the
high word at FT_P5[2 (q + 342)], the low one after it (the table of bench/json/pow5.py).

FT_EXACT10 (Clinger's fast path): 10^k for k = 0 .. 22 as IEEE binary64 bit patterns, each
exact (10^k < 2^53 * 2^k and 5^k < 2^53), built here from the integer, not from a float.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.join(ROOT, "lib", "std", "floattext.clv")

K_MIN, K_MAX = -324, 292


def flog2pow10(e):
    """floor(e log2 10), exactly."""
    if e >= 0:
        return (10 ** e).bit_length() - 1
    # the largest f with 2^f <= 10^e, i.e. 2^-f >= 10^-e
    d = 10 ** -e
    f = -(d.bit_length() - 1)
    while (1 << -f) < d:
        f -= 1
    return f


def g_table():
    words = []
    for k in range(K_MIN, K_MAX + 1):
        e = -k
        f = flog2pow10(e)
        # the formula the code uses must agree
        assert (e * 913124641741) >> 38 == f, e
        s = 125 - f
        num, den = (10 ** e, 1) if e >= 0 else (1, 10 ** -e)
        if s >= 0:
            num <<= s
        else:
            den <<= -s
        g = num // den + 1
        assert (1 << 125) <= g < (1 << 126), k
        words += [g >> 63, g & ((1 << 63) - 1)]
    return words


def p5_table():
    vals = []
    for q in range(-342, 0):
        p5 = 5 ** -q
        z = 0
        while (1 << z) < p5:
            z += 1
        if q >= -27:
            c = 2 ** (z + 127) // p5 + 1
        else:
            c = 2 ** (2 * z + 128) // p5 + 1
            while c >= (1 << 128):
                c //= 2
        vals.append(c)
    for q in range(0, 309):
        p5 = 5 ** q
        while p5 < (1 << 127):
            p5 *= 2
        while p5 >= (1 << 128):
            p5 //= 2
        vals.append(p5)
    assert all((1 << 127) <= v < (1 << 128) for v in vals)
    words = []
    for v in vals:
        words += [v >> 64, v & ((1 << 64) - 1)]
    return words


def exact10_table():
    words = []
    for k in range(23):
        v = 10 ** k
        e = v.bit_length() - 1                 # 2^e <= v < 2^(e+1)
        assert v % (1 << max(0, e - 52)) == 0  # exact in 53 bits
        frac = (v << (52 - e)) if e <= 52 else (v >> (e - 52))
        words.append(((e + 1023) << 52) | (frac & ((1 << 52) - 1)))
    return words


def render(name, words):
    lines = []
    for i in range(0, len(words), 4):
        lines.append("  " + ", ".join("0x%016xu64" % w for w in words[i:i + 4]))
    return "internal const %s: Array<U64, %d> = [\n%s\n]" % (name, len(words), ",\n".join(lines))


def main(argv):
    tables = [("FT_G", g_table()), ("FT_P5", p5_table()), ("FT_EXACT10", exact10_table())]
    if argv[:1] == ["table"]:
        for n, w in tables:
            print(render(n, w))
        return 0
    if argv[:1] == ["check"]:
        src = open(SRC).read()
        ok = True
        for n, w in tables:
            m = re.search(r"const %s: Array<U64, (\d+)> = \[(.*?)\]" % n, src, re.S)
            got = [int(x.replace("u64", ""), 16) for x in re.findall(r"0x[0-9a-f]+u64", m.group(2))] if m else []
            if got != w:
                print("floattext_tables: %s differs from the exact table" % n)
                ok = False
        if ok:
            print("floattext_tables: FT_G, FT_P5 and FT_EXACT10 match")
        return 0 if ok else 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
