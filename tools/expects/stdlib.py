"""Expected outputs of the standard library cases (SPEC-v3 \u00a717): tests/cases/std_*.
Loaded by tools/gen_case_expects.py, which calls `register`.

Every model is independent of the Clever code: Python integers and Fractions, its UTF-8
codec, and tools/floatmodel.py's exact rounding for floats.
"""
import json
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import floatmodel as fm  # noqa: E402

M64 = (1 << 64) - 1


class StrV:
    """A `String` result: rendered as a JSON string."""

    def __init__(self, s):
        self.s = s if isinstance(s, str) else s.decode("utf-8")

    def __str__(self):
        return json.dumps(self.s, ensure_ascii=False)


def js(text):
    """A `String` argument in `clever run` syntax (spaces escaped)."""
    return json.dumps(text).replace(" ", "\\u0020")


def bs(b):
    """A `Bytes` argument."""
    return "[" + ",".join(str(x) for x in b) + "]"


def f64(x):
    return f"f64:0x{x:016x}"


def f32(x):
    return f"f32:0x{x:08x}"


# ---- integers ---------------------------------------------------------------------------

DIG = "0123456789abcdefghijklmnopqrstuvwxyz"


def radix(x, b):
    if x == 0:
        return "0"
    s = ""
    while x:
        s = DIG[x % b] + s
        x //= b
    return s


def radix_signed(x, b):
    return ("-" if x < 0 else "") + radix(abs(x), b)


def digit_value(c):
    if 48 <= c <= 57:
        return c - 48
    if 97 <= c <= 122:
        return c - 87
    if 65 <= c <= 90:
        return c - 55
    return 99


def parse_mag(b, start, base, mx):
    if base < 2 or base > 36:
        return ("err", "ParseError.BadBase")
    if start >= len(b):
        return ("err", "ParseError.Empty")
    v = 0
    for i in range(start, len(b)):
        d = digit_value(b[i])
        if d >= base:
            return ("err", f"ParseError.InvalidDigit({i})")
        if v > (mx - d) // base:
            return ("err", "ParseError.Overflow")
        v = v * base + d
    return ("ok", v)


def show(r):
    return f"{r[0]} {r[1]}"


def parse_u(s, base):
    b = s.encode()
    start = 1 if b[:1] == b"+" else 0
    return show(parse_mag(b, start, base, M64))


def parse_i(s, base):
    b = s.encode()
    neg = b[:1] == b"-"
    start = 1 if b[:1] in (b"+", b"-") else 0
    r = parse_mag(b, start, base, 1 << 63 if neg else (1 << 63) - 1)
    if r[0] == "ok" and neg:
        r = ("ok", -r[1])
    return show(r)


# ---- floats ------------------------------------------------------------------------------

FMT = {64: (53, -1074), 32: (24, -149)}


def shortest(w, x):
    """(digits, k) with value = 0.digits * 10^k: the fewest digits that round back to `x`,
    the closest such, a tie to the even digit."""
    v = fm.value(w, x)
    assert v > 0
    # 10^(k-1) <= v < 10^k
    k = len(str(v.numerator // v.denominator)) if v >= 1 else 0
    while Fraction(10) ** k <= v:
        k += 1
    while Fraction(10) ** (k - 1) > v:
        k -= 1
    for p in range(1, 20):
        scale = Fraction(10) ** (p - k)
        lo = (v * scale).numerator // (v * scale).denominator
        best = None
        for n in (lo, lo + 1):
            if n == 0:
                continue
            c = Fraction(n) / scale
            if fm.round_frac(w, c) == x:
                d = abs(c - v)
                if best is None or d < best[0] or (d == best[0] and n % 2 == 0):
                    best = (d, n)
        if best is not None:
            n = best[1]
            digits = str(n)
            kk = k
            if len(digits) > p:  # n = 10^p: one more digit
                kk += 1
            return digits.rstrip("0") or "0", kk
    raise AssertionError("no shortest form")


def layout(neg, digits, k):
    nd = len(digits)
    s = "-" if neg else ""
    if nd <= k <= 21:
        return s + digits + "0" * (k - nd)
    if 0 < k <= 21:
        return s + digits[:k] + "." + digits[k:]
    if -6 < k <= 0:
        return s + "0." + "0" * (-k) + digits
    e = k - 1
    m = digits[0] + ("." + digits[1:] if nd > 1 else "")
    return s + m + "e" + ("-" if e < 0 else "+") + str(abs(e))


def fmt(w, x):
    d = fm.decode(w, x)
    if d[0] == "nan":
        return "NaN"
    if d[0] == "inf":
        return ("-" if d[1] else "") + "Infinity"
    if d[2] == 0:
        return "-0" if d[1] else "0"
    mag = x & ~fm.sign_bit(w)
    digits, k = shortest(w, mag)
    return layout(d[1], digits, k)


def fixed(w, x, n):
    d = fm.decode(w, x)
    if d[0] != "fin":
        return fmt(w, x)
    q = d[2] * 10 ** n
    m = q.numerator // q.denominator
    if q - m >= Fraction(1, 2):
        m += 1
    s = str(m)
    if n > 0:
        s = s.rjust(n + 1, "0")
        s = s[:-n] + "." + s[-n:]
    return ("-" if d[1] and m != 0 else "") + s


def parse_float(w, s):
    """`parseF64` / `parseF32`: the bits or the error text."""
    b = s.encode()
    if not b:
        return "err ParseError.Empty"
    i = 0
    neg = b[:1] == b"-"
    if b[:1] in (b"+", b"-"):
        i = 1
    low = b[i:].lower()
    sign = fm.sign_bit(w) if neg else 0
    if low in (b"inf", b"infinity"):
        return f"ok {fm.inf(w, neg)}"
    if low == b"nan":
        return f"ok {fm.qnan(w)}"
    mant, exp, seen, point = 0, 0, False, False
    while i < len(b):
        c = b[i]
        if 48 <= c <= 57:
            seen = True
            mant = mant * 10 + c - 48
            if point:
                exp -= 1
            i += 1
        elif c == 46 and not point:
            point = True
            i += 1
        else:
            break
    if not seen:
        return "err ParseError.Empty" if i >= len(b) else f"err ParseError.InvalidDigit({i})"
    if i < len(b):
        if b[i] not in (101, 69):
            return f"err ParseError.InvalidDigit({i})"
        i += 1
        eneg = False
        if i < len(b) and b[i] in (43, 45):
            eneg = b[i] == 45
            i += 1
        if i >= len(b):
            return "err ParseError.Empty"
        e = 0
        while i < len(b):
            c = b[i]
            if not 48 <= c <= 57:
                return f"err ParseError.InvalidDigit({i})"
            if e < 1000000:
                e = e * 10 + c - 48
            i += 1
        exp += -e if eneg else e
    if mant == 0:
        return f"ok {sign}"
    nd = len(str(mant))
    if exp + nd < -400:
        return f"ok {sign}"
    if exp + nd > 400:
        return f"ok {fm.inf(w, neg)}"
    q = Fraction(mant) * Fraction(10) ** exp
    return f"ok {sign | fm.round_frac(w, q)}"


# ---- text --------------------------------------------------------------------------------

WS = set(range(9, 14)) | {32, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000} | \
    set(range(0x2000, 0x200B))


def trim_start(s):
    i = 0
    while i < len(s) and ord(s[i]) in WS:
        i += 1
    return s[i:]


def trim_end(s):
    i = len(s)
    while i > 0 and ord(s[i - 1]) in WS:
        i -= 1
    return s[:i]


def decode(b):
    out, i = [], 0
    b = bytes(b)
    while i < len(b):
        ok = None
        for n in (1, 2, 3, 4):
            try:
                ch = b[i:i + n].decode("utf-8")
                if len(ch) == 1:
                    ok = (ord(ch), n)
                break
            except UnicodeDecodeError:
                continue
        if ok is None:
            break
        out.append(f"{ok[0]}/{ok[1]} ")
        i += ok[1]
    try:
        b.decode("utf-8")
        tail = "valid"
    except UnicodeDecodeError as e:
        tail = f"error at {e.start}"
    return StrV("".join(out) + tail)


def encode(c):
    if c > 0x10FFFF or 0xD800 <= c <= 0xDFFF:
        return StrV("refused")
    return StrV(chr(c).encode("utf-8").hex())


def opt(x):
    return "-" if x is None or x < 0 else str(x)


def search(s, n):
    h, nb = s.encode(), n.encode()
    f = h.find(nb)
    r = h.rfind(nb)
    g = h.find(nb, 2)
    return StrV(f"{opt(f)} {opt(r)} {opt(g)} {str(nb in h).lower()} {str(h.startswith(nb)).lower()} "
                f"{str(h.endswith(nb)).lower()}")


def slice_(s, a, b):
    h = s.encode()
    if a > b or b > len(h):
        return StrV("null")

    def boundary(i):
        return i == len(h) or (i < len(h) and h[i] & 0xC0 != 0x80)
    if not boundary(a) or not boundary(b):
        return StrV("null")
    return StrV("[" + h[a:b].decode() + "]")


def split(s, sep):
    if sep == "":
        parts = list(s)
    else:
        parts = s.split(sep)
    return StrV(str(len(parts)) + "".join(f"[{p}]" for p in parts) + " " + "+".join(parts))


def lines(s):
    parts = s.split("\n")
    if parts and parts[-1] == "":
        parts.pop()
    parts = [p[:-1] if p.endswith("\r") else p for p in parts]
    return StrV(str(len(parts)) + "".join(f"<{p}>" for p in parts))


def fill_char(c):
    return chr(c) if c <= 0x10FFFF and not 0xD800 <= c <= 0xDFFF else "\ufffd"


def pad(s, w, c):
    k = max(0, w - len(s))
    f = fill_char(c) * k
    return StrV(f"[{f + s}][{s + f}]")


def upper_ascii(s):
    return "".join(ch.upper() if "a" <= ch <= "z" else ch for ch in s)


def lower_ascii(s):
    return "".join(ch.lower() if "A" <= ch <= "Z" else ch for ch in s)


def builder(n, x, fbits, c):
    t = f"n={n} x={x} f={fmt(64, fbits)} c={fill_char(c)} size="
    return StrV(t + str(len(t.encode())))


def register(m):
    m.CASE["std_strings"] = [
        ("radix", lambda x, b: StrV(radix(x, b)),
         [[0, 10], [255, 16], [M64, 36], [M64, 2], [12345, 7], [35, 36]]),
        ("radixSigned", lambda x, b: StrV(radix_signed(x, b)),
         [[0, 10], [-(1 << 63), 2], [(1 << 63) - 1, 36], [-255, 16], [-1, 10]]),
        ("parseU", lambda s, b: StrV(parse_u(json.loads(s), b)),
         [[js("ff"), 16], [js("FF"), 16], [js("+12a"), 10], [js("18446744073709551615"), 10],
          [js("18446744073709551616"), 10], [js(""), 10], [js("+"), 10], [js("z"), 36],
          [js("10"), 1], [js("10"), 37], [js("1 2"), 10], [js("0000000000000000000000001"), 10]]),
        ("parseI", lambda s, b: StrV(parse_i(json.loads(s), b)),
         [[js("-9223372036854775808"), 10], [js("9223372036854775807"), 10],
          [js("9223372036854775808"), 10], [js("-9223372036854775809"), 10], [js("-"), 10],
          [js("-ff"), 16], [js("+7"), 8], [js("8"), 8], [js(""), 10]]),
        ("fmt64", lambda x: StrV(fmt(64, fm.bits(64, x))),
         [[f64(b)] for b in [0, 1 << 63, 0x3FF8000000000000, 0x3FB999999999999A, 0x4415AF1D78B58C40,
                             0x3E7AD7F29ABCAF48, 1, 0x7FEFFFFFFFFFFFFF, 0x3EFA36E2EB1C432D,
                             0x4059000000000000, 0x3FD3333333333333, 0x0010000000000000,
                             0x4340000000000000, 0x3C32C68B76FC5A0D, 0x7FF0000000000000,
                             0xFFF0000000000000, 0x7FF8000000000000, 0x000FFFFFFFFFFFFF,
                             0x4415AF1D78B58C3F, 0x444B1AE4D6E2EF50, 0xC0934A4584F4C6E7,
                             0x3F50624DD2F1A9FC, 0x3EB0C6F7A0B5ED8D, 0x4202A05F20000000,
                             0x3FE0000000000000, 0x3FEFFFFFFFFFFFFF, 0x7E37E43C8800759C,
                             0x0000000000000003, 0x44B52D02C7E14AF6]]),
        ("fmt32", lambda x: StrV(fmt(32, fm.bits(32, x))),
         [[f32(b)] for b in [0, 0x80000000, 0x3DCCCCCD, 0x4B800000, 0x4B800001, 1, 0x7F7FFFFF,
                             0x00800000, 0x3F800000, 0x7F800000, 0x7FC00000, 0x3EAAAAAB,
                             0x501502F9, 0x2F9502F9, 0x007FFFFF, 0x3F7FFFFF]]),
        ("fixed64", lambda x, n: StrV(fixed(64, fm.bits(64, x), n)),
         [[f64(0x3FC0000000000000), 2], [f64(0xBFF0147AE147AE14), 2], [f64(0x44A0F0BDC21ABB48), 0],
          [f64(0x3F1A36E2EB1C432D), 3], [f64(0x4004000000000000), 0], [f64(0x8000000000000000), 1],
          [f64(0xBF1A36E2EB1C432D), 2], [f64(1), 3], [f64(0x7FF8000000000000), 2],
          [f64(0x3FB999999999999A), 20], [f64(0x7FEFFFFFFFFFFFFF), 0], [f64(0x400921FB54442D18), 10]]),
        ("fixed32", lambda x, n: StrV(fixed(32, fm.bits(32, x), n)),
         [[f32(0x3DCCCCCD), 10], [f32(0x3FC00000), 0], [f32(0x7F7FFFFF), 1]]),
        ("parse64", lambda s: StrV(parse_float(64, json.loads(s))),
         [[js(t)] for t in ["0.1", "1e-400", "2.4703282292062328e-324", "2.4703282292062327e-324",
                            "-Infinity", "inf", "NaN", "-nan", "1.5x", "", "-", ".", ".5", "5.", "1e",
                            "1e+", "1e5", "1E-5", "+1.25e2", "0.000000000000000000000000000001",
                            "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
                            "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792",
                            "9007199254740993", "9007199254740993.000000000000000000001",
                            "0.30000000000000004", "123456789012345678901234567890e-30", "1e400",
                            "-0", "-0.0e7", "00012.5000", "1.2.3", "1e1000000000000"]]),
        ("parse32", lambda s: StrV(parse_float(32, json.loads(s))),
         [[js(t)] for t in ["0.1", "3.4028235e38", "3.4028236e38", "3.40282357e38", "1e-45", "7e-46",
                            "7.006492321624085e-46", "16777217", "16777219", "1.00000006", "-inf"]]),
        ("decode", lambda b: decode(json.loads(b)),
         [[bs(b)] for b in [[], [65, 195, 169, 226, 130, 172, 240, 159, 152, 128, 255],
                            [0xC0, 0x80], [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80],
                            [0xE2, 0x82], [0xF0, 0x9F, 0x98], [0xEF, 0xBF, 0xBF], [0x7F, 0x80]]]),
        ("lossy", lambda b: StrV(bytes(json.loads(b)).decode("utf-8", "replace")),
         [[bs(b)] for b in [[65, 255, 66, 224, 128, 226, 130], [], [0xF0, 0x9F, 0x98, 0x41],
                            [0xED, 0xA0, 0x80], [0xC2], [0xF4, 0x90], [0xE0, 0xA0, 0x80]]]),
        ("encode", encode, [[0], [127], [128], [0x7FF], [0x800], [0xD7FF], [0xD800], [0xDFFF],
                            [0xE000], [0xFFFF], [0x10000], [0x10FFFF], [0x110000], [M64 >> 32]]),
        ("search", lambda s, n: search(json.loads(s), json.loads(n)),
         [[js("abcabc"), js("bc")], [js("abcabc"), js("")], [js(""), js("")], [js("héllo"), js("l")],
          [js("abc"), js("abcd")], [js("aaa"), js("aa")], [js("x"), js("y")]]),
        ("slice", lambda s, a, b: slice_(json.loads(s), a, b),
         [[js("héllo"), 1, 3], [js("héllo"), 1, 2], [js("héllo"), 0, 6], [js("héllo"), 3, 7],
          [js("abc"), 2, 1], [js(""), 0, 0]]),
        ("trims", lambda s: StrV(f"[{trim_end(trim_start(json.loads(s)))}][{trim_start(json.loads(s))}]"
                                 f"[{trim_end(json.loads(s))}]"),
         [[js(t)] for t in [" \t\u3000x y\u00a0\n", "", "   ", "x", "\u200bx\u200b", "\u2003é\u3000"]]),
        ("replace", lambda s, a, b: StrV(json.loads(s).replace(json.loads(a), json.loads(b))
                                         if json.loads(a) else json.loads(s)),
         [[js("a-b-c"), js("-"), js("--")], [js("aaaa"), js("aa"), js("b")], [js("abc"), js(""), js("x")],
          [js("héllo"), js("é"), js("e")], [js(""), js("a"), js("b")]]),
        ("split", lambda s, p: split(json.loads(s), json.loads(p)),
         [[js("a,b,,c,"), js(",")], [js("héllo"), js("")], [js(""), js(",")], [js("a--b--"), js("--")],
          [js("abc"), js("abc")], [js(""), js("")]]),
        ("lines", lambda s: lines(json.loads(s)),
         [[js(t)] for t in ["a\r\nb\n\nc\n", "", "\n", "x", "x\r", "\r\n\r\n"]]),
        ("pad", lambda s, w, c: pad(json.loads(s), w, c),
         [[js("é"), 4, 46], [js("abc"), 2, 48], [js(""), 3, 0x1F600], [js("x"), 3, 0xD800]]),
        ("cases", lambda s, n: StrV(f"{upper_ascii(json.loads(s))} {lower_ascii(json.loads(s))} "
                                    f"{json.loads(s) * n} {len(json.loads(s))}"),
         [[js("Héllo"), 2], [js(""), 3], [js("ÀZaz09"), 0]]),
        ("builder", lambda n, x, f, c: builder(n, x, fm.bits(64, f), c),
         [[42, -7, f64(0x3FB999999999999A), 233], [0, -(1 << 63), f64(0x7FF0000000000000), 0x110000],
          [M64, 0, f64(1), 0x1F600]]),
        # every law holds of the model, so every input gives all nine bits
        ("laws", lambda x, b, bits, s, t, c: 511,
         [[12345, 7, 0x3FB999999999999A, js("a b "), js(" "), 128512],
          [M64, 255, 1, js(""), js(""), 0xD800],
          [0, 0, 0x7FEFFFFFFFFFFFFF, js("xx"), js("x"), 0],
          [1 << 63, 34, 0x8000000000000001, js(" é\u3000"), js("é"), 0x10FFFF],
          [7, 1, 0x7FF0000000000000, js("aaa"), js("aa"), 0x110000]]),
    ]
