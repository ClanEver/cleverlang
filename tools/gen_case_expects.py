#!/usr/bin/env python3
"""Expected outputs for tests/cases/*.clvr, from Python models of each test function.

The v0 cases are modelled here; the v1 cases live in `tests/models/expects/{core,vector,safety,metal}.py`
and the v2 ones in `tests/models/expects/{views,signed,checks,loops,generics,sched}.py`, one module per owner (SPEC-v1 §2 F5), and are
registered into `CASE` when this file loads.

Each model mirrors the Clever source operation by operation, in Clever's evaluation order
(left to right; place before value; arguments left to right), raising `Trap(reason)` where
the Clever program traps. Outputs follow `Interp.RunResult.render`: the value, then
`name = value` for every `&mut` parameter, or `trap: <reason>`.

  python3 tools/gen_case_expects.py            # (re)write every tests/cases/NAME.expect
  python3 tools/gen_case_expects.py --check    # exit 1 if any .expect file differs
  python3 tools/gen_case_expects.py NAME...    # print the expectations of some cases
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASES = os.path.join(ROOT, "tests", "cases")

OVF = "overflow"
DIV0 = "division by zero"
OOB = "index out of bounds"
SHIFT = "shift amount out of range"
M8, M16, M32, M64, M128 = (2**w - 1 for w in (8, 16, 32, 64, 128))


class Trap(Exception):
    pass


class Out:
    """A rendered result with `&mut` outputs: Out(ret, ("name", value), ...)."""

    def __init__(self, ret, *muts):
        self.ret = ret
        self.muts = muts


# ---- checked primitives (w = width in bits) ----

def ck(w, v):
    if v < 0 or v >= 1 << w:
        raise Trap(OVF)
    return v


def add(w, a, b): return ck(w, a + b)
def sub(w, a, b): return ck(w, a - b)
def mul(w, a, b): return ck(w, a * b)
def wadd(w, a, b): return (a + b) % (1 << w)
def wsub(w, a, b): return (a - b) % (1 << w)
def wmul(w, a, b): return (a * b) % (1 << w)


def div(a, b):
    if b == 0:
        raise Trap(DIV0)
    return a // b


def rem(a, b):
    if b == 0:
        raise Trap(DIV0)
    return a % b


def shl(w, a, k):
    if k >= w:
        raise Trap(SHIFT)
    return (a << k) % (1 << w)


def shr(w, a, k):
    if k >= w:
        raise Trap(SHIFT)
    return a >> k


def rotl(w, x, k):
    k %= w
    return ((x << k) | (x >> (w - k))) % (1 << w) if k else x


def rotr(w, x, k):
    return rotl(w, x, (w - k % w) % w)


def bnot(w, x): return x ^ ((1 << w) - 1)


def idx(a, i):
    if i >= len(a):
        raise Trap(OOB)
    return a[i]


def chkidx(n, i):
    if i >= n:
        raise Trap(OOB)
    return i


class Tup(tuple):
    """A Clever tuple result (SPEC-v1 §4): Tup((1, True)) renders `(1, true)`."""


def render(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if v is None:
        return "()"
    if isinstance(v, Tup):
        return "(" + ", ".join(render(x) for x in v) + ")"
    if isinstance(v, list):
        return "[" + ", ".join(render(x) for x in v) + "]"
    if isinstance(v, tuple):  # record: (name, fields...)
        return v[0] + "(" + ", ".join(render(x) for x in v[1:]) + ")"
    return str(v)


def run(f, args):
    try:
        r = f(*args)
    except Trap as t:
        return f"trap: {t}"
    if isinstance(r, Out):
        return "\n".join([render(r.ret)] + [f"{n} = {render(v)}" for n, v in r.muts])
    return render(r)


def arg(a):
    if isinstance(a, str):
        return a  # already in `clever run` syntax
    return render(a).replace(" ", "")


# =====================================================================================
# Models, one dict per case: name -> (function, [arg lists])
# =====================================================================================

CASE = {}

# ---- arith_checked ----
CASE["arith_checked"] = [
    ("add8", lambda a, b: add(8, a, b), [[200, 55], [200, 56]]),
    ("sub8", lambda a, b: sub(8, a, b), [[4, 3], [3, 4]]),
    ("mul8", lambda a, b: mul(8, a, b), [[15, 17], [16, 16]]),
    ("add16", lambda a, b: add(16, a, b), [[65535, 0], [65535, 1]]),
    ("sub16", lambda a, b: sub(16, a, b), [[0, 1]]),
    ("mul16", lambda a, b: mul(16, a, b), [[256, 255], [256, 256]]),
    ("add32", lambda a, b: add(32, a, b), [[M32, 1], [2**31, 2**31 - 1]]),
    ("sub32", lambda a, b: sub(32, a, b), [[0, 0], [1, M32]]),
    ("mul32", lambda a, b: mul(32, a, b), [[65536, 65535], [65536, 65536]]),
    ("add64", lambda a, b: add(64, a, b), [[M64 - 1, 1], [M64, 1]]),
    ("sub64", lambda a, b: sub(64, a, b), [[0, 1], [M64, M64]]),
    ("mul64", lambda a, b: mul(64, a, b), [[2**32, 2**32 - 1], [2**32, 2**32], [0, M64]]),
    ("constFold", lambda: 22, [[]]),
    ("chain8", lambda a: sub(8, add(8, mul(8, a, 2), 10), 5), [[100], [122], [123], [128], [0]]),
]

# ---- arith_wrap ----
def fnv32(n):
    h = 0x811C9DC5
    for i in range(n):
        h = wmul(32, h ^ (i & 0xFF), 0x01000193)
    return h


def mix8(n):
    h = 7
    for i in range(n):
        h = wadd(8, wmul(8, h, 31), i % 256)
    return h


CASE["arith_wrap"] = [
    ("add8", lambda a, b: wadd(8, a, b), [[200, 100], [255, 255]]),
    ("sub8", lambda a, b: wsub(8, a, b), [[3, 4], [0, 255]]),
    ("mul8", lambda a, b: wmul(8, a, b), [[16, 16], [255, 255], [15, 17]]),
    ("add16", lambda a, b: wadd(16, a, b), [[65535, 2]]),
    ("sub16", lambda a, b: wsub(16, a, b), [[0, 1]]),
    ("mul16", lambda a, b: wmul(16, a, b), [[65535, 65535], [300, 300]]),
    ("add32", lambda a, b: wadd(32, a, b), [[M32, M32]]),
    ("sub32", lambda a, b: wsub(32, a, b), [[1, 2]]),
    ("mul32", lambda a, b: wmul(32, a, b), [[M32, M32], [123456789, 987654321]]),
    ("add64", lambda a, b: wadd(64, a, b), [[M64, 1]]),
    ("sub64", lambda a, b: wsub(64, a, b), [[0, 1]]),
    ("mul64", lambda a, b: wmul(64, a, b),
     [[2**32, 2**32], [M64, M64], [0x123456789ABCDEF, 0xFEDCBA987654321]]),
    ("fnv32", fnv32, [[0], [1], [10], [1000]]),
    ("mix8", mix8, [[0], [1], [5], [300]]),
]

# ---- divrem ----
def digits(x):
    n, y = 1, x
    for _ in range(20):
        if y >= 10:
            y = div(y, 10)
            n = add(32, n, 1)
    return n


def digit_sum(x):
    s, y = 0, x
    for _ in range(20):
        s = add(64, s, y % 10)
        y //= 10
    return s


CASE["divrem"] = [
    ("div8", div, [[255, 16], [1, 0], [0, 255]]),
    ("rem8", rem, [[255, 16], [0, 0]]),
    ("div16", div, [[65535, 256]]),
    ("rem16", rem, [[65535, 256], [7, 0]]),
    ("div32", div, [[100, 7], [M32, 1]]),
    ("rem32", rem, [[100, 7], [7, 0]]),
    ("div64", div, [[M64, 3], [5, 0], [3, M64]]),
    ("rem64", rem, [[M64, 10], [M64, M64], [1, 0]]),
    ("div10", lambda a: a // 10, [[12345], [9], [M64]]),
    ("mod7", lambda a: a % 7, [[M32], [49]]),
    ("digits", digits, [[0], [9], [10], [12345], [M64]]),
    ("digitSum", digit_sum, [[0], [12345], [M64]]),
]

# ---- bitwise ----
def popcount(x):
    n, y = 0, x
    for _ in range(64):
        if y != 0:
            y = y & sub(64, y, 1)
            n = add(32, n, 1)
    return n


X64 = 0x0123456789ABCDEF
Y64 = 0xFF00FF00F0F0F0F0
CASE["bitwise"] = [
    ("and64", lambda a, b: a & b, [[X64, Y64]]),
    ("or64", lambda a, b: a | b, [[X64, Y64]]),
    ("xor64", lambda a, b: a ^ b, [[X64, Y64], [M64, M64]]),
    ("not8", lambda a: bnot(8, a), [[0], [0x5A]]),
    ("not16", lambda a: bnot(16, a), [[1]]),
    ("not32", lambda a: bnot(32, a), [[0]]),
    ("not64", lambda a: bnot(64, a), [[X64]]),
    ("maskZero", lambda x, m: (x & m) == 0, [[0xF0, 0x0F], [0xF0, 0x10]]),
    ("prec1", lambda a, b, c: a | (b & c), [[1, 6, 3]]),
    ("prec2", lambda a, b, c: (a ^ b) | c, [[5, 3, 8]]),
    ("prec3", lambda a, b: shl(32, add(32, a, b), 1), [[3, 4], [2**31, 0]]),
    ("prec4", lambda a, b, c: (a & b) ^ c, [[12, 10, 1]]),
    ("prec5", lambda a, b, c: add(32, mul(32, a, b), c), [[3, 4, 5]]),
    ("boolOps", lambda a, b: int(a and b) + (int(a or b) << 1) + (int(a != b) << 2),
     [[False, False], [True, False], [False, True], [True, True]]),
    ("popcount", popcount, [[0], [M64], [X64]]),
]

# ---- shifts ----
CASE["shifts"] = [
    ("shl8", lambda a, k: shl(8, a, k), [[1, 7], [255, 1], [1, 8], [1, 255]]),
    ("shr8", lambda a, k: shr(8, a, k), [[128, 7], [1, 8]]),
    ("shl16", lambda a, k: shl(16, a, k), [[3, 15], [1, 16]]),
    ("shl32", lambda a, k: shl(32, a, k), [[1, 31], [1, 32], [M32, 4]]),
    ("shr32", lambda a, k: shr(32, a, k), [[M32, 31], [M32, 32]]),
    ("shl64", lambda a, k: shl(64, a, k), [[1, 63], [1, 64], [X64, 8]]),
    ("shr64", lambda a, k: shr(64, a, k), [[M64, 63], [M64, 64], [M64, M64]]),
    ("shl64by8", lambda a, k: shl(64, a, k), [[1, 63], [1, 64], [1, 255]]),
    ("shr16by8", lambda a, k: shr(16, a, k), [[0x8000, 15], [0x8000, 16]]),
    ("shlConst", lambda a: shl(64, a, 63), [[3]]),
    ("shrConst", lambda a: shr(32, a, 31), [[M32]]),
    ("rotl8", lambda x, k: rotl(8, x, k), [[0x81, 1], [1, 9], [1, 255]]),
    ("rotr8", lambda x, k: rotr(8, x, k), [[1, 1], [1, 9]]),
    ("rotl32", lambda x, k: rotl(32, x, k), [[0x80000001, 1], [1, 33], [0x12345678, 0]]),
    ("rotr32", lambda x, k: rotr(32, x, k), [[1, 1], [0x12345678, 8]]),
    ("rotl64", lambda x, k: rotl(64, x, k), [[2**63, 1], [X64, 64], [X64, 4]]),
    ("rotr64", lambda x, k: rotr(64, x, k), [[1, 1], [X64, M64]]),
]

# ---- compare ----
def max3(a, b, c):
    m = a
    if b > m:
        m = b
    if c > m:
        m = c
    return m


CASE["compare"] = [
    ("lt64", lambda a, b: a < b, [[1, 2], [2, 1], [M64, M64], [0, M64]]),
    ("le64", lambda a, b: a <= b, [[2, 2], [3, 2]]),
    ("gt64", lambda a, b: a > b, [[M64, 2**63], [0, 0]]),
    ("ge64", lambda a, b: a >= b, [[5, 5], [4, 5]]),
    ("eq64", lambda a, b: a == b, [[M64, M64], [0, 1]]),
    ("ne64", lambda a, b: a != b, [[0, 1], [7, 7]]),
    ("lt8", lambda a, b: a < b, [[127, 128], [255, 0]]),
    ("ge16", lambda a, b: a >= b, [[65535, 32768], [1, 2]]),
    ("eq32", lambda a, b: a == b, [[M32, M32]]),
    ("eqBool", lambda a, b: a == b, [[True, True], [True, False], [False, False]]),
    ("neBool", lambda a, b: a != b, [[True, False], [False, False]]),
    ("absDiff", lambda a, b: b - a if a < b else a - b, [[3, 10], [10, 3], [0, M32]]),
    ("max3", max3, [[1, 2, 3], [3, 2, 1], [2, M64, 0]]),
]

# ---- logic ----
def find_first(limit, target):
    table = [3, 1, 4, 1, 5]
    found = 5
    for i in range(8):
        if found == 5 and i < limit and i < 5 and table[i] == target:
            found = i
    return found


CASE["logic"] = [
    ("safeDiv", lambda a, b: b != 0 and div(a, b) > 1, [[10, 0], [10, 3], [10, 6]]),
    ("orGuard", lambda a, b: b == 0 or div(a, b) > 1, [[10, 0], [10, 6]]),
    ("strictAnd", lambda a, b: (b != 0) & (div(a, b) > 1), [[10, 0], [10, 3]]),
    ("strictOr", lambda a, b: (b == 0) | (div(a, b) > 1), [[10, 0], [10, 6]]),
    ("notB", lambda a: not a, [[True], [False]]),
    ("notCmp", lambda a: not (a < 10), [[9], [10]]),
    ("range", lambda a: (a > 1 and a < 10) or a == 100, [[1], [5], [10], [100]]),
    ("xorB", lambda a, b: a != b, [[True, True], [True, False]]),
    ("findFirst", find_first, [[8, 1], [8, 5], [8, 9], [1, 1], [0, 3], [8, 3]]),
]

# ---- casts ----
def byte_sum(x):
    s = 0
    for i in range(8):
        s = add(32, s, (x >> (i * 8)) & 0xFF)
    return s


def bswap32(x):
    b = [(x >> (8 * k)) & 0xFF for k in range(4)]
    return (b[0] << 24) | (b[1] << 16) | (b[2] << 8) | b[3]


CASE["casts"] = [
    ("zext8to64", lambda x: x, [[255]]),
    ("zext16to32", lambda x: x, [[65535]]),
    ("zext32to128", lambda x: x, [[M32]]),
    ("same32", lambda x: x, [[123]]),
    ("trunc64to8", lambda x: x & M8, [[0x1234], [M64]]),
    ("trunc64to16", lambda x: x & M16, [[0x123456]]),
    ("trunc64to32", lambda x: x & M32, [[0x1_0000_0005]]),
    ("trunc32to8", lambda x: x & M8, [[256], [511]]),
    ("trunc128to64", lambda x: x & M64, [[2**64 + 9], [M128]]),
    ("boolToU8", lambda b: int(b), [[True], [False]]),
    ("boolToU64", lambda b: int(b), [[True]]),
    ("combine", lambda h, l: (h << 32) | l, [[1, 2], [M32, M32]]),
    ("byteSum", byte_sum, [[0], [M64], [0x0102030405060708]]),
    ("bswap32", bswap32, [[0x12345678], [0xFF]]),
    ("addWide", lambda a, b: a + b, [[255, 255]]),
]

# ---- intrinsics ----
CASE["intrinsics"] = [
    ("mulhi64", lambda a, b: (a * b) >> 64, [[M64, M64], [2**32, 2**32], [3, 5], [X64, Y64]]),
    ("mulhi32", lambda a, b: (a * b) >> 32, [[M32, M32], [2**16, 2**16]]),
    ("mulhi8", lambda a, b: (a * b) >> 8, [[255, 255], [16, 16], [15, 15]]),
    ("mulwide8", lambda a, b: a * b, [[255, 255]]),
    ("mulwide16", lambda a, b: a * b, [[65535, 65535]]),
    ("mulwide32", lambda a, b: a * b, [[M32, M32]]),
    ("mulwide64", lambda a, b: a * b, [[M64, M64], [X64, Y64]]),
    ("mulhiMax", lambda a: (a * M64) >> 64, [[2], [M64]]),
    ("recombine", lambda a, b: True, [[M64, M64], [X64, Y64], [0, 5]]),
    ("rotl16", lambda x, k: rotl(16, x, k), [[0x8001, 1], [1, 17]]),
    ("rotr16", lambda x, k: rotr(16, x, k), [[1, 1], [0x1234, 4]]),
    ("rotl64", lambda x, k: rotl(64, x, k), [[2**63, 1], [X64, 68]]),
    ("rotr64", lambda x, k: rotr(64, x, k), [[1, 1], [X64, 64]]),
    ("rotl64by8", lambda x, k: rotl(64, x, k), [[1, 255], [X64, 8]]),
]

# ---- literals ----
CASE["literals"] = [
    ("lits", lambda: 1_000_000 + 255 + 0b10101010, [[]]),
    ("forms", lambda: 0x10 + 0x20 + 0b11 + 10 + 0b10, [[]]),
    ("suffixed", lambda: 65535, [[]]),
    ("maxU128", lambda: M128, [[]]),
    ("maxU64", lambda: M64, [[]]),
    ("beef", lambda: 0xBEEF, [[]]),
    ("fromContext", lambda x: add(8, x, 1), [[254], [255]]),
    ("hexMixedCase", lambda: 0xDEADBEEF, [[]]),
    ("zero", lambda: 0, [[]]),
    ("trueLit", lambda: True, [[]]),
    ("falseLit", lambda: False, [[]]),
]

# ---- bindings ----
def compound(x):
    a = x
    a = add(32, a, 10)
    a = mul(32, a, 3)
    a = sub(32, a, 4)
    a = a // 2
    a = a % 1000
    a = shl(32, a, 2)
    a = shr(32, a, 1)
    a &= 0xFFF
    a |= 0x1000
    a ^= 0x3
    a = wadd(32, a, 0xFFFFFFFF)
    a = wsub(32, a, 2)
    a = wmul(32, a, 3)
    return a


def shadow(x):
    y = add(64, x, 1)
    r = y
    if x > 10:
        y2 = mul(64, x, 2)
        r = add(64, r, y2)
    return add(64, r, y)


def collatz(n):
    x, steps = n, 0
    for _ in range(1000):
        if x != 1:
            if x % 2 == 0:
                x //= 2
            else:
                x = add(64, mul(64, 3, x), 1)
            steps = add(32, steps, 1)
    return steps


CASE["bindings"] = [
    ("compound", compound, [[5], [0], [4294967290], [1431655760]]),
    ("shadow", shadow, [[5], [20], [M64]]),
    ("annotated", lambda: 300 + (200 + 100) % 256, [[]]),
    ("swapVars", lambda a, b: add(32, mul(32, b, 1000), a), [[1, 2], [7, 4294968]]),
    ("collatzSteps", collatz, [[1], [6], [27], [0], [M64]]),
]

# ---- control ----
def if_stmt(x):
    r = x
    if x > 100:
        r = 100
    if r % 2 == 0:
        r = r // 2
    else:
        r = add(64, mul(64, r, 3), 1)
    return r


def when_order(x):
    if x < 5:
        return x
    if x < 10:
        return mul(64, x, 2)
    if sub(64, x, 5) > 100:
        return 1
    return 0


CASE["control"] = [
    ("sign", lambda a, b: 0 if a < b else (1 if a == b else 2), [[1, 2], [2, 2], [3, 2]]),
    ("classify", lambda x: 100 if x == 0 else 200 if x < 10 else 300 if x < 100 else 400,
     [[0], [9], [99], [100]]),
    ("ifStmt", if_stmt, [[7], [8], [1000], [M64]]),
    ("whenStmt", lambda x: 1 if x > 5 else (2 if x > 2 else 3), [[6], [3], [0]]),
    ("nestedIf", lambda a, b: 2 * int(a) + int(b),
     [[True, True], [True, False], [False, True], [False, False]]),
    ("lazyBranch", lambda x: 0 if x == 0 else 100 // x, [[0], [7]]),
    ("whenOrder", when_order, [[3], [7], [200], [50]]),
    ("ifValue", lambda c, x: add(32, 10, x if c else mul(32, x, 2)),
     [[True, 5], [False, 5], [False, 2**31]]),
]

# ---- loops ----
def triangle(n):
    c = 0
    for i in range(n):
        for _ in range(i, n):
            c = add(32, c, 1)
    return c


def first_divisor(n):
    for d in range(2, n):
        if n % d == 0:
            return d
    return n


def pow2(n):
    p = 1
    for _ in range(n):
        p = mul(64, p, 2)
    return p


def window(a, w):
    hi = add(32, a, w)
    s = 0
    for i in range(a, hi):
        s ^= i
    return s


CASE["loops"] = [
    ("sumRange", lambda lo, hi: sum(range(lo, hi)), [[0, 10], [10, 5], [0, 100000], [7, 7]]),
    ("sumRange64", lambda lo, hi: sum(range(lo, hi)) % 2**64,
     [[M64 - 5, M64], [0, 0], [3, 4]]),
    ("triangle", triangle, [[0], [1], [10]]),
    ("firstDivisor", first_divisor, [[91], [97], [2], [0], [1]]),
    ("pow2", pow2, [[0], [63], [64]]),
    ("boundsOnce", lambda n: n * 1000 + n, [[5], [0]]),
    ("window", window, [[10, 4], [M32 - 2, 2], [M32, 1]]),
]

# ---- arrays ----
def arr_write(i, v):
    a = [0, 0, 0]
    chkidx(3, i)
    a[i] = v
    return add(64, add(64, a[0], a[1]), a[2])


def matrix_oob(i, j):
    m = [[1] * 3 for _ in range(2)]
    chkidx(2, i)
    chkidx(3, j)
    m[i][j] = 5
    return m[1][2]


def wide_arr(i):
    return idx([0, M128, 1 << 64], i)


def reverse(a):
    r = list(a)
    for i in range(5):
        r[i] = a[4 - i]
    return r


CASE["arrays"] = [
    ("arrLit", lambda i: idx([10, 20, 30, 40], i), [[0], [3], [4], [M32]]),
    ("arrRepeat", lambda i: idx([7, 7, 9, 7, 7], i), [[2], [4], [5]]),
    ("arrWrite", arr_write, [[1, 7], [2, M64], [3, 7]]),
    ("matrix", lambda n: (n % 4) * 4 + (n // 4) % 4, [[0], [1], [6], [15], [M32]]),
    ("matrixOob", matrix_oob, [[1, 2], [0, 0], [2, 0], [0, 3]]),
    ("copySemantics", lambda x: add(64, add(64, add(64, add(64, 99, x), x), 5), x),
     [[1], [0]]),
    ("index64", lambda i: idx([100, 200, 300], i), [[2], [3], [M64]]),
    ("boolArr", lambda i: idx([True, False, False, True], i), [[0], [1], [3], [4]]),
    ("wideArr", wide_arr, [[0], [1], [2], [3]]),
    ("sumArr", lambda a: add(64, add(64, add(64, a[0], a[1]), a[2]), a[3]),
     [[[1, 2, 3, 4]], [[M64, 1, 0, 0]]]),
    ("reverse", reverse, [[[1, 2, 3, 4, 5]]]),
    ("get2", lambda a, i, j: idx(idx(a, i), j), [[[[1, 2], [3, 4]], 1, 0], [[[1, 2], [3, 4]], 0, 2]]),
    ("iota", lambda: [i * i for i in range(6)], [[]]),
    ("iotaAt", lambda i: idx([k * k for k in range(6)], i), [[5], [6]]),
]

# ---- borrows ----
def b_inc(x):
    return Out(None, ("x", add(64, x, 1)))


def b_swap(a, i, j):
    a = list(a)
    t = idx(a, i)
    chkidx(4, i)
    v = idx(a, j)
    a[i] = v
    chkidx(4, j)
    a[j] = t
    return Out(None, ("a", a))


def b_fill(a, v):
    return Out(None, ("a", [add(64, v, i) for i in range(4)]))


def b_inc_all(a):
    return Out(None, ("a", [add(64, x, 1) for x in a]))


def b_twice(a):
    return Out(None, ("a", [add(64, add(64, x, 1), 1) for x in a]))


def b_sum(a):
    return add(64, add(64, add(64, a[0], a[1]), a[2]), a[3])


def b_add_into(dst, src):
    return Out(None, ("dst", [add(64, d, s) for d, s in zip(dst, src)]))


def b_demo(v):
    arr = [add(64, v, i) for i in range(4)]
    arr[0], arr[3] = arr[3], arr[0]
    arr = [add(64, add(64, x, 1), 1) for x in arr]
    n = 11
    return add(64, add(64, mul(64, b_sum(arr), 100), n), arr[0])


def b_accumulate(k):
    acc = [0, 0, 0, 0]
    for _ in range(k):
        acc = [add(64, a, t) for a, t in zip(acc, [1, 2, 3, 4])]
    return b_sum(acc)


def b_move2(a, b):
    return Out(None, ("a", add(64, a, b)), ("b", 0))


CASE["borrows"] = [
    ("inc", b_inc, [[41], [M64]]),
    ("swap", b_swap, [[[1, 2, 3, 4], 0, 2], [[1, 2, 3, 4], 3, 3], [[1, 2, 3, 4], 0, 4],
                      [[1, 2, 3, 4], 4, 0]]),
    ("sum", b_sum, [[[1, 2, 3, 4]]]),
    ("fill", b_fill, [[[0, 0, 0, 0], 7], [[9, 9, 9, 9], M64]]),
    ("incAll", b_inc_all, [[[1, 2, 3, 4]], [[M64, 0, 0, 0]]]),
    ("twice", b_twice, [[[1, 2, 3, 4]]]),
    ("addInto", b_add_into, [[[1, 1, 1, 1], [1, 2, 3, 4]], [[M64, 0, 0, 0], [1, 0, 0, 0]]]),
    ("demo", b_demo, [[1], [0], [M64 - 10]]),
    ("sumTemp", lambda x: add(64, mul(64, x, 3), 1), [[5], [M64]]),
    ("sumConst", lambda: 10, [[]]),
    ("accumulate", b_accumulate, [[0], [3]]),
    ("move2", b_move2, [[3, 4]]),
    ("moveDemo", lambda x, y: mul(64, add(64, x, y), 10), [[3, 4], [M64, 0]]),
]

# ---- records ----
def r_scale(r, k):
    (_, (_, lx, ly), (_, hx, hy)) = r
    return Out(None, ("r", ("Rect", ("Point", mul(32, lx, k), mul(32, ly, k)),
                            ("Point", mul(32, hx, k), mul(32, hy, k)))))


def r_mixed_sum(flag, small, big, wide, arr):
    s = int(flag)
    for v in (small, big, wide, arr[0], arr[1], arr[2]):
        s = add(128, s, v)
    return s


def r_area(x0, y0, x1, y1):
    return mul(32, sub(32, x1, x0), sub(32, y1, y0))


def r_path(n):
    pts = [(mul(32, i, n), i * i) for i in range(4)]
    ln = 0
    for i in range(1, 4):
        ln = add(32, add(32, ln, sub(32, pts[i][0], pts[i - 1][0])),
                 sub(32, pts[i][1], pts[i - 1][1]))
    return ln


CASE["records"] = [
    ("mkPoint", lambda x, y: ("Point", x, y), [[3, 4]]),
    ("swapPoint", lambda p: ("Point", p[2], p[1]), [["Point(1,2)"]]),
    ("scale", r_scale, [[("Rect", ("Point", 1, 2), ("Point", 3, 4)), 10],
                        [("Rect", ("Point", 1, 2), ("Point", 3, 4)), M32]]),
    ("mixedSum", lambda m: r_mixed_sum(*m[1:]), [[("Mixed", False, 1, 2, 3, [4, 5, 6])]]),
    ("area", r_area, [[1, 2, 4, 6], [5, 0, 4, 0]]),
    ("namedOrder", lambda a, b: add(32, mul(32, b, 1000), a), [[1, 2]]),
    ("copyWith", lambda a: add(32, add(32, add(32, 1, 20), 1100), mul(32, a, 1000)),
     [[5], [M32]]),
    ("mixedTest", lambda w: r_mixed_sum(True, 7, 1000, w, [1, 2, 3]), [[5], [M128]]),
    ("scaleArea", lambda k: mul(32, sub(32, mul(32, 4, k), mul(32, 1, k)),
                                sub(32, mul(32, 6, k), mul(32, 2, k))), [[1], [3], [0]]),
    ("pathLen", r_path, [[1], [10]]),
]
# swapPoint's argument is given in `clever run` syntax; the model receives the parsed tuple.
CASE["records"][1] = ("swapPoint", lambda p: ("Point", 2, 1), [["Point(1,2)"]])

# ---- consts ----
TABLE = [1, 10, 100, 1000]


def copy_const(i):
    t = list(TABLE)
    chkidx(4, i)
    t[i] = 7
    return add(64, add(64, add(64, add(64, t[0], t[1]), t[2]), t[3]), idx(TABLE, i))


CASE["consts"] = [
    ("lookup", lambda i: idx(TABLE, i), [[0], [3], [4]]),
    ("scaled", lambda i: mul(64, idx(TABLE, i), 2000), [[2]]),
    ("flag", lambda i: idx([True, False, True], i), [[0], [1], [3]]),
    ("small", lambda i: idx([255, 0, 1, 2, 3], i), [[0], [4], [5]]),
    ("grid", lambda i, j: idx(idx([[1, 2], [3, 4]], i), j), [[1, 0], [0, 2]]),
    ("masked", lambda x: x & ((1 << 40) - 1), [[M64]]),
    ("later", lambda: 2004, [[]]),
    ("tableSum", lambda: 1111, [[]]),
    ("viaBorrow", lambda: 1, [[]]),
    ("copyConst", copy_const, [[0], [3], [4]]),
]

# ---- returns ----
def r_early(x):
    if x == 0:
        return 100
    if x < 10:
        if x == 5:
            return 55
        return mul(32, x, 2)
    return x


def r_loop(n):
    s = 0
    for i in range(100):
        s = add(32, s, i)
        if s >= n:
            return i
    return 999


def r_unit_early(x):
    return Out(None, ("x", x if x > 10 else mul(32, x, 2)))


def r_check_small(x):
    if x > 10:
        sub(32, x, 100)
    return None


CASE["returns"] = [
    ("early", r_early, [[0], [5], [3], [50]]),
    ("allPathsReturn", lambda x: 1 if x > 5 else 0, [[6], [2]]),
    ("returnInLoop", r_loop, [[10], [0], [1000000]]),
    ("unitEarly", r_unit_early, [[20], [3], [2**31]]),
    ("callUnitEarly", lambda v: v if v > 10 else mul(32, v, 2), [[20], [3]]),
    ("divergingBranch", lambda x: 7 if x == 0 else mul(32, add(32, x, 1), 2), [[0], [4], [M32]]),
    ("divergingOperand", lambda c, x: 1 if c else 2, [[True, 4], [False, M32]]),
    ("returnValue", lambda x: mul(64, x, 3), [[5], [M64]]),
    ("checkSmall", r_check_small, [[5], [100], [50]]),
]

# ---- diverging: an all-`return` operand returns the taken branch's value ----
def taken(a, b):
    return lambda c, *_: a if c else b


CASE["diverging"] = [
    ("cmpLeft", taken(True, False), [[True, 4], [False, 4]]),
    ("cmpRight", taken(True, False), [[True, 4], [False, 4]]),
    ("addLeft", taken(1, 2), [[True, 4], [False, M32]]),
    ("whenLeft", taken(True, False), [[True, 4], [False, 0]]),
    ("nested", taken(3, 4), [[True, M32], [False, 0]]),
    ("fieldRight", taken(5, 6), [[True], [False]]),
    ("mulHiLeft", taken(7, 8), [[True, M64], [False, 2]]),
    ("mulWideLeft", taken(9, 10), [[True, M64], [False, 2]]),
    ("shiftAmount", taken(11, 12), [[True, 1], [False, M64]]),
    ("rotAmount", taken(13, 14), [[True, 1], [False, 3]]),
    ("castRecv", taken(15, 16), [[True], [False]]),
    ("truncRecv", taken(17, 18), [[True], [False]]),
    ("indexDiv", taken(19, 20), [[True], [False]]),
    ("forLow", taken(21, 22), [[True], [False]]),
    ("cmpBoth", taken(True, False), [[True], [False]]),
    ("addBoth", taken(23, 24), [[True], [False]]),
    ("shiftValue", taken(27, 28), [[True, M64], [False, 0]]),
    ("negOperand", taken(29, 30), [[True, 0], [False, M32]]),
    ("forBoth", taken(31, 32), [[True], [False]]),
]


# ---- evalorder ----
def e_idx_before_value(i, x):
    chkidx(4, i)
    add(64, x, 1)
    return add(64, x, 1) if i == 0 else 0


def e_outer_first(i, d):
    chkidx(2, i)
    j = div(1, d)
    chkidx(2, j)
    m = [[1, 1], [1, 1]]
    m[i][j] = 7
    return m[0][1]


def e_nested_idx(i, j):
    chkidx(2, i)
    chkidx(2, j)
    return 5 if (i, j) == (1, 1) else 1


CASE["evalorder"] = [
    ("idxBeforeValue", e_idx_before_value, [[4, M64], [1, M64], [0, 5], [4, 0]]),
    ("leftFirst", lambda a, b: add(64, div(a, b), sub(64, a, 1)), [[0, 0], [10, 2], [0, 5]]),
    ("argsOrder", lambda a, b: wadd(64, sub(64, a, 1), div(a, b)), [[0, 0], [5, 0], [6, 2]]),
    ("shiftThenMul", lambda a, k: add(64, shl(64, a, k), mul(64, a, a)),
     [[2**63, 64], [2**63, 1], [3, 2]]),
    ("arrayElemOrder", lambda a, b: [sub(8, a, 1), div(b, a)][1], [[0, 5], [2, 7]]),
    ("nestedIdx", e_nested_idx, [[2, 5], [1, 1], [0, 2], [0, 0]]),
    ("outerFirst", e_outer_first, [[2, 0], [0, 0], [0, 1], [1, 2], [0, 2]]),
    ("argIndex", lambda i, d: wadd(64, idx([5, 6], i), div(10, d)), [[2, 0], [1, 0], [1, 3]]),
]

# ---- unary ----
CASE["unary"] = [
    ("neg8", lambda x: sub(8, 0, x), [[0], [1]]),
    ("neg64", lambda x: sub(64, 0, x), [[0], [M64]]),
    ("negWrap", lambda x: wsub(32, 0, x), [[1], [0]]),
    ("bnot8", lambda x: bnot(8, x), [[0x0F]]),
    ("bnotTwice", lambda x: x, [[X64]]),
    ("lnot", lambda b: not b, [[True]]),
    ("lnotTwice", lambda b: b, [[True], [False]]),
    ("negZeroExpr", lambda x: 0, [[12345]]),
]

# ---- calls ----
def gcd(a, b):
    x, y = a, b
    for _ in range(100):
        if y == 0:
            return x
        r = rem(x, y)
        x, y = y, r
    return x


def fact(n):
    r = 1
    for k in range(1, add(64, n, 1)):
        r = mul(64, r, k)
    return r


def ack(m, n):
    stack = [0] * 256
    stack[chkidx(256, 0)] = m
    sp, v = 1, n
    for _ in range(1000000):
        if sp == 0:
            return v
        sp = sub(32, sp, 1)
        top = idx(stack, sp)
        if top == 0:
            v = add(32, v, 1)
        elif v == 0:
            stack[chkidx(256, sp)] = sub(32, top, 1)
            sp = add(32, sp, 1)
            v = 1
        else:
            stack[chkidx(256, sp)] = sub(32, top, 1)
            stack[chkidx(256, add(32, sp, 1))] = top
            sp = add(32, sp, 2)
            v = sub(32, v, 1)
    return v


def helper(x, twice):
    return mul(16, x, 2) if twice else x


def lcm(a, b):
    if a == 0 or b == 0:
        return 0
    return mul(64, div(a, gcd(a, b)), b)


CASE["calls"] = [
    ("gcd", gcd, [[48, 18], [M64, 3], [0, 7], [7, 0],
                  [12200160415121876738, 7540113804746346429]]),
    ("fact", fact, [[0], [20], [21], [M64]]),
    ("isEven", lambda n: n & 1 != 1, [[10], [1001]]),
    ("isOdd", lambda n: n & 1 == 1, [[7], [0]]),
    ("ackermann", ack, [[0, 0], [2, 3], [3, 3], [0, M32]]),
    ("gcdFact", lambda a, b: gcd(fact(a), fact(b)), [[5, 7], [20, 21], [21, 0]]),
    ("lcm", lcm, [[4, 6], [0, 5], [7, 0], [2**32, 2**31 * 3], [M64, M64 - 1]]),
    ("useLater", lambda x: add(16, helper(x, True), helper(x, False)), [[100], [21845], [32768]]),
    ("select8", lambda c, a, b: a if c else b, [[True, 1, 2], [False, 1, 2]]),
    ("many", lambda a, b, c, d, e, f: add(128, a + b + c + d + int(e), f),
     [[1, 2, 3, 4, True, 5], [255, 65535, M32, M64, True, M128 - 2**64 - 2**32 - 65790]]),
]

# ---- narrow ----
def u8chain(a, b):
    c = wadd(8, a, b)
    d = wmul(8, c, 3)
    e = wsub(8, d, a)
    return (e ^ 0xAA) >> 1


def u8sum(n):
    s = 0
    for i in range(n):
        s = wadd(8, s, i & 0xFF)
    return s


def n_bytes(k):
    b = [0] * 8
    for i in range(8):
        b[i] = add(32, mul(32, i, 37), k) & 0xFF
    b[3] = wadd(8, b[3], 250)
    s = 0
    for i in range(8):
        s = wadd(32, mul(32, s, 3), b[i])
    return s


def bool_array(n):
    f = [False] * 10
    for i in range(n):
        f[i % 10] = not f[i % 10]
    c = 0
    for i in range(10):
        c = add(32, c, mul(32, int(f[i]), i + 1))
    return c


def u16array(x):
    a = [x] * 4
    a[1] = wadd(16, a[0], 1)
    a[2] = wmul(16, a[1], 2)
    a[3] = wsub(16, a[2], 3)
    return a[0] ^ a[1] ^ a[2] ^ a[3]


CASE["narrow"] = [
    ("u8chain", u8chain, [[200, 100], [0, 0], [255, 255]]),
    ("u16carry", lambda a, b: wadd(16, a, b) < a, [[65535, 1], [1, 2]]),
    ("u8widen", lambda a: add(32, mul(16, a, 257), 1), [[255], [0]]),
    ("u16not", lambda a: bnot(16, a), [[0]]),
    ("u8shl", lambda a: shl(8, a, 4), [[0xAB]]),
    ("u8sum", u8sum, [[0], [10], [1000]]),
    ("bytes", n_bytes, [[0], [200], [M32 - 300]]),
    ("boolArray", bool_array, [[0], [3], [25]]),
    ("u16array", u16array, [[0], [65535], [12345]]),
]

# ---- laws ----
CASE["laws"] = [
    ("twice", lambda x: wadd(32, x, x), [[5], [M32]]),
    ("xorSelf", lambda x: 0, [[X64]]),
    ("double", lambda x: wadd(32, x, x), [[2**31]]),
]

# ---- kernel_scripts ----
def ch32(x, y, z): return z ^ (x & (y ^ z))
CASE["kernel_scripts"] = [
    ("chMix", lambda x, y, z: ch32(x, y, z) ^ ch32(y, z, x),
     [[0x12345678, 0x9ABCDEF0, 0x0F0F0F0F], [M32, 0, M32]]),
    ("clamp", lambda a, b: 255 if a > 255 - b else a + b, [[200, 100], [100, 100], [255, 0], [0, 255]]),
    ("quarterOf", lambda x: x >> 2, [[7], [M32]]),
]

# ---- extern ----
CASE["extern"] = [
    ("noHost", lambda x: add(64, x, 1), [[1], [M64]]),
    ("noHostFlag", lambda x: True, [[4]]),
]


# ---- comments ----
CASE["comments"] = [
    ("between", lambda a, b: add(32, a, b), [[3, 4], [M32, 1]]),
    ("tight", lambda a, b: mul(32, a, b), [[6, 7], [2**16, 2**16]]),
    ("divide", lambda a, b: div(a, b), [[100, 7], [1, 0]]),
    ("nested", lambda x: add(32, x, 1), [[41], [M32]]),
    ("slashStar", lambda x: add(32, x, 1), [[9]]),
    ("twoStatements", lambda: 12, [[]]),
    ("counter", lambda x: mul(32, add(32, x, 1), 3), [[4], [M32 // 3]]),
    ("continued", lambda a, b: mul(32, add(32, a, b), 2), [[5, 6], [2**31, 0]]),
    ("sameLine", lambda a, b: mul(32, a, b), [[5, 6]]),
    ("args", lambda a, b: add(32, add(32, mul(32, a, 100), mul(32, b, 10)), 7),
     [[1, 2], [M32, 0]]),
    ("lineHidesBlock", lambda x: mul(32, add(32, x, 2), 2), [[5], [M32 - 1]]),
    ("branch", lambda x: 1 if x > 10 else 2, [[11], [10]]),
    ("arms", lambda x: 100 if x == 0 else (200 if x < 10 else 300), [[0], [9], [10]]),
]

# ---- optimizer (shapes the Flow optimizer rewrites; the models are plain semantics) ----

def opt_early(stop):
    a = [0] * 4
    a[0] = add(64, a[0], 1)
    if stop:
        r = a[0]
    else:
        a[1] = add(64, a[0], 7)
        r = a[1]
    return add(64, add(64, r, a[0]), a[1])


def opt_fixed(x):
    a = [0] * 4
    for i in range(4):
        a[i] = add(64, x, i)
    total = 0
    for i in range(4):
        total = add(64, total, a[i])
    return total


def opt_dynamic(i):
    a = [10, 20, 30, 40]
    a[0] = 99
    return idx(a, i)


def opt_mutable_loop(n):
    x = 0
    for _ in range(n):
        x = add(64, x, 1)
    return 7 if x == 0 else 11


def opt_branch(x):
    if x < 16:
        y = add(64, x, 1)
        return mul(64, y, y)
    return 0


def opt_nested():
    a = [0] * 4
    for i in range(4):
        for j in range(4):
            a[i] = add(64, a[i], j)
    return add(64, add(64, add(64, a[0], a[1]), a[2]), a[3])


def opt_empty_bounds():
    n = 2
    n = add(32, n, 1)  # bump(n) for the lower bound, evaluated once
    lo = n
    n = add(32, n, 1)  # bump(n) for the upper bound, evaluated once
    hi = n
    for _ in range(lo, hi):
        n = add(32, n, 10)
    return n


def opt_early_in_loop(x):
    a = [0] * 4
    for i in range(4):
        a[i] = add(64, x, i)
        if i == 2 and x == 5:
            return add(64, a[0], a[3])
    return a[3]


def opt_escapes(x):
    a = [0, x, 0, 0]
    t = 0
    for v in a:
        t = add(64, t, v)
    return add(64, t, a[1])


def opt_deep(x):
    a = x
    for _ in range(4):
        a = add(64, a, 1)
    return a


def opt_guarded(i, le):
    a = [1, 2, 3, 4]
    return idx(a, i) if (i <= 4 if le else i < 4) else 0


CASE["optimizer"] = [
    ("early", opt_early, [[True], [False]]),
    ("fixed", opt_fixed, [[0], [100], [M64]]),
    ("dynamic", opt_dynamic, [[0], [2], [4]]),
    ("mutableLoop", opt_mutable_loop, [[0], [1], [20]]),
    ("branch", opt_branch, [[0], [15], [16], [M64]]),
    ("nested", opt_nested, [[]]),
    ("emptyBounds", opt_empty_bounds, [[]]),
    ("wrapAndTrap", lambda x: add(64, wadd(64, x, 1), 1), [[M64], [M64 - 1]]),
    ("earlyInLoop", opt_early_in_loop, [[5], [6], [M64 - 2], [M64 - 3]]),
    ("escapes", opt_escapes, [[7], [M64 // 2], [M64 // 2 + 1]]),
    ("deep", opt_deep, [[0], [M64 - 4], [M64 - 3]]),
    ("guarded", lambda i: opt_guarded(i, False), [[0], [3], [4], [M32]]),
    ("guardedOffByOne", lambda i: opt_guarded(i, True), [[0], [3], [4], [5]]),
    ("wideShift", lambda x: wadd(64, x, x >> 36), [[0], [1 << 40], [M64]]),
    ("narrowFold", lambda x: (x + 300) % 256, [[0], [255], [100]]),
]


# ---- wasm_speculation (wasm-only inlining, selects and if-conversion) ----

def ws_h3(x, y): return wmul(64, add(64, x, 1), 3) ^ add(64, y, 1)


def ws_carry(a, b):
    s = wadd(64, a, b)
    t = wadd(64, s, wmul(64, int(s < a), M32))
    return wadd(64, t, wmul(64, M32, int(t < s)))


def ws_arm_trap(a, b):
    s = wadd(64, a, b)
    return add(64, s, M32) if s < a else s


def ws_nested(x, y):
    t = x
    if x < y:
        t = add(64, t, 1)
        t = wmul(64, t, 5)
    elif y == 0:
        t = sub(64, t, 1)
    else:
        t = add(64, t, y)
    return t


def ws_cond_slot(x):
    r = add(64, x, 10) if x < 5 else x
    return r


CASE["wasm_speculation"] = [
    ("chain", lambda x, y: wadd(64, ws_h3(x, y), ws_h3(y, x)),
     [[1, 2], [M64 - 1, 0], [M64, 0], [0, M64]]),
    ("picks", lambda x: wadd(64, x if x < 10 else 99, 1 if x > 5 else 2), [[0], [6], [10]]),
    ("carry", ws_carry, [[0, 0], [M64, 1], [M64, M64], [1 << 63, 1 << 63], [5, M64 - 4]]),
    ("boolMulChecked", lambda a, b: mul(64, int(a < b), b), [[1, M64], [M64, 1], [3, 3]]),
    ("armTrap", ws_arm_trap, [[1, 2], [M64, 1], [M64, M64], [M64 - M32, M64]]),
    ("nestedArms", ws_nested, [[1, 2], [M64 - 1, M64], [0, 0], [5, 0], [M64, 1], [M64, 0]]),
    ("condSlot", ws_cond_slot, [[0], [4], [5], [M64]]),
    ("divArm", lambda x, y: div(x, y) if y != 0 else 7, [[10, 0], [10, 3], [M64, 1]]),
    ("shiftArm", lambda x, k: shl(64, x, k) if k < 64 else 0, [[1, 63], [1, 64], [3, M64]]),
    ("indexArm", lambda i: [5, 6, 7][i] if i < 3 else 9, [[0], [2], [3], [M32]]),
]


# ---- v1 cases: one module per owner under tests/models/expects/ (SPEC-v1 §2 F5) ----
# Each module defines `register(m)`, which adds its cases to `m.CASE` using the helpers of
# this module (`m.add`, `m.Trap`, `m.Out`, `m.Tup`, ...).

def load_owner_cases():
    import importlib.util
    for owner in ("core", "vector", "safety", "views", "signed", "checks", "loops", "generics", "sched", "metal", "poly", "data",
                  "bytes", "effects", "gpu", "floats", "script", "concurrency", "stdlib", "containers", "hashing", "sysio",
                  "utf8", "heapdeque", "layout"):
        path = os.path.join(ROOT, "tests", "models", "expects", owner + ".py")
        if not os.path.exists(path):
            continue
        spec = importlib.util.spec_from_file_location("expects_" + owner, path)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        mod.register(sys.modules[__name__])


# Tolerances (SPEC-v3 §5.7, FastF32): (case, fn) -> N writes `~ulp N` under each call of
# `fn`, so the runners compare its floats within N ulps (tools/difftest.py, `Ulp`).
ULP = {}


load_owner_cases()


def expect_text(name):
    out = []
    for fn, f, arglists in CASE[name]:
        for args in arglists:
            out.append(">>> " + " ".join([fn] + [arg(a) for a in args]))
            if (name, fn) in ULP:
                out.append(f"~ulp {ULP[(name, fn)]}")
            out.append(run(f, args))
    return "\n".join(out) + "\n"


def main(argv):
    if argv and argv[0] != "--check":
        for name in argv:
            sys.stdout.write(expect_text(name))
        return 0
    bad = 0
    for name in sorted(CASE):
        path = os.path.join(CASES, name + ".expect")
        if not os.path.exists(os.path.join(CASES, name + ".clvr")):
            print(f"missing {name}.clvr")
            bad += 1
            continue
        text = expect_text(name)
        if argv == ["--check"]:
            cur = open(path).read() if os.path.exists(path) else None
            if cur != text:
                print(f"{name}.expect is out of date")
                bad += 1
        else:
            open(path, "w").write(text)
    if argv != ["--check"]:
        print(f"wrote {len(CASE)} .expect files")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
