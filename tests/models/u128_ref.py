#!/usr/bin/env python3
"""Reference model of examples/u128.clvr; prints examples/u128.expect.

  python3 tests/models/u128_ref.py > examples/u128.expect
"""
M = 2**128 - 1
M64 = 2**64 - 1
P = 2**64 - 2**32 + 1


class Trap(Exception):
    pass


def ovf(r, mask=M):
    if r < 0 or r > mask:
        raise Trap("overflow")
    return r


def div(a, b):
    if b == 0:
        raise Trap("division by zero")
    return a // b


def rem(a, b):
    if b == 0:
        raise Trap("division by zero")
    return a % b


def shamt(k, w=128):
    if k >= w:
        raise Trap("shift amount out of range")
    return k


def b(x):
    return "true" if x else "false"


def fib(n):
    a, c = 0, 1
    for _ in range(n):
        d = ovf(a + c)
        a, c = c, d
    return a


def fact(n):
    ovf(n + 1, 2**32 - 1)
    acc = 1
    for i in range(1, n + 1):
        acc = ovf(acc * i)
    return acc


def isqrt(x):
    r = 0
    for i in range(64):
        c = r | (1 << (63 - i))
        if c * c <= x:
            r = c
    return r


def clz(x):
    n = 0
    seen = False
    for i in range(128):
        bit = (x >> (127 - i)) & 1
        if not seen and bit == 0:
            n += 1
        else:
            seen = True
    return n


def sum_squares(n):
    acc = 0
    for i in range(n):
        acc = ovf(acc + i * i)
    return acc


def mulmod(a, bb, m):
    acc = 0
    x = rem(a, m)
    for i in range(128):
        if (bb >> i) & 1:
            acc = ovf(acc + x) % m
        x = ovf(x + x) % m
    return acc


def rotl(a, k):
    k %= 128
    return ((a << k) | (a >> (128 - k))) & M if k else a


def rotr(a, k):
    return rotl(a, (128 - k % 128) % 128)


F = {
    "add128": lambda a, c: ovf(a + c),
    "sub128": lambda a, c: ovf(a - c),
    "mul128": lambda a, c: ovf(a * c),
    "div128": div,
    "rem128": rem,
    "addw128": lambda a, c: (a + c) & M,
    "subw128": lambda a, c: (a - c) & M,
    "mulw128": lambda a, c: (a * c) & M,
    "neg128": lambda a: ovf(0 - a),
    "and128": lambda a, c: a & c,
    "or128": lambda a, c: a | c,
    "xor128": lambda a, c: a ^ c,
    "not128": lambda a: a ^ M,
    "shl128": lambda a, k: (a << shamt(k)) & M,
    "shr128": lambda a, k: a >> shamt(k),
    "rotl128": rotl,
    "rotr128": rotr,
    "lt128": lambda a, c: b(a < c),
    "le128": lambda a, c: b(a <= c),
    "gt128": lambda a, c: b(a > c),
    "ge128": lambda a, c: b(a >= c),
    "eq128": lambda a, c: b(a == c),
    "ne128": lambda a, c: b(a != c),
    "cmp128": lambda a, c: 0 if a < c else (1 if a == c else 2),
    "mulwide64": lambda a, c: a * c,
    "lo64": lambda a: a & M64,
    "hi64": lambda a: a >> 64,
    "make128": lambda h, l: (h << 64) | l,
    "widen8": lambda x: x,
    "narrow8": lambda x: x & 0xFF,
    "glmul128": lambda a, c: (a * c) % P,
    "fib128": fib,
    "fact128": fact,
    "isqrt128": isqrt,
    "popcount128": lambda x: bin(x).count("1"),
    "clz128": clz,
    "sum_squares": sum_squares,
    "divmod_ok": lambda a, c: b(ovf(ovf(div(a, c) * c) + rem(a, c)) == a),
    "mulmod128": mulmod,
    "max128": lambda: M,
}

X = 0x0123456789ABCDEF_FEDCBA9876543210
Y = 0xFFFFFFFFFFFFFFFF_0000000000000001
H = 2**127

CALLS = [
    ("add128", [1, 2]), ("add128", [M64, 1]), ("add128", [M, 0]), ("add128", [M, 1]),
    ("add128", [X, Y]), ("add128", [H, H - 1]), ("add128", [H, H]),
    ("sub128", [10, 3]), ("sub128", [2**64, 1]), ("sub128", [0, 1]), ("sub128", [Y, X]),
    ("mul128", [M64, M64]), ("mul128", [2**64, 2**63]), ("mul128", [2**64, 2**64]),
    ("mul128", [X, 3]), ("mul128", [M, 1]), ("mul128", [M, 2]), ("mul128", [0, M]),
    ("mul128", [3, 0x5555_5555_5555_5555_5555_5555_5555_5556]),
    ("div128", [M, 3]), ("div128", [X, 0x1_0000_0001]), ("div128", [7, 0]),
    ("div128", [Y, M64]), ("div128", [5, M]),
    ("rem128", [M, 1000000007]), ("rem128", [X, Y]), ("rem128", [Y, X]), ("rem128", [1, 0]),
    ("addw128", [M, 2]), ("subw128", [0, 1]), ("subw128", [X, Y]), ("mulw128", [M, M]),
    ("mulw128", [X, Y]),
    ("neg128", [0]), ("neg128", [1]),
    ("and128", [X, Y]), ("or128", [X, Y]), ("xor128", [X, Y]), ("not128", [X]), ("not128", [0]),
    ("shl128", [1, 0]), ("shl128", [1, 64]), ("shl128", [1, 127]), ("shl128", [X, 4]),
    ("shl128", [1, 128]), ("shl128", [1, 4294967295]),
    ("shr128", [M, 1]), ("shr128", [M, 64]), ("shr128", [M, 127]), ("shr128", [X, 68]),
    ("shr128", [M, 128]),
    ("rotl128", [X, 0]), ("rotl128", [X, 4]), ("rotl128", [X, 64]), ("rotl128", [X, 131]),
    ("rotr128", [X, 4]), ("rotr128", [1, 1]), ("rotr128", [X, 300]),
    ("lt128", [M64, 2**64]), ("lt128", [2**64, M64]), ("lt128", [5, 5]),
    ("le128", [5, 5]), ("le128", [Y, X]), ("gt128", [Y, X]), ("gt128", [2**64, 2**64 + 1]),
    ("ge128", [M, M]), ("ge128", [0, 1]), ("eq128", [X, X]), ("eq128", [2**64, 1]),
    ("ne128", [2**64, 1]), ("ne128", [M, M]),
    ("cmp128", [1, 2**64]), ("cmp128", [X, X]), ("cmp128", [2**64 + 1, 2**64]),
    ("mulwide64", [M64, M64]), ("mulwide64", [2**32, 2**32]), ("mulwide64", [0x123456789, 0xABCDEF]),
    ("lo64", [X]), ("hi64", [X]), ("lo64", [M]), ("hi64", [1]),
    ("make128", [0x0123456789ABCDEF, 0xFEDCBA9876543210]), ("make128", [0, 0]),
    ("make128", [M64, M64]),
    ("widen8", [255]), ("narrow8", [X]), ("narrow8", [2**100 + 300]),
    ("glmul128", [M64, M64]), ("glmul128", [P - 1, P - 1]), ("glmul128", [0x123456789ABCDEF0, 0x0FEDCBA987654321]),
    ("fib128", [0]), ("fib128", [1]), ("fib128", [10]), ("fib128", [93]), ("fib128", [94]),
    ("fib128", [185]), ("fib128", [186]), ("fib128", [187]),
    ("fact128", [0]), ("fact128", [1]), ("fact128", [20]), ("fact128", [21]), ("fact128", [34]),
    ("fact128", [35]),
    ("isqrt128", [0]), ("isqrt128", [1]), ("isqrt128", [15]), ("isqrt128", [16]),
    ("isqrt128", [M]), ("isqrt128", [2**64]), ("isqrt128", [X]),
    ("popcount128", [0]), ("popcount128", [M]), ("popcount128", [X]), ("popcount128", [Y]),
    ("clz128", [0]), ("clz128", [1]), ("clz128", [M]), ("clz128", [2**64]), ("clz128", [X]),
    ("sum_squares", [0]), ("sum_squares", [10]), ("sum_squares", [100000]),
    ("divmod_ok", [X, Y]), ("divmod_ok", [M, 7]), ("divmod_ok", [5, 0]),
    ("mulmod128", [X, Y, 1000000007]), ("mulmod128", [M, M, P]),
    ("mulmod128", [3, 5, 0]), ("mulmod128", [M, M, 2**127 + 1]),
    ("max128", []),
]


def main():
    out = []
    for name, args in CALLS:
        out.append(">>> " + " ".join([name] + [str(a) for a in args]))
        try:
            out.append(str(F[name](*args)))
        except Trap as t:
            out.append(f"trap: {t}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
