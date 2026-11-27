#!/usr/bin/env python3
"""Reference model of examples/goldilocks.clvr.

Two layers:
* `model_*`: a line-by-line transliteration of the Clever code using explicit u64
  operations (checked ops raise `Trap`), so the reduction algorithm itself is checked;
* `spec_*`: plain modular arithmetic.

  python3 tests/models/goldilocks_ref.py selftest     # model == spec on edge cases + random inputs
  python3 tests/models/goldilocks_ref.py expect       # print examples/goldilocks.expect
"""
import random
import sys

P = 2**64 - 2**32 + 1
EPS = 2**32 - 1
M64 = 2**64 - 1


class Trap(Exception):
    pass


def chk_add(a, b):
    r = a + b
    if r > M64:
        raise Trap("overflow")
    return r


def chk_sub(a, b):
    if b > a:
        raise Trap("overflow")
    return a - b


def chk_mul(a, b):
    r = a * b
    if r > M64:
        raise Trap("overflow")
    return r


def wadd(a, b):
    return (a + b) & M64


def wsub(a, b):
    return (a - b) & M64


def wmul(a, b):
    return (a * b) & M64


def mulhi(a, b):
    return (a * b) >> 64


# ---- transliteration of examples/goldilocks.clvr ----

def model_canon(x):
    return chk_sub(x, P) if x >= P else x


def model_add(a, b):
    s = wadd(a, b)
    if s < a:
        return chk_add(s, EPS)
    return model_canon(s)


def model_sub(a, b):
    d = wsub(a, b)
    if a < b:
        return chk_sub(d, EPS)
    return d


def model_reduce128(lo, hi):
    hi_hi = hi >> 32
    hi_lo = hi & EPS
    t0 = wsub(lo, hi_hi)
    if lo < hi_hi:
        t0 = chk_sub(t0, EPS)
    t1 = chk_mul(hi_lo, EPS)
    t2 = wadd(t0, t1)
    r = chk_add(t2, EPS) if t2 < t1 else t2
    return model_canon(r)


def model_mul(a, b):
    return model_reduce128(wmul(a, b), mulhi(a, b))


def model_pow(x, e):
    acc = 1
    base = model_canon(x)
    for i in range(64):
        if (e >> i) & 1 == 1:
            acc = model_mul(acc, base)
        base = model_mul(base, base)
    return acc


# exported entry points
def gl_canon(x): return model_canon(x)
def gl_add(a, b): return model_add(model_canon(a), model_canon(b))
def gl_sub(a, b): return model_sub(model_canon(a), model_canon(b))
def gl_neg(a): return model_sub(0, model_canon(a))
def gl_mul(a, b): return model_mul(a, b)
def gl_reduce128(lo, hi): return model_reduce128(lo, hi)
def gl_exp7(x):
    x = model_canon(x)
    x2 = model_mul(x, x)
    x3 = model_mul(x2, x)
    x4 = model_mul(x2, x2)
    return model_mul(x3, x4)
def gl_pow(x, e): return model_pow(x, e)
def gl_inv(x): return model_pow(x, P - 2)
def gl_add_raw(a, b): return model_add(a, b)
def gl_mul_add(a, b, c): return model_add(model_mul(a, b), model_canon(c))
def gl_sum_to(n):
    acc = 0
    for i in range(n):
        acc = model_add(acc, model_canon(i))
    return acc


def spec(name, *args):
    if name == "gl_canon": return args[0] % P
    if name == "gl_add": return (args[0] + args[1]) % P
    if name == "gl_sub": return (args[0] - args[1]) % P
    if name == "gl_neg": return (-args[0]) % P
    if name == "gl_mul": return (args[0] * args[1]) % P
    if name == "gl_reduce128": return (args[0] + (args[1] << 64)) % P
    if name == "gl_exp7": return pow(args[0], 7, P)
    if name == "gl_pow": return pow(args[0], args[1], P)
    if name == "gl_inv": return pow(args[0], P - 2, P)
    if name == "gl_mul_add": return (args[0] * args[1] + args[2]) % P
    if name == "gl_sum_to": return sum(range(args[0])) % P
    raise KeyError(name)


EDGE = [0, 1, 2, EPS - 1, EPS, EPS + 1, 2**32, 2**63, P - 2, P - 1, P, P + 1, M64 - 1, M64]

FUNCS = {
    "gl_canon": (gl_canon, 1), "gl_add": (gl_add, 2), "gl_sub": (gl_sub, 2),
    "gl_neg": (gl_neg, 1), "gl_mul": (gl_mul, 2), "gl_reduce128": (gl_reduce128, 2),
    "gl_exp7": (gl_exp7, 1), "gl_mul_add": (gl_mul_add, 3),
}


def selftest():
    rnd = random.Random(1)
    n = 0
    for name, (f, arity) in FUNCS.items():
        pool = EDGE + [rnd.getrandbits(64) for _ in range(40)]
        cases = []
        if arity == 1:
            cases = [(a,) for a in pool]
        elif arity == 2:
            cases = [(a, b) for a in EDGE for b in EDGE]
            cases += [(rnd.getrandbits(64), rnd.getrandbits(64)) for _ in range(20000)]
        else:
            cases = [(a, b, c) for a in EDGE for b in EDGE for c in EDGE[:6]]
            cases += [(rnd.getrandbits(64), rnd.getrandbits(64), rnd.getrandbits(64))
                      for _ in range(5000)]
        for args in cases:
            got = f(*args)
            want = spec(name, *args)
            assert got == want, (name, args, got, want)
            assert got < P, (name, args, got)
            n += 1
    for x in EDGE + [rnd.getrandbits(64) for _ in range(200)]:
        for e in [0, 1, 2, 7, P - 2, P - 1, M64, rnd.getrandbits(64)]:
            assert gl_pow(x, e) == spec("gl_pow", x, e), (x, e)
            n += 1
        if x % P:
            assert gl_mul(gl_inv(x), x) == 1
    for k in [0, 1, 5, 100, 1000]:
        assert gl_sum_to(k) == spec("gl_sum_to", k)
    # add/sub on canonical inputs only (gl_add_raw is the unchecked-precondition version)
    try:
        gl_add_raw(M64, M64)
        raise AssertionError("expected trap")
    except Trap:
        pass
    print(f"goldilocks model ok ({n} checks)")


CALLS = [
    ("gl_canon", [0]), ("gl_canon", [P - 1]), ("gl_canon", [P]), ("gl_canon", [M64]),
    ("gl_add", [1, 2]), ("gl_add", [P - 1, 1]), ("gl_add", [P - 1, P - 1]),
    ("gl_add", [M64, M64]), ("gl_add", [2**63, 2**63]),
    ("gl_sub", [5, 3]), ("gl_sub", [3, 5]), ("gl_sub", [0, P - 1]), ("gl_sub", [M64, 0]),
    ("gl_neg", [0]), ("gl_neg", [1]), ("gl_neg", [P + 5]),
    ("gl_mul", [0, 12345]), ("gl_mul", [3, 7]), ("gl_mul", [P - 1, P - 1]),
    ("gl_mul", [M64, M64]), ("gl_mul", [2**32, 2**32]), ("gl_mul", [2**48, 2**48]),
    ("gl_mul", [0x123456789ABCDEF0, 0x0FEDCBA987654321]),
    ("gl_reduce128", [0, 1]), ("gl_reduce128", [M64, M64]), ("gl_reduce128", [5, 2**32]),
    ("gl_exp7", [2]), ("gl_exp7", [P - 1]), ("gl_exp7", [0xDEADBEEFCAFEBABE]),
    ("gl_pow", [3, 0]), ("gl_pow", [3, 40]), ("gl_pow", [7, P - 1]), ("gl_pow", [2, 96]),
    ("gl_inv", [2]), ("gl_inv", [0x0123456789ABCDEF]), ("gl_inv", [0]),
    ("gl_mul_add", [P - 1, 2, 3]), ("gl_mul_add", [M64, M64, M64]),
    ("gl_sum_to", [0]), ("gl_sum_to", [10]), ("gl_sum_to", [1000]),
    ("gl_add_raw", [P - 1, P - 1]), ("gl_add_raw", [M64, M64]),
]

GLOBAL = {name: obj for name, obj in globals().items() if name.startswith("gl_")}


def expect():
    out = []
    for name, args in CALLS:
        out.append(">>> " + name + " " + " ".join(str(a) for a in args))
        try:
            out.append(str(GLOBAL[name](*args)))
        except Trap as t:
            out.append(f"trap: {t}")
    print("\n".join(out))


if __name__ == "__main__":
    if sys.argv[1:] == ["selftest"]:
        selftest()
    elif sys.argv[1:] == ["expect"]:
        expect()
    else:
        print(__doc__)
        sys.exit(2)
