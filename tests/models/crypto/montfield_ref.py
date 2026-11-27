#!/usr/bin/env python3
"""Expected values for lib/crypto/montfield.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

The model is Python integer arithmetic modulo each test prime (`pow` for inverses and
exponentiation, `pow(a, -1, m)` for safegcd's result). The square-root model takes any root
by Python's own Tonelli-Shanks (written from the textbook, independent of RFC 9380's
constant-time form under test) and normalises to the root with an even canonical value,
which is what `testOp` returns. No published vectors exist for bare field arithmetic; the
primes are the published ones (SEC 2, FIPS 186-4, RFC 7748/8032, the BLS12-381 draft).

Each `<name>_op op a b` is one operation on plain integers as N little-endian 64-bit limbs:
0 add, 1 sub, 2 mul, 3 sq, 4 neg, 5 inv (safegcd), 6 inv (Fermat), 7 sqrt, 8 legendre (as
0, 1 or m - 1), 9 a^b, 10 the big-endian encoding round trip.

  python3 tests/models/crypto/montfield_ref.py expect   # tests/crypto/montfield.expect (all targets)
  python3 tests/models/crypto/montfield_ref.py native   # tests/crypto/montfield.native.expect (C, wasm)
"""
import random
import sys

FIELDS = [
    ("k256", 2**256 - 2**32 - 977),
    ("p256", 2**256 - 2**224 + 2**192 + 2**96 - 1),
    ("f25519", 2**255 - 19),
    ("p224", 2**224 - 2**96 + 1),
    ("pastap", 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001),
    ("blsr", 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001),
    ("p384", 2**384 - 2**128 - 2**96 + 2**32 - 1),
    ("blsp", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab),
    ("ed448p", 2**448 - 2**224 - 1),
    ("g512", 2**512 - 569),
    ("p521", 2**521 - 1),
]
M64 = 2**64 - 1


def is_prime(n):
    """Miller-Rabin with the first 20 primes as bases (deterministic far beyond 2^521 is not
    claimed; these are published primes, the check guards against typos)."""
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def nlimbs(m):
    return (m.bit_length() + 63) // 64


def limbs(x, n):
    return [(x >> (64 * i)) & M64 for i in range(n)]


def arr(x, n):
    return "[" + ",".join(str(v) for v in limbs(x, n)) + "]"


def show(x, n):
    return "[" + ", ".join(str(v) for v in limbs(x, n)) + "]"


def sqrt_any(a, m):
    """A square root of a mod m, or None: Tonelli-Shanks (Cohen, Algorithm 1.5.1)."""
    a %= m
    if a == 0:
        return 0
    if pow(a, (m - 1) // 2, m) != 1:
        return None
    q, s = m - 1, 0
    while q % 2 == 0:
        q, s = q // 2, s + 1
    z = 2
    while pow(z, (m - 1) // 2, m) != m - 1:
        z += 1
    c, x, t, r = pow(z, q, m), pow(a, (q + 1) // 2, m), pow(a, q, m), s
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2, i = t2 * t2 % m, i + 1
        b = pow(c, 1 << (r - i - 1), m)
        x, c, t, r = x * b % m, b * b % m, t * b * b % m, i
    assert x * x % m == a
    return x


def op(o, a, b, m):
    """The model of `testOp`; None means all ones."""
    if o == 0:
        return (a + b) % m
    if o == 1:
        return (a - b) % m
    if o == 2:
        return a * b % m
    if o == 3:
        return a * a % m
    if o == 4:
        return -a % m
    if o in (5, 6):
        return pow(a, -1, m) if a else 0
    if o == 7:
        r = sqrt_any(a, m)
        if r is None:
            return None
        return r if r % 2 == 0 else m - r if r else 0
    if o == 8:
        if a == 0:
            return 0
        return 1 if pow(a, (m - 1) // 2, m) == 1 else m - 1
    if o == 9:
        return pow(a, b, m)
    return a


def call(name, m, o, a, b):
    n = nlimbs(m)
    r = op(o, a, b, m)
    res = "[" + ", ".join([str(M64)] * n) + "]" if r is None else show(r, n)
    return f">>> {name}_op {o} {arr(a, n)} {arr(b, n)}\n{res}"


def edge(m):
    n = nlimbs(m)
    vals = [0, 1, 2, 3, 4, m - 1, m - 2, (m - 1) // 2, (m + 1) // 2, 2**64 - 1, 2**64,
            2**(64 * (n - 1)) - 1, 2**(m.bit_length() - 1), m - 2**64]
    return [v for v in vals if 0 <= v < m]


def shape(m):
    """[BITS, L, BATCHES, S]: the bit length, signed62 limbs (BITS / 62 + 1), batches of 59
    divsteps (590 divsteps up to 256 bits, else Bernstein-Yang Theorem 11.2's
    floor((49 d + 57) / 17), plus one, in whole batches) and the 2-adicity of m - 1."""
    bits = m.bit_length()
    steps = 590 if bits <= 256 else (49 * bits + 57) // 17 + 1
    s = 0
    while (m - 1) >> s & 1 == 0:
        s += 1
    return [bits, bits // 62 + 1, -(-steps // 59), s]


def cases(name, m, rng, native):
    out = []
    vals = edge(m) if native else [0, 1, m - 1, 2**64 + 3]
    vals += [rng.randrange(m) for _ in range(12 if native else 2)]
    pairs = [(a, b) for a in vals for b in vals[::3]] if native else list(zip(vals, vals[1:] + vals[:1]))
    for a, b in pairs:
        for o in (0, 1, 2):
            out.append(call(name, m, o, a, b))
    # exponentiation with an exponent below m (the exponent is a plain integer)
    for a, b in pairs[:: 7 if native else 1]:
        out.append(call(name, m, 9, a, b))
    slow = name in ("p224", "p521", "g512")      # long square roots / inversions in the interpreter
    for a in vals:
        for o in (3, 4, 8, 10):
            out.append(call(name, m, o, a, 0))
        if native or not slow:
            for o in (5, 6):
                out.append(call(name, m, o, a, 0))
            out.append(call(name, m, 7, a, 0))
            if native:
                out.append(call(name, m, 7, a * a % m, 0))   # a square, always
    return out


def main():
    for name, m in FIELDS:
        assert is_prime(m), name
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    native = mode == "native"
    out = []
    if not native:
        for name, m in FIELDS:
            if name in ("p384", "p224"):
                out.append(f">>> {name}_shape\n" + str(shape(m)).replace(",", ", ").replace(",  ", ", "))
    for name, m in FIELDS:
        rng = random.Random(f"montfield-{name}-{mode}")
        out += cases(name, m, rng, native)
    print("\n".join(out))


if __name__ == "__main__":
    main()
