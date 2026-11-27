#!/usr/bin/env python3
"""Expected values for lib/crypto/vesta-sqrt.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

  python3 tests/models/crypto/vesta-sqrt_ref.py expect   # tests/crypto/vesta-sqrt.expect (all targets)
  python3 tests/models/crypto/vesta-sqrt_ref.py native   # tests/crypto/vesta-sqrt.native.expect (C, wasm)

`vestaSqrtPublic(a)` takes an element of GF(q), the Vesta base field, in Montgomery form
(four little-endian 64-bit limbs of A = a R mod q, R = 2^256) and returns a square root in
the same form, or `None` when a is not a square. There are no published vectors for bare
field square roots. The model is Python integers modulo q: the Legendre symbol (Euler's
criterion) decides `None`, and an independent textbook Tonelli-Shanks gives the root up to
sign.

Which of the two roots comes back is the module's own definition (its comments): with
q - 1 = 2^32 t, t odd, and g = 5^t (a generator of the order-2^32 subgroup), c is the
exponent in [0, 2^32) with a^t g^c = 1 (even when a is a square) and the root is
a^((t+1)/2) g^(c/2), not a canonical choice such as the smaller or the even root
(the cases below have roots of both kinds). The model computes c by a
bitwise discrete logarithm in the 2^32 subgroup (Pohlig-Hellman), independent of the
module's addition chain and byte tables, and checks on every case that the root squares
to a and is the Tonelli-Shanks root up to sign.

Cases: 0, 1, q - 1, 2, small squares and non-residues, 5 and g (non-residues), powers of g
(every digit of c), squares of edge and seeded random values, seeded random non-residues,
and edge Montgomery limbs (A = 1, A = q - 1, A = 2^k).
"""
import random
import sys

Q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001  # Vesta base field
R = 2**256
S = 32
T = (Q - 1) >> S
G = pow(5, T, Q)

assert (Q - 1) % 2**S == 0 and T % 2 == 1
assert pow(G, 2**31, Q) == Q - 1  # g has order exactly 2^32


def legendre(a):
    a %= Q
    if a == 0:
        return 0
    e = pow(a, (Q - 1) // 2, Q)
    assert e in (1, Q - 1)
    return 1 if e == 1 else -1


def tonelli_shanks(a):
    """A square root of the square a, by the textbook algorithm (its own non-residue)."""
    a %= Q
    if a == 0:
        return 0
    s, t = 0, Q - 1
    while t % 2 == 0:
        s, t = s + 1, t // 2
    z = 2
    while legendre(z) != -1:
        z += 1
    m, c, r, u = s, pow(z, t, Q), pow(a, (t + 1) // 2, Q), pow(a, t, Q)
    while u != 1:
        i, uu = 0, u
        while uu != 1:
            uu, i = uu * uu % Q, i + 1
        b = pow(c, 1 << (m - i - 1), Q)
        m, c, r, u = i, b * b % Q, r * b % Q, u * b * b % Q
    assert r * r % Q == a
    return r


def dlog(u):
    """c in [0, 2^32) with g^c = u, for u in the order-2^32 subgroup, one bit at a time."""
    assert pow(u, 2**S, Q) == 1
    c = 0
    ginv = pow(G, -1, Q)
    for k in range(S):
        w = u * pow(ginv, c, Q) % Q
        if pow(w, 2**(S - 1 - k), Q) != 1:
            c |= 1 << k
    assert pow(G, c, Q) == u
    return c


def sqrt(a):
    """The module's root of a (see above), or None."""
    a %= Q
    if a == 0:
        return 0
    if legendre(a) == -1:
        return None
    u = pow(a, T, Q)
    c = dlog(pow(u, -1, Q))  # a^t g^c = 1
    assert c % 2 == 0
    root = pow(a, (T + 1) // 2, Q) * pow(G, c // 2, Q) % Q
    assert root * root % Q == a
    assert root in (tonelli_shanks(a), Q - tonelli_shanks(a))
    return root


def limbs(x):
    return [(x >> (64 * i)) & (2**64 - 1) for i in range(4)]


def call(a):
    """One call on the field element a (passed and returned in Montgomery form)."""
    assert 0 <= a < Q
    mont = a * R % Q
    r = sqrt(a)
    res = "None" if r is None else "Some([" + ", ".join(map(str, limbs(r * R % Q))) + "])"
    return f">>> vestaSqrtPublic [{','.join(map(str, limbs(mont)))}]\n{res}"


def from_mont(A):
    """The element whose Montgomery limbs are A."""
    assert 0 <= A < Q
    return A * pow(R, -1, Q) % Q


def nonresidue(rng):
    while True:
        x = rng.randrange(1, Q)
        if legendre(x) == -1:
            return x


def expect_values():
    vals = [0, 1, Q - 1, 4, 2, 5, G, G * G % Q,
            from_mont(1), from_mont(Q - 1), 3, 9, 7, 2**128 % Q]
    for x in (2, 3, Q - 2, 2**128, 2**254 - 1, (Q - 1) // 2, Q - 2**128):
        vals.append(x * x % Q)
    for k in (2, 6, 2**8 + 2, 2**16 + 2**8 + 2, 2**31 - 2, 2**32 - 2, 2**31, 3, 2**31 + 1):
        vals.append(pow(G, k, Q))
    rng = random.Random("vesta-sqrt-expect")
    vals += [pow(rng.randrange(Q), 2, Q) for _ in range(4)]
    vals += [nonresidue(rng) for _ in range(3)]
    return vals


def native_values():
    vals = []
    for k in range(64):
        vals.append(from_mont(2**k % Q))
    for k in list(range(0, 2**S, 2**S // 64)) + [2**S - 1, 2**S - 2, 2**S - 3]:
        vals.append(pow(G, k, Q))
        vals.append(pow(G, k, Q) * 7 % Q)
    for x in (2**64 - 1, 2**192 - 1, 2**192, Q - 1, Q - 3, (Q + 1) // 2, 2**253, 2**200 + 1):
        vals.append(x * x % Q)
        vals.append(Q - x * x % Q)
    rng = random.Random("vesta-sqrt-native")
    vals += [pow(rng.randrange(Q), 2, Q) for _ in range(150)]
    vals += [nonresidue(rng) for _ in range(30)]
    vals += [rng.randrange(Q) for _ in range(30)]
    vals += [from_mont(rng.randrange(Q)) for _ in range(20)]
    return vals


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    if mode not in ("expect", "native"):
        print(f"usage: {sys.argv[0]} expect|native", file=sys.stderr)
        return 2
    vals = expect_values() if mode == "expect" else native_values()
    roots = [r for r in (sqrt(a) for a in vals) if r]
    assert {r % 2 for r in roots} == {0, 1} and {r < Q // 2 for r in roots} == {True, False}
    print("\n".join(call(a % Q) for a in vals))
    return 0


if __name__ == "__main__":
    sys.exit(main())
