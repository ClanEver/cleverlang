#!/usr/bin/env python3
"""Expected values for lib/crypto/groth16.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

Groth16 verification over BLS12-381 in the bellman / zkcrypto wire formats:
  * the key prefix is bellman's `VerifyingKey::write` (the groth16 crate 0.2.0 of
    github.com/zkcrypto/bellman, path groth16/, commit 276e738eca9bc834ad732b6169f7326a910c0469,
    src/lib.rs):
    alpha_g1, beta_g1 (96 bytes each), beta_g2, gamma_g2 (192 each), delta_g1 (96),
    delta_g2 (192), the number of IC points as a big-endian u32, then the IC points (96
    each), every point in zkcrypto's uncompressed encoding (x || y, an Fp2 value as
    c1 || c0; the top three bits of the first byte are the compression, infinity and sort
    flags, all clear here). `groth16PrepareTrustedKey(prefix, n)` takes exactly
    868 + 96 (n + 1) bytes whose count field is n + 1 (n at most 64); like bellman's reader
    it refuses an IC point at infinity; beta_g1 and delta_g1 are not read (verification
    does not use them), here as in the function under test;
  * the proof is bellman's `Proof::write`: A (48), B (96), C (48) in zkcrypto's compressed
    encoding (flag 0x80 set, 0x40 for the point at infinity, which `Proof::read`
    refuses, 0x20 when y is the lexicographically largest root), each point on its curve
    and in its prime-order subgroup;
  * the public inputs are n scalars of Fr, 32 bytes each, little endian (`Fr::from_repr`,
    canonical: below r);
  * Valid iff e(A, B) = e(alpha, beta) e(IC0 + sum x_i IC_i, gamma) e(C, delta).

Published values: the BLS12-381 parameters, generators and pairing of
tests/models/crypto/bls12381_ref.py (imported, with its check against zkcrypto's
`Gt::generator`), and the point encodings of zkcrypto/bls12_381's own test vectors
(ZK_ENCODINGS below): the model's encoders must reproduce them before anything is printed.
No serialized BLS12-381 Groth16 key and proof ships with the bellman, groth16 or bls12_381
crates (their tests build circuits at run time), and a Zcash Sapling vector would need the
published parameter files (a download) and the derivation of a transaction's public inputs,
so the keys and proofs here are built by the model:
the toxic waste alpha, beta, gamma, delta and the IC points are multiples of the
generators by known scalars, and a valid proof is A = [s_a] G1, B = [s_b] G2 with C solved
from s_a s_b = a b + acc g + s_c d (mod r). Every verdict is decided by the model's
decoders and its pairing equation, computed with four textbook pairings
(bls12381_ref.pairing: affine Miller loop over Fp12, the final exponent as one power), and
cross-checked against the same equation on the known discrete logarithms.

  python3 tests/models/crypto/groth16_ref.py expect   # tests/crypto/groth16.expect (all targets)
  python3 tests/models/crypto/groth16_ref.py native   # tests/crypto/groth16.native.expect (C, wasm)

A `Groth16Key` holds heap values, which the host cannot pass, so the calls go through the
export `groth16_check(prefix, n, proof, inputs)`: None when the key is refused, else
Some(groth16Verify(proof, inputs, key)). `groth16.expect` holds the refused key prefixes
(through `groth16PrepareTrustedKey`) and four verifications; the native file all 56 cases.
A key the function accepts prints its internal Montgomery-form tables, which no
independent model gives, so accepted keys are only seen through their verdicts.
"""
import random
import sys

from bls12381_ref import (F1, F2, G1, G2, ONE12, ZK_GT_GENERATOR, f2add, f2mul, g_add,
                          g_mul, p, pairing, pmul, r, tower_words)

# ---- published encodings ---------------------------------------------------------------
#
# zkcrypto/bls12_381's test vectors (src/tests/g1_compressed_valid_test_vectors.dat,
# g2_compressed_..., g1_uncompressed_..., g2_uncompressed_...; crate bls12_381 0.9.0 on
# crates.io, github.com/zkcrypto/bls12_381 at commit
# 5d22dd74c2a14fb9f3d3b85ae2c39d0c669ddd99, MIT / Apache-2.0): record k of each file is the
# encoding of [k] G (record 0 the point at infinity). Records 0, 1, 2 and 999 of each,
# copied unmodified (hex); files' SHA-256 8acaa1d5..., b75bc2e4..., e25aae8e..., 80fd0516...
ZK_ENCODINGS = {
    ("g1c", 0): "c0" + "00" * 47,
    ("g1c", 1): "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb",
    ("g1c", 2): "a572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e",
    ("g1c", 999): "b94ba65546846b439edbfc9da84c1c2d2af3d0ede8c88ec50fce2e1c3f782e932205982683f0802a4dce313610bbb2db",
    ("g2c", 0): "c0" + "00" * 95,
    ("g2c", 1): "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e"
                "024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8",
    ("g2c", 2): "aa4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c33577"
                "1638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053",
    ("g2c", 999): "b58f8116e02e856737dfccdad0a7f100f813c36f9a35349e7ea62facb2824c9277bd34e6581df83deaf3c126e712f15e"
                  "0b2fd8eb8ae8e2df5281e47abf6334ca1ec378061143ce7c1c804ad9c409c42dab34c78d9d7904a8754cb2817a93c7ea",
    ("g1u", 0): "40" + "00" * 95,
    ("g1u", 1): "17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb"
                "08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1",
    ("g1u", 2): "0572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e"
                "166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d28",
    ("g1u", 999): "194ba65546846b439edbfc9da84c1c2d2af3d0ede8c88ec50fce2e1c3f782e932205982683f0802a4dce313610bbb2db"
                  "110cf0bbf7d06446072f32b6859704b28f9f8450acd4e766cb587769c3af2ee7cd3fa1589a9ae62fbff503fd953a78d6",
    ("g2u", 0): "40" + "00" * 191,
    ("g2u", 1): "13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e"
                "024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8"
                "0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be"
                "0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801",
    ("g2u", 2): "0a4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c33577"
                "1638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053"
                "0f6d4552fa65dd2638b361543f887136a43253d9c66c411697003f7a13c308f5422e1aa0a59c8967acdefd8b6e36ccf3"
                "0468fb440d82b0630aeb8dca2b5256789a66da69bf91009cbfe6bd221e47aa8ae88dece9764bf3bd999d95d71e4c9899",
    ("g2u", 999): "158f8116e02e856737dfccdad0a7f100f813c36f9a35349e7ea62facb2824c9277bd34e6581df83deaf3c126e712f15e"
                  "0b2fd8eb8ae8e2df5281e47abf6334ca1ec378061143ce7c1c804ad9c409c42dab34c78d9d7904a8754cb2817a93c7ea"
                  "15e29105a7febfd8cd1ba7cc8d7401baef3f2212cd3e44c57e6c08b1f8f2b13a8bf6c6feaac062bed7c77e73c5bfa4e8"
                  "018a2e642c58de7e025ebabced7472448580b0dc73aae6d4612a7115d00b1c2f8d71030a13bc9f10c03fde318d3cfca3",
}

# ---- square roots and the sort flag --------------------------------------------------------

HALF = (p - 1) // 2


def sqrt1(a):
    """A square root in Fp (p = 3 mod 4), or None."""
    s = pow(a, (p + 1) // 4, p)
    return s if s * s % p == a % p else None


def sqrt2(a):
    """A square root in Fp2 = Fp[u] / (u^2 + 1) by the norm (the "complex" method), or None:
    (x0 + x1 u)^2 = a0 + a1 u gives x0^2 = (a0 + t) / 2 with t^2 = a0^2 + a1^2."""
    a0, a1 = a
    if a1 == 0:
        s = sqrt1(a0)
        return (s, 0) if s is not None else ((0, sqrt1(-a0 % p)) if sqrt1(-a0 % p) is not None else None)
    t = sqrt1((a0 * a0 + a1 * a1) % p)
    if t is None:
        return None
    inv2 = pow(2, -1, p)
    for tt in (t, -t % p):
        x0 = sqrt1((a0 + tt) * inv2 % p)
        if x0:
            x = (x0, a1 * pow(2 * x0, -1, p) % p)
            assert f2mul(x, x) == (a0 % p, a1 % p)
            return x
    return None


def largest1(y): return y > HALF
def largest2(y): return largest1(y[1]) or (y[1] == 0 and largest1(y[0]))
def be(v, n=48): return v.to_bytes(n, "big")


# ---- zkcrypto's encodings ------------------------------------------------------------------


def enc_g1c(P):
    if P is None:
        return b"\xc0" + bytes(47)
    b = bytearray(be(P[0]))
    b[0] |= 0x80 | (0x20 if largest1(P[1]) else 0)
    return bytes(b)


def enc_g2c(P):
    if P is None:
        return b"\xc0" + bytes(95)
    b = bytearray(be(P[0][1]) + be(P[0][0]))
    b[0] |= 0x80 | (0x20 if largest2(P[1]) else 0)
    return bytes(b)


def enc_g1u(P):
    return b"\x40" + bytes(95) if P is None else be(P[0]) + be(P[1])


def enc_g2u(P):
    if P is None:
        return b"\x40" + bytes(191)
    return be(P[0][1]) + be(P[0][0]) + be(P[1][1]) + be(P[1][0])


def on1(P): return (P[1] * P[1] - P[0] ** 3 - 4) % p == 0
def on2(P): return f2mul(P[1], P[1]) == f2add(f2mul(f2mul(P[0], P[0]), P[0]), (4, 4))


BAD = "bad"     # a decoder's refusal (the point at infinity is None)


def dec_g1c(b):
    """zkcrypto's G1Affine::from_compressed: a point, None (infinity) or BAD."""
    if len(b) != 48 or not b[0] & 0x80:
        return BAD
    inf, sort = b[0] & 0x40, b[0] & 0x20
    x = int.from_bytes(bytes([b[0] & 0x1f]) + b[1:], "big")
    if inf:
        return None if not sort and x == 0 else BAD
    if x >= p:
        return BAD
    y = sqrt1((x ** 3 + 4) % p)
    if y is None:
        return BAD
    if largest1(y) != bool(sort):
        y = -y % p
    P = (x, y)
    return P if g_mul(r, P, F1) is None else BAD


def dec_g2c(b):
    if len(b) != 96 or not b[0] & 0x80:
        return BAD
    inf, sort = b[0] & 0x40, b[0] & 0x20
    x1 = int.from_bytes(bytes([b[0] & 0x1f]) + b[1:48], "big")
    x0 = int.from_bytes(b[48:], "big")
    if inf:
        return None if not sort and x0 == x1 == 0 else BAD
    if x0 >= p or x1 >= p:
        return BAD
    x = (x0, x1)
    y = sqrt2(f2add(f2mul(f2mul(x, x), x), (4, 4)))
    if y is None:
        return BAD
    if largest2(y) != bool(sort):
        y = (-y[0] % p, -y[1] % p)
    P = (x, y)
    return P if g_mul(r, P, F2) is None else BAD


def dec_g1u(b):
    """zkcrypto's G1Affine::from_uncompressed without the subgroup check (the key is
    trusted; no case here has a key point outside its subgroup)."""
    if b[0] & 0x80 or b[0] & 0x20:
        return BAD
    if b[0] & 0x40:
        return None if not any(b[1:]) and b[0] == 0x40 else BAD
    x, y = int.from_bytes(b[:48], "big"), int.from_bytes(b[48:], "big")
    return (x, y) if x < p and y < p and on1((x, y)) else BAD


def dec_g2u(b):
    if b[0] & 0x80 or b[0] & 0x20:
        return BAD
    if b[0] & 0x40:
        return None if not any(b[1:]) and b[0] == 0x40 else BAD
    v = [int.from_bytes(b[48 * i:48 * i + 48], "big") for i in range(4)]
    P = ((v[1], v[0]), (v[3], v[2]))
    return P if all(c < p for c in v) and on2(P) else BAD


# ---- the verifier -------------------------------------------------------------------------


def read_key(prefix, n):
    """groth16PrepareTrustedKey(prefix, n): bellman's VerifyingKey::read on exactly the
    prefix of n + 1 IC points, without beta_g1 and delta_g1, or None."""
    if len(prefix) != 868 + 96 * (n + 1) or int.from_bytes(prefix[864:868], "big") != n + 1:
        return None
    key = {"alpha": dec_g1u(prefix[0:96]), "beta": dec_g2u(prefix[192:384]),
           "gamma": dec_g2u(prefix[384:576]), "delta": dec_g2u(prefix[672:864]),
           "ic": [dec_g1u(prefix[868 + 96 * i:964 + 96 * i]) for i in range(n + 1)]}
    pts = [key["alpha"], key["beta"], key["gamma"], key["delta"]] + key["ic"]
    if any(P is BAD for P in pts) or any(P is None for P in key["ic"]):
        return None                    # bellman: "point at infinity" for an IC point
    assert None not in pts             # no case gives alpha, beta, gamma or delta at infinity
    return key


PAIRINGS = {}


def e(P, Q):
    """The textbook pairing (bls12381_ref), 1 when P is the identity; memoized."""
    if P is None:
        return ONE12
    k = (P, Q)
    if k not in PAIRINGS:
        PAIRINGS[k] = pairing(P, Q)
    return PAIRINGS[k]


def verify(key, proof, inputs):
    """groth16Verify's verdict: Valid, Encoding, Inputs or Pairing (each case has one fault)."""
    if len(proof) != 192:
        return "Encoding"
    a, b, c = dec_g1c(proof[:48]), dec_g2c(proof[48:144]), dec_g1c(proof[144:])
    if BAD in (a, b, c) or None in (a, b, c):
        return "Encoding"              # bellman's Proof::read refuses the point at infinity
    n = len(key["ic"]) - 1
    if len(inputs) != 32 * n:
        return "Inputs"
    xs = [int.from_bytes(inputs[32 * i:32 * i + 32], "little") for i in range(n)]
    if any(x >= r for x in xs):
        return "Inputs"
    acc = key["ic"][0]
    for x, P in zip(xs, key["ic"][1:]):
        acc = g_add(acc, g_mul(x, P, F1), *F1)
    rhs = pmul(pmul(e(key["alpha"], key["beta"]), e(acc, key["gamma"])), e(c, key["delta"]))
    return "Valid" if e(a, b) == rhs else "Pairing"


# ---- keys and proofs from known scalars -----------------------------------------------------


class Key:
    """A key with toxic waste (a, b, g, d) and IC_i = [k_i] G1."""

    def __init__(self, rng, n, ks=None):
        self.a, self.b, self.g, self.d = (rng.randrange(1, r) for _ in range(4))
        self.ks = ks if ks is not None else [rng.randrange(1, r) for _ in range(n + 1)]
        self.n = len(self.ks) - 1
        self.ic = [g_mul(k, G1, F1) for k in self.ks]

    def prefix(self, ic=None, **subst):
        """The bellman encoding; `subst` replaces a field's bytes, `ic` the IC points' bytes."""
        f = {"alpha": enc_g1u(g_mul(self.a, G1, F1)), "beta1": enc_g1u(g_mul(self.b, G1, F1)),
             "beta": enc_g2u(g_mul(self.b, G2, F2)), "gamma": enc_g2u(g_mul(self.g, G2, F2)),
             "delta1": enc_g1u(g_mul(self.d, G1, F1)), "delta": enc_g2u(g_mul(self.d, G2, F2))}
        f.update(subst)
        ics = ic if ic is not None else [enc_g1u(P) for P in self.ic]
        return (f["alpha"] + f["beta1"] + f["beta"] + f["gamma"] + f["delta1"] + f["delta"]
                + (self.n + 1).to_bytes(4, "big") + b"".join(ics))

    def acc(self, xs):
        return (self.ks[0] + sum(x * k for x, k in zip(xs, self.ks[1:]))) % r

    def prove(self, xs, sa, sb):
        """(s_a, s_b, s_c) of a valid proof of xs."""
        sc = (sa * sb - self.a * self.b - self.acc(xs) * self.g) * pow(self.d, -1, r) % r
        assert sc
        return sa, sb, sc

    def holds(self, xs, s):
        """The verification equation on the discrete logarithms."""
        sa, sb, sc = s
        return sa * sb % r == (self.a * self.b + self.acc(xs) * self.g + sc * self.d) % r


def proof_bytes(s):
    sa, sb, sc = s
    return enc_g1c(g_mul(sa, G1, F1)) + enc_g2c(g_mul(sb, G2, F2)) + enc_g1c(g_mul(sc, G1, F1))


def scalars(xs): return b"".join(x.to_bytes(32, "little") for x in xs)


def small_x1(rng):
    """A scalar whose multiple of G1 has x < 2^381 - p (so x + p still fits the flags)."""
    while True:
        k = rng.randrange(1, r)
        if g_mul(k, G1, F1)[0] + p < 2**381:
            return k


def small_x2(rng):
    while True:
        k = rng.randrange(1, r)
        x = g_mul(k, G2, F2)[0]
        if x[0] + p < 2**381 and x[1] + p < 2**381:
            return k


def off_subgroup1(rng):
    """Points of E(Fp) outside G1 with a random x (h1 > 1)."""
    while True:
        x = rng.randrange(p)
        y = sqrt1((x ** 3 + 4) % p)
        if y is not None and g_mul(r, (x, y), F1) is not None:
            return (x, y)


def off_subgroup2(rng):
    while True:
        x = (rng.randrange(p), rng.randrange(p))
        y = sqrt2(f2add(f2mul(f2mul(x, x), x), (4, 4)))
        if y is not None and g_mul(r, (x, y), F2) is not None:
            return (x, y)


def no_root1():
    x = 1
    while sqrt1((x ** 3 + 4) % p) is not None:
        x += 1
    return x


def no_root2():
    x = (1, 0)
    while sqrt2(f2add(f2mul(f2mul(x, x), x), (4, 4))) is not None:
        x = (x[0] + 1, 0)
    return x


def with_byte0(b, mask_clear, mask_set):
    b = bytearray(b)
    b[0] = (b[0] & ~mask_clear & 0xff) | mask_set
    return bytes(b)


def plus_p1(P, sort):
    """G1 compressed with x + p in place of x."""
    b = bytearray(be(P[0] + p))
    assert b[0] < 0x20
    b[0] |= 0x80 | sort
    return bytes(b)


# ---- the cases ---------------------------------------------------------------------------


def key_refusals(rng):
    """[(label, prefix, n)] that groth16PrepareTrustedKey must refuse, cheapest first."""
    k = Key(rng, 1)
    good = k.prefix()
    assert read_key(good, 1) is not None
    a_pt = g_mul(k.a, G1, F1)
    d_pt = g_mul(k.d, G2, F2)
    g_pt = g_mul(k.g, G2, F2)
    b_pt = g_mul(k.b, G2, F2)
    out = [
        ("empty prefix", b"", 0),
        ("one byte short", good[:-1], 1),
        ("one byte long", good + b"\x00", 1),
        ("prefix of 1 input, n = 0", good, 0),
        ("count field 3 for n = 1", good[:864] + (3).to_bytes(4, "big") + good[868:], 1),
        ("alpha off the curve (y + 1)", k.prefix(alpha=enc_g1u((a_pt[0], (a_pt[1] + 1) % p))), 1),
        ("beta off the curve", k.prefix(beta=enc_g2u((b_pt[0], ((b_pt[1][0] + 1) % p, b_pt[1][1])))), 1),
        ("gamma with y.c0 + p", k.prefix(gamma=enc_g2u(g_pt)[:144] + be(g_pt[1][0] + p)), 1),
        ("delta with the compression flag", k.prefix(delta=with_byte0(enc_g2u(d_pt), 0, 0x80)), 1),
        ("IC0 off the curve", k.prefix(ic=[enc_g1u((k.ic[0][0], (k.ic[0][1] + 1) % p)), enc_g1u(k.ic[1])]), 1),
        ("IC1 at infinity", k.prefix(ic=[enc_g1u(k.ic[0]), enc_g1u(None)]), 1),
        ("IC1 with the sort flag", k.prefix(ic=[enc_g1u(k.ic[0]), with_byte0(enc_g1u(k.ic[1]), 0, 0x20)]), 1),
    ]
    for label, prefix, n in out:
        assert read_key(prefix, n) is None, label
    return out


def verify_cases(rng):
    """[(label, prefix, n, proof, inputs, verdict)] for the proposed `groth16_check`."""
    cases = []

    def add(label, key, n, proof, inputs, want, scal=None):
        got = verify(read_key(key, n), proof, inputs)
        assert got == want, (label, got, want)
        if scal is not None:                       # the equation on the discrete logarithms
            assert scal == (want == "Valid"), label
        cases.append((label, key, n, proof, inputs, want))

    # n = 0, 1, 3: valid proofs
    k0 = Key(rng, 0)
    s = k0.prove([], rng.randrange(1, r), rng.randrange(1, r))
    add("n = 0, valid", k0.prefix(), 0, proof_bytes(s), b"", "Valid", k0.holds([], s))
    k1 = Key(rng, 1)
    p1 = k1.prefix()
    xs = [rng.randrange(r)]
    sa, sb = small_x1(rng), small_x2(rng)
    s1 = k1.prove(xs, sa, sb)
    pr1 = proof_bytes(s1)
    add("n = 1, valid", p1, 1, pr1, scalars(xs), "Valid", k1.holds(xs, s1))
    for x, label in ((0, "input 0"), (r - 1, "input r - 1"),
                     (-k1.ks[0] * pow(k1.ks[1], -1, r) % r, "IC0 + x IC1 = 0")):
        s = k1.prove([x], rng.randrange(1, r), rng.randrange(1, r))
        add(f"n = 1, valid, {label}", p1, 1, proof_bytes(s), scalars([x]), "Valid", k1.holds([x], s))
    k3 = Key(rng, 3)
    p3 = k3.prefix()
    xs3 = [rng.randrange(r) for _ in range(3)]
    s3 = k3.prove(xs3, rng.randrange(1, r), rng.randrange(1, r))
    add("n = 3, valid", p3, 3, proof_bytes(s3), scalars(xs3), "Valid", k3.holds(xs3, s3))
    z = [rng.randrange(r), rng.randrange(r)]
    z.append(-(k3.ks[0] + z[0] * k3.ks[1] + z[1] * k3.ks[2]) * pow(k3.ks[3], -1, r) % r)
    assert k3.acc(z) == 0
    s = k3.prove(z, rng.randrange(1, r), rng.randrange(1, r))
    add("n = 3, valid, IC0 + sum x_i IC_i = 0", p3, 3, proof_bytes(s), scalars(z), "Valid", k3.holds(z, s))
    c = rng.randrange(1, r)
    for ks, label in (([rng.randrange(1, r), c, c], "IC1 = IC2"), ([rng.randrange(1, r), c, r - c], "IC2 = -IC1")):
        kk = Key(rng, 2, ks)
        x = rng.randrange(r)
        s = kk.prove([x, x], rng.randrange(1, r), rng.randrange(1, r))
        add(f"n = 2, valid, {label}, equal inputs", kk.prefix(), 2, proof_bytes(s), scalars([x, x]),
            "Valid", kk.holds([x, x], s))
    k64 = Key(rng, 64)
    xs64 = [rng.randrange(r) for _ in range(64)]
    s = k64.prove(xs64, rng.randrange(1, r), rng.randrange(1, r))
    add("n = 64, valid", k64.prefix(), 64, proof_bytes(s), scalars(xs64), "Valid", k64.holds(xs64, s))

    # Encoding: proof length, flags, x >= p, no square root, outside the subgroup
    A, B, C = pr1[:48], pr1[48:144], pr1[144:]
    ap, bp = g_mul(sa, G1, F1), g_mul(sb, G2, F2)
    for label, proof in (
        ("proof of 0 bytes", b""), ("proof of 191 bytes", pr1[:191]), ("proof of 193 bytes", pr1 + b"\x00"),
        ("A without the compression flag", with_byte0(A, 0x80, 0) + B + C),
        ("A with the infinity flag", with_byte0(A, 0, 0x40) + B + C),
        ("A at infinity", enc_g1c(None) + B + C),
        ("B at infinity", A + enc_g2c(None) + C),
        ("C at infinity", A + B + enc_g1c(None)),
        ("A with x + p", plus_p1(ap, A[0] & 0x20) + B + C),
        ("B with x.c1 + p", A + bytes([B[0] & 0xe0 | be(bp[0][1] + p)[0]]) + be(bp[0][1] + p)[1:] + B[48:] + C),
        ("B with x.c0 + p", A + B[:48] + be(bp[0][0] + p) + C),
        ("A with no square root", enc_g1c((no_root1(), 0)) + B + C),
        ("B with no square root", A + enc_g2c((no_root2(), (0, 0))) + C),
        ("A = (0, 2), of order 3", enc_g1c((0, 2)) + B + C),
        ("A outside G1", enc_g1c(off_subgroup1(rng)) + B + C),
        ("B outside G2", A + enc_g2c(off_subgroup2(rng)) + C),
        ("C outside G1", A + B + enc_g1c(off_subgroup1(rng))),
    ):
        add(label, p1, 1, proof, scalars(xs), "Encoding")

    # Inputs: wrong lengths, scalars not below r
    for label, inputs in (("no input for n = 1", b""), ("31 input bytes", scalars(xs)[:31]),
                          ("33 input bytes", scalars(xs) + b"\x00"), ("64 input bytes", scalars(xs + xs)),
                          ("input r", scalars([r])), ("input 2^256 - 1", b"\xff" * 32)):
        add(label, p1, 1, pr1, inputs, "Inputs")
    add("n = 0 with one input", k0.prefix(), 0, proof_bytes(k0.prove([], 2, 3)), scalars([0]), "Inputs")
    add("n = 3, second input r", p3, 3, proof_bytes(s3), scalars([xs3[0], r, xs3[2]]), "Inputs")

    # Pairing: a changed proof, input or key
    def flip(b): return bytes([b[0] ^ 0x20]) + b[1:]
    for label, proof, inputs, scal in (
        ("A negated (sort flag)", flip(A) + B + C, scalars(xs), k1.holds(xs, (r - sa, sb, s1[2]))),
        ("B negated (sort flag)", A + flip(B) + C, scalars(xs), k1.holds(xs, (sa, r - sb, s1[2]))),
        ("C negated (sort flag)", A + B + flip(C), scalars(xs), k1.holds(xs, (sa, sb, r - s1[2]))),
        ("A + G1", proof_bytes((sa + 1, sb, s1[2])), scalars(xs), k1.holds(xs, (sa + 1, sb, s1[2]))),
        ("B + G2", proof_bytes((sa, sb + 1, s1[2])), scalars(xs), k1.holds(xs, (sa, sb + 1, s1[2]))),
        ("C + G1", proof_bytes((sa, sb, s1[2] + 1)), scalars(xs), k1.holds(xs, (sa, sb, s1[2] + 1))),
        ("input + 1", pr1, scalars([(xs[0] + 1) % r]), k1.holds([(xs[0] + 1) % r], s1)),
    ):
        add(label, p1, 1, proof, inputs, "Pairing", scal)
    sw = [xs3[1], xs3[0], xs3[2]]
    add("n = 3, first two inputs swapped", p3, 3, proof_bytes(s3), scalars(sw), "Pairing", k3.holds(sw, s3))
    k1b = Key(rng, 1)
    add("n = 1, another key", k1b.prefix(), 1, pr1, scalars(xs), "Pairing", k1b.holds(xs, s1))
    return cases


# ---- output ------------------------------------------------------------------------------


def lst(b): return "[" + ",".join(str(v) for v in b) + "]"


def check_published():
    """The encoders reproduce zkcrypto's vectors and the pairing its Gt::generator."""
    enc = {"g1c": lambda k: enc_g1c(g_mul(k, G1, F1)), "g2c": lambda k: enc_g2c(g_mul(k, G2, F2)),
           "g1u": lambda k: enc_g1u(g_mul(k, G1, F1)), "g2u": lambda k: enc_g2u(g_mul(k, G2, F2))}
    dec = {"g1c": dec_g1c, "g2c": dec_g2c, "g1u": dec_g1u, "g2u": dec_g2u}
    for (kind, k), h in ZK_ENCODINGS.items():
        assert enc[kind](k).hex() == h, (kind, k)
        P = dec[kind](bytes.fromhex(h))
        assert P == (g_mul(k, G1, F1) if kind[1] == "1" else g_mul(k, G2, F2)), (kind, k)
    w = tower_words(pairing(G1, G2))
    zk = [sum(ZK_GT_GENERATOR[6 * k + i] << (64 * i) for i in range(6)) * pow(2**384, -1, p) % p
          for k in range(12)]
    assert [sum(w[6 * k + i] << (64 * i) for i in range(6)) for k in range(12)] == zk


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    if mode not in ("expect", "native"):
        raise SystemExit(f"usage: {sys.argv[0]} expect|native")
    check_published()
    rng = random.Random("groth16")
    refusals = key_refusals(rng)
    cases = verify_cases(rng)

    def check(prefix, n, proof, inputs, want):
        return (f">>> groth16_check {lst(prefix)} {n} {lst(proof)} {lst(inputs)}\n"
                f"Some(Groth16Result.{want})")

    if mode == "expect":
        # the refusals first: the first eight calls also run on the Lean model
        out = [f">>> groth16PrepareTrustedKey {lst(prefix)} {n}\nNone" for _, prefix, n in refusals]
        quick = ("n = 0, valid", "n = 1, valid", "A at infinity", "input + 1")
        out += [check(*c[1:]) for c in cases if c[0] in quick]
        assert len(out) == len(refusals) + len(quick)
    else:
        out = [f">>> groth16_check {lst(prefix)} {n} [] []\nNone" for _, prefix, n in refusals]
        out += [check(*c[1:]) for c in cases]
    print("\n".join(out))


if __name__ == "__main__":
    main()
