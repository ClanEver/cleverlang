#!/usr/bin/env python3
"""Expected values for lib/crypto/ed448.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

Sources:
  * RFC 8032 §7.4: the nine Ed448 vectors (tests/vectors/crypto/rfc8032_ed448.json,
    extracted from https://www.rfc-editor.org/rfc/rfc8032.txt), including one with a
    context;
  * Project Wycheproof ed448_test.json (tests/vectors/crypto, `testvectors_v1/` at commit
    d5f724a21e449bbf8f142e032a6bf86884f2851c, Apache-2.0, unmodified);
  * hashlib's SHAKE256 for the hashes of the model.
The model is the reference code of RFC 8032 §6 transcribed for Ed448 (§5.2): affine-free
projective Edwards arithmetic on Python integers, the §5.2.3 decoder and the §5.2.7
cofactored verification. It must agree with every RFC and Wycheproof verdict, and the
public keys of the RFC vectors must be [s]B for the secret's clamped scalar, before the
script prints anything. Signatures that are not 114 bytes and public keys that are not 57
bytes cannot be passed to the export and are not called (Wycheproof marks all of them
invalid).

  python3 tests/models/crypto/ed448_ref.py expect   # tests/crypto/ed448.expect (all targets)
  python3 tests/models/crypto/ed448_ref.py native   # tests/crypto/ed448.native.expect (C, wasm)
"""
import hashlib
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
p = 2**448 - 2**224 - 1
L = 2**446 - 13818066809895115352007386748515426880336692474882178609894547503885
d = -39081 % p
B = (224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
     298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660)


def add(P, Q):
    """RFC 8032 §5.2.4 addition in projective coordinates (X, Y, Z)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    A = Z1 * Z2 % p
    Bv = A * A % p
    C = X1 * X2 % p
    D = Y1 * Y2 % p
    E = d * C * D % p
    F = (Bv - E) % p
    G = (Bv + E) % p
    H = (X1 + Y1) * (X2 + Y2) % p
    return (A * F * (H - C - D) % p, A * G * (D - C) % p, F * G % p)


def mul(k, P):
    Q = (0, 1, 1)
    while k:
        if k & 1:
            Q = add(Q, P)
        P = add(P, P)
        k >>= 1
    return Q


def affine(P):
    zi = pow(P[2], p - 2, p)
    return (P[0] * zi % p, P[1] * zi % p)


def encode(P):
    x, y = affine(P)
    b = bytearray(y.to_bytes(57, "little"))
    b[56] |= (x & 1) << 7
    return bytes(b)


def decode(b):
    """RFC 8032 §5.2.3; None if invalid."""
    if len(b) != 57:
        return None
    sign = b[56] >> 7
    y = int.from_bytes(b, "little") & ~(1 << 455)
    if y >= p:
        return None
    u, v = (y * y - 1) % p, (d * y * y - 1) % p
    x = pow(u, 3, p) * v * pow(pow(u, 5, p) * pow(v, 3, p), (p - 3) // 4, p) % p
    if v * x * x % p != u:
        return None
    if x == 0 and sign == 1:
        return None
    if x & 1 != sign:
        x = p - x
    return (x, y, 1)


def dom4(ctx):
    return b"SigEd448" + bytes([0, len(ctx)]) + ctx


def verify(pk, sig, msg, ctx=b""):
    if len(sig) != 114 or len(pk) != 57 or len(ctx) > 255:
        return False
    A, R = decode(pk), decode(sig[:57])
    S = int.from_bytes(sig[57:], "little")
    if A is None or R is None or S >= L:
        return False
    k = int.from_bytes(hashlib.shake_256(dom4(ctx) + sig[:57] + pk + msg).digest(114), "little") % L
    lhs = mul(4, mul(S, B + (1,)))
    rhs = mul(4, add(R, mul(k, A)))
    return lhs[0] * rhs[2] % p == rhs[0] * lhs[2] % p and lhs[1] * rhs[2] % p == rhs[1] * lhs[2] % p


def secret_to_public(sk):
    h = hashlib.shake_256(sk).digest(114)
    a = bytearray(h[:57])
    a[0] &= 0xFC
    a[55] |= 0x80
    a[56] = 0
    return encode(mul(int.from_bytes(a, "little"), B + (1,)))


def lst(b): return "[" + ",".join(str(v) for v in b) + "]"
def show(b): return "[" + ", ".join(str(v) for v in b) + "]"


def call(pk, sig, msg, ctx, want):
    return f">>> ed448_verify {lst(pk)} {lst(sig)} {lst(msg)} {lst(ctx)}\n" + ("true" if want else "false")


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    native = mode == "native"
    assert mul(L, B + (1,))[0] == 0
    out = []
    with open(os.path.join(VECTORS, "rfc8032_ed448.json")) as f:
        rfc = json.load(f)["tests"]
    rfc_calls = []
    for t in rfc:
        sk, pk, msg = bytes.fromhex(t["secret"]), bytes.fromhex(t["public"]), bytes.fromhex(t["msg"])
        ctx, sig = bytes.fromhex(t["context"]), bytes.fromhex(t["sig"])
        assert secret_to_public(sk) == pk, t["name"]
        assert verify(pk, sig, msg, ctx), t["name"]
        rfc_calls.append(call(pk, sig, msg, ctx, True))
        bad = bytearray(sig)
        bad[5] ^= 1
        assert not verify(pk, bytes(bad), msg, ctx)
        rfc_calls.append(call(pk, bytes(bad), msg, ctx, False))
    out += rfc_calls if native else rfc_calls[:4]
    with open(os.path.join(VECTORS, "ed448_test.json")) as f:
        wp = json.load(f)
    wcalls = []
    for g in wp["testGroups"]:
        pk = bytes.fromhex(g["publicKey"]["pk"])
        for t in g["tests"]:
            msg, sig = bytes.fromhex(t["msg"]), bytes.fromhex(t["sig"])
            got = verify(pk, sig, msg)
            assert got == (t["result"] == "valid"), (t["tcId"], got, t["result"])
            if len(sig) == 114 and len(pk) == 57:
                wcalls.append(call(pk, sig, msg, b"", got))
    out += wcalls if native else [c for c in wcalls if c.endswith("false")][:1]
    rng = random.Random(f"ed448-{mode}")
    ks = [1, 2, L - 1, L, L + 1] + [rng.randrange(2**448) for _ in range(8 if native else 1)]
    for k in ks if native else ks[:1] + ks[-1:]:
        out.append(f">>> ed448_mulb {lst(bytes(57))} {lst(k.to_bytes(56, 'little'))}\n"
                   f"()\nout = {show(encode(mul(k, B + (1,))))}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
