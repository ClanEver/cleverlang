#!/usr/bin/env python3
"""Expected outputs for lib/crypto/mlkem768.clvr.

A textbook model of ML-KEM-768 (FIPS 203): polynomials are lists of integers mod q, the
NTT is the double loop of Algorithms 9 and 10 with zeta powers computed by `pow`, and every
rounding is exact rational arithmetic. Hashes come from Python's hashlib. It shares nothing
with the Clever source (no Shoup or Montgomery arithmetic, no tables).

The published vectors are the NIST ACVP ML-KEM-768 groups in
`vectors/mlkem768_acvp.json` (see tests/crypto/README.md): 25 key generations, 25
encapsulations, 10 decapsulations (valid and modified ciphertexts) and 10 + 10 key checks.
The script refuses to print anything unless the model reproduces every one of them.

  python3 tests/models/crypto/mlkem768_ref.py expect   # tests/crypto/mlkem768.expect (every target)
  python3 tests/models/crypto/mlkem768_ref.py native   # tests/crypto/mlkem768.native.expect (C, wasm)
  python3 tests/models/crypto/mlkem768_ref.py write    # write both files
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
Q, N, K, ETA1, ETA2, DU, DV = 3329, 256, 3, 2, 2, 10, 4
ZETA = 17


def brv7(i):
    return int(f"{i:07b}"[::-1], 2)


def H(b): return hashlib.sha3_256(b).digest()
def J(b): return hashlib.shake_256(b).digest(32)
def PRF(eta, s, b): return hashlib.shake_256(s + bytes([b])).digest(64 * eta)


def G(b):
    d = hashlib.sha3_512(b).digest()
    return d[:32], d[32:]


def bits(b):
    return [(byte >> j) & 1 for byte in b for j in range(8)]


def unbits(bs):
    return bytes(sum(bs[8 * i + j] << j for j in range(8)) for i in range(len(bs) // 8))


def byte_encode(d, f):
    return unbits([(a >> j) & 1 for a in f for j in range(d)])


def byte_decode(d, b):
    bs = bits(b)
    m = Q if d == 12 else 1 << d
    return [sum(bs[i * d + j] << j for j in range(d)) % m for i in range(N)]


def compress(d, x):
    return ((x << (d + 1)) + Q) // (2 * Q) % (1 << d)      # round(2^d x / q), halves up


def decompress(d, y):
    return (2 * y * Q + (1 << d)) >> (d + 1)               # round(q y / 2^d), halves up


def sample_ntt(seed):
    xof = hashlib.shake_128(seed).digest(168 * 40)
    a, i = [], 0
    while len(a) < N:
        b0, b1, b2 = xof[i], xof[i + 1], xof[i + 2]
        d1, d2 = b0 + 256 * (b1 % 16), b1 // 16 + 16 * b2
        if d1 < Q:
            a.append(d1)
        if d2 < Q and len(a) < N:
            a.append(d2)
        i += 3
    return a


def sample_cbd(eta, b):
    bs = bits(b)
    return [(sum(bs[2 * i * eta + j] for j in range(eta))
             - sum(bs[2 * i * eta + eta + j] for j in range(eta))) % Q for i in range(N)]


def ntt(f):
    f = list(f)
    i, ln = 1, 128
    while ln >= 2:
        for start in range(0, N, 2 * ln):
            z = pow(ZETA, brv7(i), Q)
            i += 1
            for j in range(start, start + ln):
                t = z * f[j + ln] % Q
                f[j + ln] = (f[j] - t) % Q
                f[j] = (f[j] + t) % Q
        ln //= 2
    return f


def ntt_inv(f):
    f = list(f)
    i, ln = 127, 2
    while ln <= 128:
        for start in range(0, N, 2 * ln):
            z = pow(ZETA, brv7(i), Q)
            i -= 1
            for j in range(start, start + ln):
                t = f[j]
                f[j] = (t + f[j + ln]) % Q
                f[j + ln] = z * (f[j + ln] - t) % Q
        ln *= 2
    return [x * 3303 % Q for x in f]


def multiply_ntts(f, g):
    h = [0] * N
    for i in range(128):
        gamma = pow(ZETA, 2 * brv7(i) + 1, Q)
        a0, a1, b0, b1 = f[2 * i], f[2 * i + 1], g[2 * i], g[2 * i + 1]
        h[2 * i] = (a0 * b0 + a1 * b1 * gamma) % Q
        h[2 * i + 1] = (a0 * b1 + a1 * b0) % Q
    return h


def padd(a, b): return [(x + y) % Q for x, y in zip(a, b)]
def psub(a, b): return [(x - y) % Q for x, y in zip(a, b)]


def matrix(rho):
    return [[sample_ntt(rho + bytes([j, i])) for j in range(K)] for i in range(K)]


def dot(us, vs):
    acc = [0] * N
    for u, v in zip(us, vs):
        acc = padd(acc, multiply_ntts(u, v))
    return acc


def kpke_keygen(d):
    rho, sigma = G(d + bytes([K]))
    a = matrix(rho)
    s = [sample_cbd(ETA1, PRF(ETA1, sigma, n)) for n in range(K)]
    e = [sample_cbd(ETA1, PRF(ETA1, sigma, K + n)) for n in range(K)]
    sh, eh = [ntt(p) for p in s], [ntt(p) for p in e]
    th = [padd(dot(a[i], sh), eh[i]) for i in range(K)]
    ek = b"".join(byte_encode(12, p) for p in th) + rho
    return ek, b"".join(byte_encode(12, p) for p in sh)


def kpke_encrypt(ek, m, r):
    th = [byte_decode(12, ek[384 * i:384 * i + 384]) for i in range(K)]
    rho = ek[384 * K:]
    a = matrix(rho)
    y = [sample_cbd(ETA1, PRF(ETA1, r, n)) for n in range(K)]
    e1 = [sample_cbd(ETA2, PRF(ETA2, r, K + n)) for n in range(K)]
    e2 = sample_cbd(ETA2, PRF(ETA2, r, 2 * K))
    yh = [ntt(p) for p in y]
    u = [padd(ntt_inv(dot([a[j][i] for j in range(K)], yh)), e1[i]) for i in range(K)]
    mu = [decompress(1, b) for b in byte_decode(1, m)]
    v = padd(padd(ntt_inv(dot(th, yh)), e2), mu)
    c1 = b"".join(byte_encode(DU, [compress(DU, x) for x in p]) for p in u)
    return c1 + byte_encode(DV, [compress(DV, x) for x in v])


def kpke_decrypt(dk, c):
    u = [[decompress(DU, x) for x in byte_decode(DU, c[320 * i:320 * i + 320])] for i in range(K)]
    v = [decompress(DV, x) for x in byte_decode(DV, c[320 * K:])]
    sh = [byte_decode(12, dk[384 * i:384 * i + 384]) for i in range(K)]
    w = psub(v, ntt_inv(dot(sh, [ntt(p) for p in u])))
    return byte_encode(1, [compress(1, x) for x in w])


def keygen(d, z):
    ek, dkp = kpke_keygen(d)
    return ek, dkp + ek + H(ek) + z


def encaps(ek, m):
    k, r = G(m + H(ek))
    return kpke_encrypt(ek, m, r), k


def decaps(dk, c):
    dkp, ek, h, z = dk[:1152], dk[1152:2336], dk[2336:2368], dk[2368:]
    m = kpke_decrypt(dkp, c)
    k, r = G(m + h)
    return k if kpke_encrypt(ek, m, r) == c else J(z + c)


def check_ek(ek):
    return all(byte_encode(12, byte_decode(12, ek[384 * i:384 * i + 384])) == ek[384 * i:384 * i + 384]
               for i in range(K))


def check_dk(dk):
    return H(dk[1152:2336]) == dk[2336:2368]


# ---- vectors ----

def load():
    d = json.load(open(os.path.join(VECTORS, "mlkem768_acvp.json")))
    return {g["function"]: g["tests"] for g in d["groups"]}


def verify(v):
    """The model must reproduce every ACVP vector."""
    hx = bytes.fromhex
    for t in v["keyGen"]:
        ek, dk = keygen(hx(t["d"]), hx(t["z"]))
        assert ek == hx(t["ek"]) and dk == hx(t["dk"]), f"keyGen tcId {t['tcId']}"
    for t in v["encapsulation"]:
        c, k = encaps(hx(t["ek"]), hx(t["m"]))
        assert c == hx(t["c"]) and k == hx(t["k"]), f"encapsulation tcId {t['tcId']}"
    for t in v["decapsulation"]:
        assert decaps(hx(t["dk"]), hx(t["c"])) == hx(t["k"]), f"decapsulation tcId {t['tcId']}"
    for t in v["encapsulationKeyCheck"]:
        assert check_ek(hx(t["ek"])) == t["testPassed"], f"ek check tcId {t['tcId']}"
    for t in v["decapsulationKeyCheck"]:
        assert check_dk(hx(t["dk"])) == t["testPassed"], f"dk check tcId {t['tcId']}"


def arr(b): return "[" + ",".join(str(x) for x in b) + "]"
def show(b): return "[" + ", ".join(str(x) for x in b) + "]"


class Calls:
    def __init__(self):
        self.lines = []

    def unit(self, fn, args, results):
        self.lines.append(f">>> {fn} " + " ".join(args))
        self.lines.append("()")
        self.lines.extend(f"{name} = {show(val)}" for name, val in results)

    def value(self, fn, args, val):
        self.lines.append(f">>> {fn} " + " ".join(args))
        self.lines.append(val)

    def keygen(self, d, z, ek, dk):
        self.unit("mlkem768Keygen", [arr([0] * 1184), arr([0] * 2400), arr(d), arr(z)],
                  [("ek", ek), ("dk", dk)])

    def encaps(self, ek, m, c, k):
        self.unit("mlkem768Encaps", [arr([0] * 1088), arr([0] * 32), arr(ek), arr(m)],
                  [("ct", c), ("ss", k)])

    def decaps(self, dk, c, k):
        self.unit("mlkem768Decaps", [arr([0] * 32), arr(dk), arr(c)], [("ss", k)])

    def text(self):
        return "\n".join(self.lines) + "\n"


def acvp_calls(v, pick):
    hx = bytes.fromhex
    c = Calls()
    for t in pick(v["keyGen"]):
        c.keygen(hx(t["d"]), hx(t["z"]), hx(t["ek"]), hx(t["dk"]))
    for t in pick(v["encapsulation"]):
        c.encaps(hx(t["ek"]), hx(t["m"]), hx(t["c"]), hx(t["k"]))
    for t in pick(v["decapsulation"]):
        c.decaps(hx(t["dk"]), hx(t["c"]), hx(t["k"]))
    for t in pick(v["encapsulationKeyCheck"]):
        c.value("mlkem768CheckEk", [arr(hx(t["ek"]))], "true" if t["testPassed"] else "false")
    for t in pick(v["decapsulationKeyCheck"]):
        c.value("mlkem768CheckDk", [arr(hx(t["dk"]))], "true" if t["testPassed"] else "false")
    return c


def expect(v):
    """One vector of each kind on every target (the interpreter and the Lean model are slow):
    for decapsulation and the key checks the first accepted and the first rejected one."""
    def pick(tests):
        if "testPassed" in tests[0]:
            return [next(t for t in tests if t["testPassed"]), next(t for t in tests if not t["testPassed"])]
        return tests[:1]
    return acvp_calls(v, pick).text()


def native(v):
    """Every ACVP vector, then round trips from the model with edge-case seeds: all-zero
    and all-ones randomness, and a ciphertext with one flipped bit (implicit rejection)."""
    c = acvp_calls(v, lambda tests: tests)
    for d, z, m in ((bytes(32), bytes(32), bytes(32)),
                    (b"\xff" * 32, b"\xff" * 32, b"\xff" * 32),
                    (bytes(range(32)), bytes(range(32, 64)), bytes(range(64, 96)))):
        ek, dk = keygen(d, z)
        ct, k = encaps(ek, m)
        assert decaps(dk, ct) == k
        c.keygen(d, z, ek, dk)
        c.encaps(ek, m, ct, k)
        c.decaps(dk, ct, k)
        for pos in (0, 500, 1087):
            bad = bytearray(ct)
            bad[pos] ^= 1 << (pos % 8)
            kb = decaps(dk, bytes(bad))
            assert kb != k
            c.decaps(dk, bytes(bad), kb)
    return c.text()


def main(argv):
    v = load()
    verify(v)
    cmd = argv[0] if argv else "expect"
    if cmd == "expect":
        sys.stdout.write(expect(v))
    elif cmd == "native":
        sys.stdout.write(native(v))
    elif cmd == "write":
        open(os.path.join(CRYPTO, "mlkem768.expect"), "w").write(expect(v))
        open(os.path.join(CRYPTO, "mlkem768.native.expect"), "w").write(native(v))
    else:
        sys.exit(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
