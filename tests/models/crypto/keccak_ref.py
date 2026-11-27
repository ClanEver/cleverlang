#!/usr/bin/env python3
"""Expected outputs for lib/crypto/keccak.clvr.

The FIPS 202 functions come from Python's hashlib (OpenSSL), the permutation from the
model below, which follows FIPS 202 §3.2 step by step (rotation offsets from the (t+1)(t+2)/2
recurrence, round constants from the LFSR) and is itself checked against hashlib here.
The digests of the empty message and of "abc" are also the NIST example values.

  python3 tests/models/crypto/keccak_ref.py expect     # tests/crypto/keccak.expect (every target)
  python3 tests/models/crypto/keccak_ref.py native     # tests/crypto/keccak.native.expect (C, wasm)
  python3 tests/models/crypto/keccak_ref.py write      # write both files
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
M64 = (1 << 64) - 1


def rol(x, n):
    return ((x << n) | (x >> (64 - n))) & M64 if n else x


def keccak_f(lanes):
    """FIPS 202 Keccak-p[1600, 24] on 25 lanes, lane (x, y) at index x + 5y."""
    a = [[lanes[x + 5 * y] for y in range(5)] for x in range(5)]
    r = 1
    for _ in range(24):
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        x, y, cur = 1, 0, a[1][0]
        for t in range(24):
            x, y = y, (2 * x + 3 * y) % 5
            cur, a[x][y] = a[x][y], rol(cur, (t + 1) * (t + 2) // 2 % 64)
        a = [[a[x][y] ^ (~a[(x + 1) % 5][y] & a[(x + 2) % 5][y]) & M64 for y in range(5)]
             for x in range(5)]
        for j in range(7):
            r = ((r << 1) ^ ((r >> 7) * 0x71)) % 256
            if r & 2:
                a[0][0] ^= 1 << ((1 << j) - 1)
    return [a[x][y] for y in range(5) for x in range(5)]


def model_shake128(msg, n):
    """SHAKE128 through the permutation model (to check the model against hashlib)."""
    rate = 168
    buf = bytearray(msg) + b"\x1f"
    buf += b"\x00" * (-len(buf) % rate)
    buf[-1] |= 0x80
    st = [0] * 25
    out = b""
    for off in range(0, len(buf), rate):
        for i in range(rate // 8):
            st[i] ^= int.from_bytes(buf[off + 8 * i:off + 8 * i + 8], "little")
        st = keccak_f(st)
    while len(out) < n:
        out += b"".join(v.to_bytes(8, "little") for v in st[:rate // 8])
        st = keccak_f(st)
    return out[:n]


def msg(n, salt=0):
    return bytes((i * 7 + 3 + salt * 31) & 0xFF for i in range(n))


def arr(b):
    return "[" + ",".join(str(x) for x in b) + "]"


def show(b):
    return "[" + ", ".join(str(x) for x in b) + "]"


class Calls:
    def __init__(self):
        self.lines = []

    def call(self, fn, args, results):
        self.lines.append(f">>> {fn} " + " ".join(args))
        self.lines.append("()")
        self.lines.extend(f"{name} = {val}" for name, val in results)

    def text(self):
        return "\n".join(self.lines) + "\n"


def absorbed(m, rate, ds=0x1F):
    """The sponge state after absorbing `m` with padding, before the next permutation."""
    buf = bytearray(m) + bytes([ds])
    buf += b"\x00" * (-len(buf) % rate)
    buf[-1] |= 0x80
    st = [0] * 25
    for off in range(0, len(buf), rate):
        if off:
            st = keccak_f(st)
        for i in range(rate // 8):
            st[i] ^= int.from_bytes(buf[off + 8 * i:off + 8 * i + 8], "little")
    return st


def expect():
    """Calls for every target."""
    c = Calls()
    # the permutation: the zero state, a second application, and a dense state
    z = [0] * 25
    p1 = keccak_f(z)
    assert p1[0] == 0xF1258F7940E1DDE7  # the well-known first lane of Keccak-f[1600](0)
    dense = [(0x0123456789ABCDEF * (i + 1) + (i << 56)) & M64 for i in range(25)]
    for st in (z, p1, dense):
        c.call("keccakF1600", [arr(st)], [("s", show(keccak_f(st)))])

    for n in (0, 3, 135, 136, 137, 271, 272, 1000):
        m = b"abc" if n == 3 else msg(n)
        c.call("sha3_256", [arr([0] * 32), arr(m)], [("out", show(hashlib.sha3_256(m).digest()))])
    for n in (0, 3, 71, 72, 73, 144, 500):
        m = b"abc" if n == 3 else msg(n, 1)
        c.call("sha3_512", [arr([0] * 64), arr(m)], [("out", show(hashlib.sha3_512(m).digest()))])
    for n, olen in ((0, 32), (3, 0), (3, 1), (34, 168), (167, 169), (168, 335), (169, 336), (400, 500)):
        m = msg(n, 2)
        c.call("shake128", [arr([7] * olen), arr(m)], [("out", show(hashlib.shake_128(m).digest(olen)))])
    for n, olen in ((0, 64), (33, 128), (33, 0), (135, 136), (136, 137), (137, 271), (300, 409)):
        m = msg(n, 3)
        c.call("shake256", [arr([7] * olen), arr(m)], [("out", show(hashlib.shake_256(m).digest(olen)))])

    # the block interface of ML-KEM: absorb once (from a dirty state), then one block per
    # call; the states between the calls come from the model, the bytes from hashlib
    dirty = [M64 - i for i in range(25)]
    for n in (0, 34, 168, 200):
        m = msg(n, 4)
        st = absorbed(m, 168)
        c.call("shake128Start", [arr(dirty), arr(m)], [("s", show(st))])
        want = hashlib.shake_128(m).digest(504)
        for k in range(3):
            st = keccak_f(st)
            c.call("shake128Block", [arr(keccak_f_inv_check(st)), arr([1] * 168)],
                   [("s", show(st)), ("out", show(want[168 * k:168 * k + 168]))])
    for n in (33, 136):
        m = msg(n, 5)
        st = absorbed(m, 136)
        c.call("shake256Start", [arr(dirty), arr(m)], [("s", show(st))])
        want = hashlib.shake_256(m).digest(272)
        for k in range(2):
            st = keccak_f(st)
            c.call("shake256Block", [arr(keccak_f_inv_check(st)), arr([1] * 136)],
                   [("s", show(st)), ("out", show(want[136 * k:136 * k + 136]))])
    # two states at once (keccakF1600x2): each state is the permutation of its own
    for s0, s1 in ((z, dense), (dense, p1), (p1, p1)):
        c.call("keccakF1600x2", [arr(s0), arr(s1)],
               [("s0", show(keccak_f(s0))), ("s1", show(keccak_f(s1)))])
    m0, m1 = msg(34, 6), msg(34, 7)
    st0, st1 = keccak_f(absorbed(m0, 168)), keccak_f(absorbed(m1, 168))
    c.call("shake128Block2", [arr(absorbed(m0, 168)), arr(absorbed(m1, 168)), arr([1] * 168),
                              arr([2] * 168)],
           [("s0", show(st0)), ("s1", show(st1)), ("out0", show(hashlib.shake_128(m0).digest(168))),
            ("out1", show(hashlib.shake_128(m1).digest(168)))])
    m0, m1 = msg(33, 8), msg(33, 9)
    st0, st1 = keccak_f(absorbed(m0, 136)), keccak_f(absorbed(m1, 136))
    c.call("shake256Block2", [arr(absorbed(m0, 136)), arr(absorbed(m1, 136)), arr([1] * 136),
                              arr([2] * 136)],
           [("s0", show(st0)), ("s1", show(st1)), ("out0", show(hashlib.shake_256(m0).digest(136))),
            ("out1", show(hashlib.shake_256(m1).digest(136)))])
    return c.text()


_PRE = {}


def keccak_f_inv_check(st):
    """The state that `keccak_f` maps to `st` (remembered, not inverted)."""
    return _PRE[tuple(st)]


_keccak_f = keccak_f


def keccak_f(lanes):  # noqa: F811  (remember preimages for the block calls)
    out = _keccak_f(lanes)
    _PRE[tuple(out)] = list(lanes)
    return out


def native():
    """Longer messages, on the compiled targets only."""
    c = Calls()
    for n in (4096, 10007):
        m = msg(n, 8)
        c.call("sha3_256", [arr([0] * 32), arr(m)], [("out", show(hashlib.sha3_256(m).digest()))])
        c.call("sha3_512", [arr([0] * 64), arr(m)], [("out", show(hashlib.sha3_512(m).digest()))])
    m = msg(2000, 9)
    c.call("shake128", [arr([0] * 1500), arr(m)], [("out", show(hashlib.shake_128(m).digest(1500)))])
    c.call("shake256", [arr([0] * 1500), arr(m)], [("out", show(hashlib.shake_256(m).digest(1500)))])
    return c.text()


def main(argv):
    for n, olen in ((0, 32), (34, 504), (168, 200), (500, 700)):
        assert model_shake128(msg(n), olen) == hashlib.shake_128(msg(n)).digest(olen), "model != hashlib"
    assert hashlib.sha3_256(b"").hexdigest() == \
        "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
    assert hashlib.sha3_256(b"abc").hexdigest() == \
        "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
    assert hashlib.sha3_512(b"abc").hexdigest().startswith("b751850b1a57168a5693cd924b6b096e")
    cmd = argv[0] if argv else "expect"
    if cmd == "expect":
        sys.stdout.write(expect())
    elif cmd == "native":
        sys.stdout.write(native())
    elif cmd == "write":
        open(os.path.join(CRYPTO, "keccak.expect"), "w").write(expect())
        open(os.path.join(CRYPTO, "keccak.native.expect"), "w").write(native())
    else:
        sys.exit(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
