#!/usr/bin/env python3
"""Expected outputs for lib/crypto/blake2s.clvr (BLAKE2s-256, RFC 7693, with personalization).

  python3 tests/models/crypto/blake2s_ref.py expect     # tests/crypto/blake2s.expect (every target)
  python3 tests/models/crypto/blake2s_ref.py native     # tests/crypto/blake2s.native.expect (C, wasm)
  python3 tests/models/crypto/blake2s_ref.py write      # write both files

The model is RFC 7693's pseudocode (§3) for BLAKE2s (§2.1: w = 32, r = 10, rotations 16,
12, 8, 7, bb = 64 bytes), with the parameter block of the BLAKE2 specification
(https://www.blake2.net/blake2.pdf: the personalization is bytes 24..31 of the 32-byte
block, XORed into h[6] and h[7]). It must reproduce RFC 7693's published values (Appendix
B, BLAKE2s-256 of "abc"; Appendix E, the self-test's 32-byte hash of 48 keyed and unkeyed
digests) and agree with Python's hashlib.blake2s on every call before anything is printed.
Nothing here comes from Clever.

`blake2sPersonal256(msg, personal)` requires an eight-byte personalization (`requires
personal.len == 8u64`); other lengths trap with a failed precondition (hashlib would
zero-pad a shorter one, so those calls are not cross-checked there). The native file adds
every message length from 0 to 193 bytes (three blocks and one byte) and messages of
2,047 and 8,192 bytes.
"""
import hashlib
import os
import random
import sys

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
M32 = (1 << 32) - 1

# RFC 7693 §2.6 and §2.7
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]

# RFC 7693 Appendix B: BLAKE2s-256("abc")
ABC_256 = "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"
# RFC 7693 Appendix E: blake2s_res, the hash of the self-test's digests
SELFTEST = "6a411f08ce25adcdfb02aba641451cec53c598b24f4fc787fbdc88797f4c1dfe"
PRE = "precondition failed"


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M32


def g(v, a, b, c, d, x, y):
    v[a] = (v[a] + v[b] + x) & M32
    v[d] = rotr(v[d] ^ v[a], 16)
    v[c] = (v[c] + v[d]) & M32
    v[b] = rotr(v[b] ^ v[c], 12)
    v[a] = (v[a] + v[b] + y) & M32
    v[d] = rotr(v[d] ^ v[a], 8)
    v[c] = (v[c] + v[d]) & M32
    v[b] = rotr(v[b] ^ v[c], 7)


def f(h, m, t, last):
    v = h[:] + IV[:]
    v[12] ^= t & M32
    v[13] ^= t >> 32
    if last:
        v[14] ^= M32
    for i in range(10):
        s = SIGMA[i]
        g(v, 0, 4, 8, 12, m[s[0]], m[s[1]])
        g(v, 1, 5, 9, 13, m[s[2]], m[s[3]])
        g(v, 2, 6, 10, 14, m[s[4]], m[s[5]])
        g(v, 3, 7, 11, 15, m[s[6]], m[s[7]])
        g(v, 0, 5, 10, 15, m[s[8]], m[s[9]])
        g(v, 1, 6, 11, 12, m[s[10]], m[s[11]])
        g(v, 2, 7, 8, 13, m[s[12]], m[s[13]])
        g(v, 3, 4, 9, 14, m[s[14]], m[s[15]])
    return [h[i] ^ v[i] ^ v[i + 8] for i in range(8)]


def blake2s(msg, nn, key=b"", personal=bytes(8)):
    """RFC 7693 §3.3, BLAKE2s(d[0..dd-1], ll, kk, nn), with the personalization words."""
    assert len(personal) == 8
    kk, ll = len(key), len(msg)
    h = IV[:]
    h[0] ^= 0x01010000 ^ (kk << 8) ^ nn
    h[6] ^= int.from_bytes(personal[0:4], "little")
    h[7] ^= int.from_bytes(personal[4:8], "little")
    blocks = []
    if kk > 0:
        blocks.append(key + bytes(64 - kk))
    blocks += [msg[i:i + 64] for i in range(0, ll, 64)]
    if not blocks:
        blocks = [b""]
    blocks = [b + bytes(64 - len(b)) for b in blocks]
    dd = len(blocks)
    for i in range(dd - 1):
        h = f(h, [int.from_bytes(blocks[i][4 * j:4 * j + 4], "little") for j in range(16)],
              (i + 1) * 64, False)
    t = ll + 64 if kk > 0 else ll
    h = f(h, [int.from_bytes(blocks[-1][4 * j:4 * j + 4], "little") for j in range(16)], t, True)
    return b"".join(x.to_bytes(4, "little") for x in h)[:nn]


def checked(msg, nn=32, key=b"", personal=bytes(8)):
    """The model, cross-checked with hashlib."""
    d = blake2s(msg, nn, key, personal)
    assert d == hashlib.blake2s(msg, digest_size=nn, key=key, person=personal).digest(), \
        (len(msg), nn, len(key), personal)
    return d


def seq(n, seed):
    """RFC 7693 Appendix E, selftest_seq."""
    a, b, out = (0xDEAD4BAD * seed) & 0xFFFFFFFF, 1, bytearray()
    for _ in range(n):
        t = (a + b) & 0xFFFFFFFF
        a, b = b, t
        out.append((t >> 24) & 0xFF)
    return bytes(out)


def selftest():
    acc = b""
    for outlen in (16, 20, 28, 32):
        for inlen in (0, 3, 64, 65, 255, 1024):
            m = seq(inlen, inlen)
            acc += checked(m, outlen)
            acc += checked(m, outlen, seq(outlen, outlen))
    return checked(acc, 32)


def check_published():
    assert blake2s(b"abc", 32).hex() == ABC_256, "RFC 7693 Appendix B"
    assert selftest().hex() == SELFTEST, "RFC 7693 Appendix E"


def lst(b):
    return "[" + ",".join(map(str, b)) + "]"


def arr(b):
    return "[" + ", ".join(map(str, b)) + "]"


# Eight-byte personalizations: all zero, ASCII strings of Zcash's BLAKE2s-256 uses, all
# ones, and one seeded random value (added below).
PERSONALS = [bytes(8), b"Zcashivk", b"Zcash_gd", b"Zcash_nf", b"\xff" * 8]


def expect_lines():
    check_published()
    rnd = random.Random(7693_2)
    out = []

    def call(msg, personal):
        out.append(f">>> blake2sPersonal256 {lst(msg)} {lst(personal)}")
        out.append(arr(checked(msg, personal=personal)) if len(personal) == 8 else "trap: " + PRE)

    def rand(n):
        return bytes(rnd.randrange(256) for _ in range(n))

    zero = bytes(8)
    # the first eight calls also run in the Lean model (difftest LEAN_LIB_CALLS)
    call(b"abc", zero)
    call(b"", zero)
    call(rand(1), b"Zcashivk")
    call(b"", b"\xff" * 8)
    call(b"abc", bytes(7))
    call(rand(64), b"Zcash_gd")
    call(rand(65), zero)
    call(b"\xff" * 63, b"Zcash_nf")
    personals = PERSONALS + [rand(8)]
    for n in (0, 1, 3, 55, 56, 63, 64, 65, 127, 128, 129, 192, 255, 256, 257):
        msg = rand(n)
        for p in personals:
            call(msg, p)
    call(bytes(64), zero)
    call(bytes(128), b"\xff" * 8)
    call(b"\xff" * 129, zero)
    for n in (511, 512, 513, 1000, 1024, 2048, 4096):
        msg = rand(n)
        call(msg, zero)
        call(msg, rnd.choice(personals[1:]))
    call(seq(1024, 1024), zero)
    # the contract: a personalization of exactly eight bytes
    for n in (0, 1, 7, 9, 16, 32):
        call(b"abc", rand(n))
    call(b"", bytes(9))
    return out


def native_lines():
    check_published()
    rnd = random.Random(7693_3)
    out = []

    def call(msg, personal):
        out.append(f">>> blake2sPersonal256 {lst(msg)} {lst(personal)}")
        out.append(arr(checked(msg, personal=personal)))

    personals = PERSONALS + [bytes(rnd.randrange(256) for _ in range(8))]
    for n in range(194):
        call(bytes(rnd.randrange(256) for _ in range(n)), personals[n % len(personals)])
    for n in (2047, 8192):
        call(bytes(rnd.randrange(256) for _ in range(n)), personals[n % len(personals)])
    return out


def main(argv):
    mode = argv[0] if argv else ""
    if mode == "expect":
        print("\n".join(expect_lines()))
    elif mode == "native":
        print("\n".join(native_lines()))
    elif mode == "write":
        for suffix, lines in ((".expect", expect_lines()), (".native.expect", native_lines())):
            path = os.path.join(CRYPTO, "blake2s" + suffix)
            open(path, "w").write("\n".join(lines) + "\n")
            print(f"wrote {os.path.relpath(path, ROOT)} "
                  f"({len([l for l in lines if l.startswith('>>>')])} calls)")
    else:
        print(f"usage: {sys.argv[0]} expect|native|write", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
