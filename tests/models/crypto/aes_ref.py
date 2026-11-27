#!/usr/bin/env python3
"""Expected outputs for lib/crypto/aes.clvr (AES-128, FIPS 197, and its counter mode).

  python3 tests/models/crypto/aes_ref.py expect   # tests/crypto/aes.expect (every target)
  python3 tests/models/crypto/aes_ref.py native   # tests/crypto/aes.native.expect (C and wasm)
  python3 tests/models/crypto/aes_ref.py write    # write both files

The model is tests/models/crypto/aes_model.py, written from FIPS 197 and checked, when it
loads, against FIPS 197 appendices B and C and SP 800-38A appendix F.1 and F.5. The counter
mode here has the 32-bit counter of SP 800-38D §6.2; on the F.5.1 vector it equals the
128-bit one (asserted). The lengths cover the padded tail of one to four and of five to eight
blocks and the 128-byte bulk loop, and counters that wrap past 2^32 - 1 in each of them.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import aes_model as aes  # noqa: E402

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
assert aes.ctr32(aes.SP_KEYS[0], aes.SP_CTR, aes.SP_PT) == aes.SP_CTR_CT[0]


def lst(b):
    return "[" + ",".join(map(str, b)) + "]"


def arr(b):
    return "[" + ", ".join(map(str, b)) + "]"


def rk_of(key):
    return bytes(sum(aes.key_expansion(list(key)), []))


def dk_of(key):
    ks = aes.key_expansion(list(key))
    return bytes(sum([ks[0]] + [aes.inv_mix_columns(k) for k in ks[1:10]] + [ks[10]], []))


def expand(key):
    return [f">>> aes128_expand {lst(bytes(176))} {lst(key)}", f"()\nrk = {arr(rk_of(key))}"]


def expand_dec(key):
    return [f">>> aes128_expand_dec {lst(bytes(176))} {lst(rk_of(key))}", f"()\ndk = {arr(dk_of(key))}"]


def encrypt(key, pt):
    return [f">>> aes128_encrypt {lst(bytes(16))} {lst(rk_of(key))} {lst(pt)}",
            f"()\nout = {arr(aes.encrypt(key, pt))}"]


def decrypt(key, ct):
    return [f">>> aes128_decrypt {lst(bytes(16))} {lst(dk_of(key))} {lst(ct)}",
            f"()\nout = {arr(aes.decrypt(key, ct))}"]


def ctr32(key, ctr, data):
    return [f">>> aes128_ctr32 {lst(bytes(len(data)))} {lst(data)} {lst(rk_of(key))} {lst(ctr)}",
            f"()\nout = {arr(aes.ctr32(key, ctr, data))}"]


def rbytes(rnd, n):
    return bytes(rnd.getrandbits(8) for _ in range(n))


def expect_lines():
    rnd = random.Random(197)
    out = []
    kats = [x for x in aes.FIPS197 if len(x[0]) == 16]
    sp = aes.SP_KEYS[0]
    for key in [k for k, _, _ in kats] + [sp, bytes(16), b"\xff" * 16, rbytes(rnd, 16)]:
        out += expand(key) + expand_dec(key)
    for key, pt, ct in kats + [(sp, p, c) for p, c in zip(aes.blocks(aes.SP_PT), aes.blocks(aes.SP_ECB_CT[0]))]:
        assert aes.encrypt(key, pt) == ct
        out += encrypt(key, pt) + decrypt(key, ct)
    out += ctr32(sp, aes.SP_CTR, aes.SP_PT)                             # SP 800-38A F.5.1
    out += ctr32(sp, aes.SP_CTR, aes.SP_CTR_CT[0])                      # F.5.2
    for n in (0, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 200, 300):
        out += ctr32(rbytes(rnd, 16), rbytes(rnd, 16), rbytes(rnd, n))
    # the counter wraps within the tail, within a bulk chunk and between two
    for n, c in ((40, 0xFFFFFFFF), (100, 0xFFFFFFFD), (256, 0xFFFFFFFC), (256, 0xFFFFFFF8)):
        out += ctr32(rbytes(rnd, 16), rbytes(rnd, 12) + c.to_bytes(4, "big"), rbytes(rnd, n))
    # the contract: the output is as long as the input
    out += [f">>> aes128_ctr32 {lst(bytes(4))} {lst(bytes(5))} {lst(bytes(176))} {lst(bytes(16))}",
            "trap: precondition failed"]
    return out


def native_lines():
    rnd = random.Random(38)
    out = []
    for n in list(range(0, 145)) + [128 * k + d for k in (2, 5, 16) for d in (-1, 0, 1, 64, 65)]:
        out += ctr32(rbytes(rnd, 16), rbytes(rnd, 16), rbytes(rnd, n))
    for _ in range(60):
        key, b = rbytes(rnd, 16), rbytes(rnd, 16)
        out += expand(key) + encrypt(key, b) + decrypt(key, b)
    return out


def main(argv):
    mode = argv[0] if argv else ""
    if mode == "expect":
        print("\n".join(expect_lines()))
    elif mode == "native":
        print("\n".join(native_lines()))
    elif mode == "write":
        for suffix, lines in ((".expect", expect_lines()), (".native.expect", native_lines())):
            path = os.path.join(CRYPTO, "aes" + suffix)
            open(path, "w").write("\n".join(lines) + "\n")
            print(f"wrote {os.path.relpath(path, ROOT)} ({sum(x.startswith('>>>') for x in lines)} calls)")
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
