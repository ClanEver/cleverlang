#!/usr/bin/env python3
"""Expected outputs for lib/crypto/chacha20poly1305.clvr (ChaCha20-Poly1305, RFC 8439).

  python3 tests/models/crypto/chacha20poly1305_ref.py expect   # tests/crypto/chacha20poly1305.expect
  python3 tests/models/crypto/chacha20poly1305_ref.py native   # tests/crypto/chacha20poly1305.native.expect
  python3 tests/models/crypto/chacha20poly1305_ref.py write    # write both files

The model is RFC 8439's pseudocode (§2.1-§2.8), written out below; it must reproduce the
RFC's published values before anything is printed: the block function (§2.3.2), the
encryption example (§2.4.2), Poly1305 (§2.5.2), the one-time key (§2.6.2), the AEAD example
(§2.8.2) and the AEAD vector of Appendix A.5 (seal direction). Nothing here comes from
Clever.

The lengths cover every path of the implementation: two scalar blocks (at most 64 bytes),
the first 192 bytes, the 576-byte bulk chunks with Poly1305 interleaved, the 256-byte
middle chunks and the tail, at each boundary and one off.
"""
import os
import random
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
M32 = 0xFFFFFFFF
PRE = "precondition failed"


def rotl(x, k):
    return ((x << k) | (x >> (32 - k))) & M32


def qr(s, a, b, c, d):
    """§2.1, the quarter round on state indices."""
    s[a] = (s[a] + s[b]) & M32; s[d] = rotl(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32; s[b] = rotl(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b]) & M32; s[d] = rotl(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32; s[b] = rotl(s[b] ^ s[c], 7)


def block(key, ctr, nonce):
    """§2.3, the ChaCha20 block function."""
    st = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574] + list(struct.unpack("<8I", key)) \
        + [ctr & M32] + list(struct.unpack("<3I", nonce))
    w = st[:]
    for _ in range(10):
        qr(w, 0, 4, 8, 12); qr(w, 1, 5, 9, 13); qr(w, 2, 6, 10, 14); qr(w, 3, 7, 11, 15)
        qr(w, 0, 5, 10, 15); qr(w, 1, 6, 11, 12); qr(w, 2, 7, 8, 13); qr(w, 3, 4, 9, 14)
    return struct.pack("<16I", *[(a + b) & M32 for a, b in zip(w, st)])


def chacha20(key, ctr, nonce, m):
    """§2.4, encryption."""
    out = bytearray()
    for i in range(0, len(m), 64):
        ks = block(key, ctr + i // 64, nonce)
        out += bytes(x ^ y for x, y in zip(m[i:i + 64], ks))
    return bytes(out)


def poly1305(key, msg):
    """§2.5."""
    r = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    s = int.from_bytes(key[16:], "little")
    p = (1 << 130) - 5
    a = 0
    for i in range(0, len(msg), 16):
        a = (a + int.from_bytes(msg[i:i + 16] + b"\x01", "little")) * r % p
    return ((a + s) % (1 << 128)).to_bytes(16, "little")


def pad16(b):
    return b + bytes(-len(b) % 16)


def seal(key, nonce, aad, pt):
    """§2.8, AEAD_CHACHA20_POLY1305 encryption: (ciphertext, tag)."""
    otk = block(key, 0, nonce)[:32]                       # §2.6
    ct = chacha20(key, 1, nonce, pt)
    mac = pad16(aad) + pad16(ct) + struct.pack("<QQ", len(aad), len(ct))
    return ct, poly1305(otk, mac)


def h(s):
    return bytes.fromhex("".join(s.split()))


SUNSCREEN = (b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip "
             b"for the future, sunscreen would be it.")
KEY_SEQ = bytes(range(32))


def check_published():
    # §2.3.2
    assert block(KEY_SEQ, 1, h("000000090000004a00000000")) == h(
        "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e"
        "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e"), "RFC 8439 2.3.2"
    # §2.4.2
    assert chacha20(KEY_SEQ, 1, h("000000000000004a00000000"), SUNSCREEN)[:16] == h(
        "6e2e359a2568f98041ba0728dd0d6981"), "RFC 8439 2.4.2"
    # §2.5.2
    assert poly1305(h("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b"),
                    b"Cryptographic Forum Research Group") == h(
        "a8061dc1305136c6c22b8baf0c0127a9"), "RFC 8439 2.5.2"
    # §2.6.2
    assert block(h("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"), 0,
                 h("000000000001020304050607"))[:32] == h(
        "8ad5a08b905f81cc815040274ab29471a833b637e3fd0da508dbb8e2fdd1a646"), "RFC 8439 2.6.2"
    # §2.8.2
    ct, tag = seal(h("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"),
                   h("070000004041424344454647"), h("50515253c0c1c2c3c4c5c6c7"), SUNSCREEN)
    assert ct[:16] == h("d31a8d34648e60db7b86afbc53ef7ec2") and ct[-2:] == h("6116"), "RFC 8439 2.8.2"
    assert tag == h("1ae10b594f09e26a7e902ecbd0600691"), "RFC 8439 2.8.2 tag"
    # Appendix A.5 (the decryption vector, run in the seal direction)
    ct, tag = seal(A5_KEY, A5_NONCE, A5_AAD, A5_PT)
    assert len(ct) == 265 and ct[:16] == h("64a0861575861af460f062c79be643bd"), "RFC 8439 A.5"
    assert tag == h("eead9d67890cbb22392336fea1851f38"), "RFC 8439 A.5 tag"


A5_KEY = h("1c9240a5eb55d38af333888604f6b5f0473917c1402b80099dca5cbc207075c0")
A5_NONCE = h("000000000102030405060708")
A5_AAD = h("f33388860000000000004e91")
A5_PT = (b"Internet-Drafts are draft documents valid for a maximum of six months and may be "
         b"updated, replaced, or obsoleted by other documents at any time. It is inappropriate "
         b"to use Internet-Drafts as reference material or to cite them other than as "
         b"\x2f\xe2\x80\x9cwork in progress.\x2f\xe2\x80\x9d")


def lst(b):
    return "[" + ",".join(map(str, b)) + "]"


def arr(b):
    return "[" + ", ".join(map(str, b)) + "]"


def call(key, nonce, aad, pt):
    ct, tag = seal(key, nonce, aad, pt)
    return [f">>> chacha20poly1305_seal {lst(bytes(len(pt)))} {lst(bytes(16))} {lst(key)} "
            f"{lst(nonce)} {lst(aad)} {lst(pt)}",
            f"()\nct = {arr(ct)}\ntag = {arr(tag)}"]


def rand_case(rnd, n, alen):
    key = bytes(rnd.randrange(256) for _ in range(32))
    nonce = bytes(rnd.randrange(256) for _ in range(12))
    aad = bytes(rnd.randrange(256) for _ in range(alen))
    pt = bytes(rnd.randrange(256) for _ in range(n))
    return key, nonce, aad, pt


def expect_lines():
    check_published()
    rnd = random.Random(8439)
    out = []
    out += call(h("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"),
                h("070000004041424344454647"), h("50515253c0c1c2c3c4c5c6c7"), SUNSCREEN)
    out += call(A5_KEY, A5_NONCE, A5_AAD, A5_PT)
    # the two-block path, the 192-byte head, a 256-byte middle chunk and the tail
    for n, alen in ((0, 0), (0, 13), (1, 0), (15, 1), (16, 16), (63, 17), (64, 12),
                    (65, 0), (191, 3), (192, 0), (193, 5), (448, 0), (449, 33)):
        out += call(*rand_case(rnd, n, alen))
    # one 576-byte bulk chunk (Poly1305 interleaved), then the remainder classes
    for n in (768, 769, 1024, 1345):
        out += call(*rand_case(rnd, n, 12))
    # the contract: the ciphertext buffer is as long as the plaintext
    key, nonce, aad, pt = rand_case(rnd, 5, 0)
    out += [f">>> chacha20poly1305_seal {lst(bytes(4))} {lst(bytes(16))} {lst(key)} "
            f"{lst(nonce)} {lst(aad)} {lst(pt)}", "trap: " + PRE]
    return out


def native_lines():
    check_published()
    rnd = random.Random(84390)
    out = []
    lens = [192 + 576 * k + d for k in (1, 2, 3)
            for d in (0, 1, 15, 16, 255, 256, 257, 511, 512, 513, 575)]
    lens += [rnd.randrange(64, 3000) for _ in range(12)]
    for n in lens:
        out += call(*rand_case(rnd, n, rnd.randrange(0, 40)))
    # all-ones key and plaintext (carries in Poly1305 and the counter words)
    out += call(b"\xff" * 32, b"\xff" * 12, b"\xff" * 17, b"\xff" * 2000)
    return out


def main(argv):
    mode = argv[0] if argv else ""
    if mode == "expect":
        print("\n".join(expect_lines()))
    elif mode == "native":
        print("\n".join(native_lines()))
    elif mode == "write":
        for suffix, lines in ((".expect", expect_lines()), (".native.expect", native_lines())):
            path = os.path.join(CRYPTO, "chacha20poly1305" + suffix)
            open(path, "w").write("\n".join(lines) + "\n")
            print(f"wrote {os.path.relpath(path, ROOT)} "
                  f"({len([l for l in lines if l.startswith('>>>')])} calls)")
    else:
        print(f"usage: {sys.argv[0]} expect|native|write", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
