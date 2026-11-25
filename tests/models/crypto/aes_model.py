"""Model of AES (FIPS 197) for tests/hw/check.py, tests/models/expects/vector.py and
aes_ref.py: byte arithmetic in GF(2^8), the S-box from its definition (§5.1.1: the inverse,
then the affine map), no tables from anywhere. `self_check` compares it with the published
vectors below and runs when the module loads.

A block is 16 bytes; byte i is the state's row i mod 4, column i div 4 (§3.4).
"""


def xtime(a):
    return ((a << 1) ^ (0x11B if a & 0x80 else 0)) & 0xFF


def gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = xtime(a), b >> 1
    return r


def _sbox(x):
    inv = next((y for y in range(256) if gmul(x, y) == 1), 0)
    r = 0x63
    for k in range(5):
        r ^= ((inv << k) | (inv >> (8 - k))) & 0xFF
    return r


SBOX = [_sbox(x) for x in range(256)]
INV_SBOX = [SBOX.index(x) for x in range(256)]


def shift_rows(s):
    return [s[(i + 4 * (i % 4)) % 16] for i in range(16)]


def inv_shift_rows(s):
    return [s[(i - 4 * (i % 4)) % 16] for i in range(16)]


def _circulant(s, row):
    return [gmul(s[4 * c], row[-r % 4]) ^ gmul(s[4 * c + 1], row[(1 - r) % 4]) ^
            gmul(s[4 * c + 2], row[(2 - r) % 4]) ^ gmul(s[4 * c + 3], row[(3 - r) % 4])
            for c in range(4) for r in range(4)]


def mix_columns(s):
    return _circulant(s, [2, 3, 1, 1])


def inv_mix_columns(s):
    return _circulant(s, [14, 11, 13, 9])


def xor(a, b):
    return [x ^ y for x, y in zip(a, b)]


def enc_last(s, k):
    return xor(shift_rows([SBOX[x] for x in s]), k)


def enc_round(s, k):
    return xor(mix_columns(shift_rows([SBOX[x] for x in s])), k)


def dec_last(s, k):
    return xor([INV_SBOX[x] for x in inv_shift_rows(s)], k)


def dec_round(s, k):
    return xor(inv_mix_columns([INV_SBOX[x] for x in inv_shift_rows(s)]), k)


def sub_word(w):
    """On the little-endian word of four bytes (SubWord acts on each byte)."""
    return int.from_bytes(bytes(SBOX[x] for x in w.to_bytes(4, "little")), "little")


def key_expansion(key):
    """§5.2: the round keys, 16 bytes each (Nr + 1 of them)."""
    nk = len(key) // 4
    w = [list(key[4 * i:4 * i + 4]) for i in range(nk)]
    rcon = 1
    for i in range(nk, 4 * (nk + 7)):
        t = list(w[-1])
        if i % nk == 0:
            t = [SBOX[x] for x in t[1:] + t[:1]]
            t[0] ^= rcon
            rcon = xtime(rcon)
        elif nk > 6 and i % nk == 4:
            t = [SBOX[x] for x in t]
        w.append(xor(w[i - nk], t))
    return [sum(w[4 * r:4 * r + 4], []) for r in range(nk + 7)]


def encrypt(key, block):
    """§5.1 Cipher."""
    rk = key_expansion(list(key))
    s = xor(list(block), rk[0])
    for k in rk[1:-1]:
        s = enc_round(s, k)
    return bytes(enc_last(s, rk[-1]))


def decrypt(key, block):
    """§5.3 InvCipher, as printed (not the equivalent inverse cipher)."""
    rk = key_expansion(list(key))
    s = xor(list(block), rk[-1])
    for k in rk[-2:0:-1]:
        s = inv_mix_columns(xor([INV_SBOX[x] for x in inv_shift_rows(s)], k))
    return bytes(dec_last(s, rk[0]))


def ctr(key, counter, data):
    """SP 800-38A §6.5; the counter block is one big-endian 128-bit integer (§B.1, m = 128)."""
    c = int.from_bytes(counter, "big")
    out = b""
    for i in range(0, len(data), 16):
        ks = encrypt(key, ((c + i // 16) % (1 << 128)).to_bytes(16, "big"))
        out += bytes(x ^ y for x, y in zip(data[i:i + 16], ks))
    return out


def ctr32(key, counter, data):
    """The counter of GCM (SP 800-38D §6.2, inc_32): only the last four bytes count."""
    c = int.from_bytes(counter[12:], "big")
    out = b""
    for i in range(0, len(data), 16):
        ks = encrypt(key, counter[:12] + ((c + i // 16) % (1 << 32)).to_bytes(4, "big"))
        out += bytes(x ^ y for x, y in zip(data[i:i + 16], ks))
    return out


def _h(s):
    return bytes.fromhex(s.replace(" ", ""))


# (key, plaintext, ciphertext): FIPS 197 appendix B and C.1 to C.3
FIPS197 = [
    (_h("2b7e151628aed2a6abf7158809cf4f3c"), _h("3243f6a8885a308d313198a2e0370734"),
     _h("3925841d02dc09fbdc118597196a0b32")),
    (bytes(range(16)), _h("00112233445566778899aabbccddeeff"), _h("69c4e0d86a7b0430d8cdb78070b4c55a")),
    (bytes(range(24)), _h("00112233445566778899aabbccddeeff"), _h("dda97ca4864cdfe06eaf70a0ec0d7191")),
    (bytes(range(32)), _h("00112233445566778899aabbccddeeff"), _h("8ea2b7ca516745bfeafc49904b496089")),
]

# SP 800-38A appendix F: the keys and the four plaintext blocks of every mode
SP_KEYS = [_h("2b7e151628aed2a6abf7158809cf4f3c"),
           _h("8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b"),
           _h("603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4")]
SP_PT = _h("6bc1bee22e409f96e93d7e117393172a ae2d8a571e03ac9c9eb76fac45af8e51"
           "30c81c46a35ce411e5fbc1191a0a52ef f69f2445df4f9b17ad2b417be66c3710")
SP_CTR = _h("f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")
# F.1.1, F.1.3, F.1.5 (ECB) and F.5.1, F.5.3, F.5.5 (CTR)
SP_ECB_CT = [
    _h("3ad77bb40d7a3660a89ecaf32466ef97 f5d3d58503b9699de785895a96fdbaaf"
       "43b1cd7f598ece23881b00e3ed030688 7b0c785e27e8ad3f8223207104725dd4"),
    _h("bd334f1d6e45f25ff712a214571fa5cc 974104846d0ad3ad7734ecb3ecee4eef"
       "ef7afd2270e2e60adce0ba2face6444e 9a4b41ba738d6c72fb16691603c18e0e"),
    _h("f3eed1bdb5d2a03c064b5a7e3db181f8 591ccb10d410ed26dc5ba74a31362870"
       "b6ed21b99ca6f4f9f153e7b1beafed1d 23304b7a39f9f3ff067d8d8f9e24ecc7")]
SP_CTR_CT = [
    _h("874d6191b620e3261bef6864990db6ce 9806f66b7970fdff8617187bb9fffdff"
       "5ae4df3edbd5d35e5b4f09020db03eab 1e031dda2fbe03d1792170a0f3009cee"),
    _h("1abc932417521ca24f2b0459fe7e6e0b 090339ec0aa6faefd5ccc2c6f4ce8e94"
       "1e36b26bd1ebc670d1bd1d665620abf7 4f78a7f6d29809585a97daec58c6b050"),
    _h("601ec313775789a5b7a7f504bbf3d228 f443e3ca4d62b59aca84e990cacaf5c5"
       "2b0930daa23de94ce87017ba2d84988d dfc9c58db67aada613c2dd08457941a6")]


def blocks(b):
    return [b[i:i + 16] for i in range(0, len(b), 16)]


def self_check():
    assert SBOX[:4] == [0x63, 0x7C, 0x77, 0x7B] and SBOX[0x53] == 0xED  # FIPS 197 figure 7
    for key, pt, ct in FIPS197:
        assert encrypt(key, pt) == ct and decrypt(key, ct) == pt
    for key, ecb, c in zip(SP_KEYS, SP_ECB_CT, SP_CTR_CT):
        assert b"".join(encrypt(key, p) for p in blocks(SP_PT)) == ecb
        assert b"".join(decrypt(key, p) for p in blocks(ecb)) == SP_PT
        assert ctr(key, SP_CTR, SP_PT) == c


self_check()
