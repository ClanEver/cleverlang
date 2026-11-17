"""Expected outputs of tests/cases/utf8_long: UTF-8 validation of long inputs (SPEC-v3
§2.2, §17.2.1; SPEC-v1 §8.5). Loaded by tools/gen_case_expects.py, which calls `register`.

The model is Python's strict UTF-8 decoder (RFC 3629: shortest form, no surrogates, at
most U+10FFFF), independent of both of the prelude's validators: the state machine
(interp, wasm, JS, the Lean model) and the vector one the C build calls (`@native`).
The inputs are chosen for the vector code's structure: blocks of 128 and 64 bytes, a
zero-padded tail, 16-byte lanes, and the state machine below 64 bytes.
"""

M64 = (1 << 64) - 1
SIZES = [63, 64, 65, 127, 128, 129, 1000]
# one character of each length, and the extremes of each length
CHARS = ["é", "€", "\U0001f600"]
EDGES = ["\u0080", "߿", "ࠀ", "퟿", "", "￿", "\U00010000", "\U0010ffff"]


def is_utf8(b):
    try:
        bytes(b).decode("utf-8", "strict")
        return True
    except UnicodeDecodeError:
        return False


def text(n, seed):
    """Exactly `n` bytes of valid text: ASCII, 2-, 3- and 4-byte characters mixed by a
    small generator, padded with ASCII at the end."""
    out = bytearray()
    x = seed
    while len(out) < n:
        x = (x * 6364136223846793005 + 1442695040888963407) & M64
        k = (x >> 33) % 8
        c = (chr(32 + (x >> 40) % 95) if k < 4 else
             chr(0x80 + (x >> 40) % 0x780) if k == 4 else
             chr(0x800 + (x >> 40) % 0xd000) if k == 5 else      # below the surrogates
             chr(0xe000 + (x >> 40) % 0x2000) if k == 6 else
             chr(0x10000 + (x >> 40) % 0x100000)).encode("utf-8")
        if len(out) + len(c) <= n:
            out += c
        else:
            out += b"." * (n - len(out))
    assert len(out) == n and is_utf8(out)
    return list(out)


def ascii_(n):
    return [32 + (i * 7) % 95 for i in range(n)]


def at(n, pos, seq, fill=None):
    """`n` bytes of ASCII (or of `fill`) with `seq` written at `pos`."""
    b = list(fill) if fill is not None else ascii_(n)
    assert len(b) == n and pos + len(seq) <= n
    b[pos:pos + len(seq)] = list(seq)
    return b


def inputs():
    ins = []
    # valid and invalid text of each size: ASCII, mixed, mixed with one byte changed (a
    # continuation byte, an ASCII byte, 0xFF) at the start, the middle and the end
    for n in SIZES:
        ins.append(ascii_(n))
        ins.append(at(n, n - 1, [0x80]))
        ins.append(at(n, 0, [0xbf]))
        t = text(n, 1000 + n)
        ins.append(t)
        ins.append(text(n, 2000 + n))
        for pos in (0, n // 2, n - 1):
            for v in (0x80, 0x41, 0xff):
                if t[pos] != v:
                    ins.append(t[:pos] + [v] + t[pos + 1:])
        # only multi-byte characters: no ASCII block to skip
        for c in CHARS:
            e = c.encode("utf-8")
            body = list(e * (n // len(e)))
            ins.append(body + ascii_(n - len(body)))
    # a character cut off by the very end, for each length and each cut
    for n in SIZES:
        for c in CHARS:
            e = list(c.encode("utf-8"))
            for keep in range(1, len(e)):
                ins.append(ascii_(n - keep) + e[:keep])
                if n <= 129 and len(e) == 4:
                    ins.append(text(n - keep, n + keep) + e[:keep])
            ins.append(ascii_(n - len(e)) + e)
    # a character across each 16-byte boundary (valid), and cut off there with ASCII or
    # with another lead after it (invalid): 200 bytes are a block of 128, one of 64 and a
    # tail of 8; 1000 bytes have 7 blocks of 128
    for n, bounds, chars in ((200, range(16, 193, 16), CHARS[::2]), (1000, (256, 512, 992), CHARS[2:])):
        for bd in bounds:
            for c in chars:
                e = list(c.encode("utf-8"))
                for before in range(1, len(e)):
                    ins.append(at(n, bd - before, e))
                    ins.append(at(n, bd - before, e[:before]))
                ins.append(at(n, bd - 1, e[:1] + [0xc3, 0xa9]))
    # the extremes of each length, alone in a long text and across a block boundary
    for c in EDGES:
        e = list(c.encode("utf-8"))
        ins.append(at(130, 70, e))
        ins.append(at(130, 64 - 1, e))
        ins.append(e * 40)
    # overlong forms, surrogates, values above U+10FFFF, bytes that never occur, missing
    # and surplus continuation bytes
    bad = [[0xc0, 0x80], [0xc1, 0xbf], [0xe0, 0x80, 0x80], [0xe0, 0x9f, 0xbf],
           [0xf0, 0x80, 0x80, 0x80], [0xf0, 0x8f, 0xbf, 0xbf],
           [0xed, 0xa0, 0x80], [0xed, 0xbf, 0xbf], [0xed, 0xa0, 0x80, 0xed, 0xb0, 0x80],
           [0xf4, 0x90, 0x80, 0x80], [0xf5, 0x80, 0x80, 0x80], [0xf7, 0xbf, 0xbf, 0xbf],
           [0xf8, 0x88, 0x80, 0x80, 0x80], [0xfc, 0x84, 0x80, 0x80, 0x80, 0x80], [0xfe], [0xff],
           [0xc2], [0xe2, 0x82], [0xf0, 0x9f, 0x98], [0xc2, 0x41], [0xe2, 0x41, 0xac],
           [0xf0, 0x9f, 0x41, 0x80], [0xc2, 0x80, 0x80], [0xe2, 0x82, 0xac, 0x80],
           [0xf0, 0x9f, 0x98, 0x80, 0x80]]
    for seq in bad:
        ins.append(at(130, 0, seq))
        ins.append(at(130, 70, seq))
        ins.append(at(130, 130 - len(seq), seq))
        ins.append(at(200, 128 - 1, seq, text(200, len(seq) * 31 + seq[0])))
    # a stray continuation byte at each of the 16 lanes: in the first block, in the second
    # half of a 128-byte block, in a block of 64 and in the padded tail, in ASCII and
    # after a non-ASCII block
    for lane in range(16):
        for n, base in ((150, 0), (150, 64 + 48), (150, 128), (100, 64 + 16)):
            if base + lane < n:
                ins.append(at(n, base + lane, [0x80]))
        ins.append(at(150, 128 + lane, [0xbf], list("\u00e9".encode("utf-8") * 64) + ascii_(22)))
        ins.append(at(192, 176 + lane, [0x80], list("\u20ac".encode("utf-8") * 21) + ascii_(129)))
    # an unfinished character at the end of a block, then ASCII blocks only
    for n in (128, 192, 256, 257):
        for c in CHARS:
            e = list(c.encode("utf-8"))
            ins.append(at(n, 64 - 1, e[:1]))
            ins.append(at(n, (128 if n > 128 else 64) - len(e) + 1, e[:len(e) - 1]))
    # a character split around ASCII blocks: its first bytes end a block, whole ASCII
    # blocks follow, and its last bytes start the next one. The vector code skips an ASCII
    # block without looking at the bytes before it, so only the "unfinished" mark of the
    # last non-ASCII block can find this
    for bd, gap in ((64, 64), (128, 128), (64, 192), (128, 256), (256, 128), (192, 64)):
        for c in CHARS:
            e = list(c.encode("utf-8"))
            for k in range(1, len(e)):
                b = at(bd + gap + 44, bd - k, e[:k])
                ins.append(at(len(b), bd + gap, e[k:], b))
                # and with other characters before it, so the block is not only the lead
                b = at(bd + gap + 44, bd - k, e[:k], text(bd, bd + k) + ascii_(gap + 44))
                ins.append(at(len(b), bd + gap, e[k:], b))
    seen, out = set(), []
    for b in ins:
        if tuple(b) not in seen:
            seen.add(tuple(b))
            out.append(b)
    return out


def register(m):
    def strict(b):
        if not is_utf8(b):
            raise m.Trap("precondition failed")
        return len(b)

    def chars(b):
        return len(bytes(b).decode("utf-8")) if is_utf8(b) else M64

    ins = inputs()
    # both outcomes at every size, and enough of each
    for n in SIZES:
        assert {is_utf8(b) for b in ins if len(b) == n} == {True, False}, n
    few = [b for i, b in enumerate(ins) if i % 12 == 0]
    m.CASE["utf8_long"] = [
        ("valid", is_utf8, [[b] for b in ins]),
        ("strict", strict, [[b] for b in few]),
        ("chars", chars, [[b] for b in few]),
    ]
