#!/usr/bin/env python3
"""The UTF-8 state machine of Clever/Prelude/text.clvr (STR_UTF8_DFA), and its check.

  python3 tests/models/utf8_dfa.py table   print the table as a Clever constant
  python3 tests/models/utf8_dfa.py check   exit 1 unless text.clvr holds it and the machine
                                           accepts exactly Python's UTF-8 on every sequence of
                                           up to 4 bytes from a set covering each boundary

A shift-based DFA (after Per Vognsen's): state s is a bit offset 6 * index, and
STR_UTF8_DFA[b] holds, at bit 6 * index(s), 6 * index(next(s, b)); the next state is
(STR_UTF8_DFA[b] >> s) & 63. States: 0 accept, 1 error (absorbing), 2/3/4 one/two/three
continuation bytes to go, 5 after E0 (A0..BF next), 6 after ED (80..9F), 7 after F0
(90..BF), 8 after F4 (80..8F): RFC 3629's table of well-formed sequences.
"""
import itertools
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.join(ROOT, "Clever", "Prelude", "text.clvr")
ACCEPT, ERROR, T1, T2, T3, E0, ED, F0, F4 = range(9)


def step(s, b):
    if s == ACCEPT:
        if b < 0x80: return ACCEPT
        if 0xC2 <= b <= 0xDF: return T1
        if b == 0xE0: return E0
        if 0xE1 <= b <= 0xEC or 0xEE <= b <= 0xEF: return T2
        if b == 0xED: return ED
        if b == 0xF0: return F0
        if 0xF1 <= b <= 0xF3: return T3
        if b == 0xF4: return F4
        return ERROR
    cont = 0x80 <= b <= 0xBF
    if s == T1: return ACCEPT if cont else ERROR
    if s == T2: return T1 if cont else ERROR
    if s == T3: return T2 if cont else ERROR
    if s == E0: return T1 if 0xA0 <= b <= 0xBF else ERROR
    if s == ED: return T1 if 0x80 <= b <= 0x9F else ERROR
    if s == F0: return T2 if 0x90 <= b <= 0xBF else ERROR
    if s == F4: return T2 if 0x80 <= b <= 0x8F else ERROR
    return ERROR


def table():
    return [sum((6 * step(s, b)) << (6 * s) for s in range(9)) for b in range(256)]


def run(t, data):
    s = 0
    for b in data:
        s = (t[b] >> s) & 63
    return s == 0


def render(t):
    lines = ["  " + ", ".join("0x%014xu64" % w for w in t[i:i + 4]) for i in range(0, 256, 4)]
    return "const STR_UTF8_DFA: Array<U64, 256> = [\n%s\n]" % ",\n".join(lines)


def main(argv):
    t = table()
    if argv[:1] == ["table"]:
        print(render(t))
        return 0
    if argv[:1] == ["check"]:
        src = open(SRC).read()
        m = re.search(r"const STR_UTF8_DFA: Array<U64, 256> = \[(.*?)\]", src, re.S)
        got = [int(x[:-3], 16) for x in re.findall(r"0x[0-9a-f]+u64", m.group(1))] if m else []
        ok = got == t
        if not ok:
            print("utf8_dfa: STR_UTF8_DFA differs from the generated table")
        # every byte value at every position of short sequences of interesting bytes
        edge = sorted({0x00, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF,
                       0xE0, 0xE1, 0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4, 0xF5, 0xFF})
        n = 0
        for k in range(1, 5):
            for seq in itertools.product(edge, repeat=k):
                data = bytes(seq)
                try:
                    data.decode("utf-8")
                    want = True
                except UnicodeDecodeError:
                    want = False
                n += 1
                if run(t, data) != want:
                    print("utf8_dfa: wrong on", data.hex())
                    ok = False
        for b0 in range(256):
            for b1 in range(256):
                data = bytes([b0, b1])
                try:
                    data.decode("utf-8"); want = True
                except UnicodeDecodeError:
                    want = False
                n += 1
                if run(t, data) != want:
                    print("utf8_dfa: wrong on", data.hex())
                    ok = False
        if ok:
            print("utf8_dfa: table matches; %d sequences agree with Python's UTF-8" % n)
        return 0 if ok else 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
