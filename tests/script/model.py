#!/usr/bin/env python3
"""Independent Python models of the scripts in tests/script (SPEC-v3 §7.1): what
`clever script F.clvs` must print. Bytes are Python lists; a `share()` is a copy, which is
what copy-on-write makes it observably.

  python3 tests/script/model.py NAME
"""
import sys


def basic():
    sq = lambda x: x * x  # noqa: E731
    a = 7
    b = sq(a) + 1
    for i in range(3):
        b = b + i
    return 2 * b


def shares():
    b = [1]
    c = list(b)          # the implicit share: c keeps [1]
    b.append(2)
    d = []
    for i in range(3):
        e = list(d)
        d.append(i)
        b.append(len(e))
    return len(c) * 100 + len(b) * 10 + len(d)


if __name__ == "__main__":
    print({"basic": basic, "shares": shares}[sys.argv[1]]())
