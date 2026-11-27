#!/usr/bin/env python3
"""Expected outputs for tests/packages/ws/app/main.clvr (SPEC-v3 §8.1), from this model
of the workspace's four packages (never from Clever). SHA-256 is hashlib's.

  python3 tests/packages/ws_ref.py            # print the .expect text
  python3 tests/packages/ws_ref.py --check    # compare with tests/packages/ws/app/main.expect
"""
import hashlib
import os
import sys

M64 = 2**64 - 1


class Trap(Exception):
    pass


def chk(x):
    if x > M64:
        raise Trap("overflow")
    return x


# geom
def area(kind, a, b):
    return chk(a * a) if kind == 0 else chk(a * b)


def perimeter(kind, a, b):
    twice = lambda x: chk(x + x)          # shape.clvr's private `twice`
    return twice(twice(a)) if kind == 0 else twice(chk(a + b))


def shift(p, d):
    twice = lambda x: chk(chk(x * 2) + 1)  # move.clvr's private `twice`
    return (chk(p[0] + twice(d)), chk(p[1] + d))


def norm_sq(p):
    return chk(chk(p[0] * p[0]) + chk(p[1] * p[1]))


ORIGIN_X = 3


# util.num
LIMIT = 1000


def times3(x):
    return chk(chk(x * 3) + 1)


# app
def moved(x, y, d):
    p = shift((x, y), d)
    p = (chk(p[0] + ORIGIN_X), chk(p[1] + 0))
    measure = chk(p[0] + p[1])
    return chk(chk(chk(measure * 1000) + chk(p[0] + p[1])) + norm_sq((x, d)))


def helpers(x):
    return chk(chk(chk(x + 1) + chk(x * 1000)) + chk(x + 100))


CALLS = [
    ("shapeArea", lambda k, a, b: area(k, a, b), [(0, 7, 0), (1, 3, 4), (0, 2**32, 0), (1, 2**32, 2**32 - 1)]),
    ("shapePerimeter", lambda k, a, b: perimeter(k, a, b), [(0, 5, 0), (1, 2, 3), (0, 2**62, 0), (1, M64, 1)]),
    ("clamped", lambda x: min(x, LIMIT), [(5,), (1000,), (5000,), (M64,)]),
    ("pairSum", lambda a, b: chk(a + b), [(2, 3), (M64, 0), (M64, 1)]),
    ("moved", moved, [(1, 2, 3), (0, 0, 0), (100, 200, 7), (M64, 0, 0)]),
    ("times3", times3, [(0,), (5,), (2**62,), (6148914691236517204,)]),
    ("hashFirst", lambda a, b, c: hashlib.sha256(bytes([a, b, c])).digest()[0],
     [(97, 98, 99), (0, 0, 0), (255, 255, 255)]),
    ("helpers", helpers, [(0,), (7,), (2**60,)]),
]


def expect():
    out = []
    for name, f, argss in CALLS:
        for args in argss:
            out.append(">>> " + name + " " + " ".join(str(a) for a in args))
            try:
                out.append(str(f(*args)))
            except Trap as t:
                out.append(f"trap: {t}")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    text = expect()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ws", "app", "main.expect")
    if "--check" in sys.argv:
        if open(path).read() != text:
            sys.exit(f"{path} is out of date (python3 tests/packages/ws_ref.py > it)")
    else:
        sys.stdout.write(text)
