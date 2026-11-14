#!/usr/bin/env python3
"""Vesta points for bench/gpu/kernels (the MSM bucket benchmark): N affine points lifted from
consecutive x (Tonelli-Shanks), in Montgomery form, 8 little-endian u64 words each.

  python3 bench/gpu/kernels/points.py N out.bin
"""
import struct
import sys

Q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
R = 2**256 % Q


def sqrt(a):
    s, t = 0, Q - 1
    while t % 2 == 0:
        s, t = s + 1, t // 2
    z = 2
    while pow(z, (Q - 1) // 2, Q) != Q - 1:
        z += 1
    m, c, r, u = s, pow(z, t, Q), pow(a, (t + 1) // 2, Q), pow(a, t, Q)
    while u != 1:
        i, uu = 0, u
        while uu != 1:
            uu, i = uu * uu % Q, i + 1
        b = pow(c, 1 << (m - i - 1), Q)
        m, c, r, u = i, b * b % Q, r * b % Q, u * b * b % Q
    return r


def main(n, path):
    out = bytearray()
    x = 1 << 200
    for _ in range(n):
        while pow((x**3 + 5) % Q, (Q - 1) // 2, Q) != 1:
            x += 1
        y = sqrt((x**3 + 5) % Q)
        for v in (x * R % Q, y * R % Q):
            out += struct.pack("<4Q", *[(v >> (64 * i)) & (2**64 - 1) for i in range(4)])
        x += 1
    open(path, "wb").write(out)


main(int(sys.argv[1]), sys.argv[2])
