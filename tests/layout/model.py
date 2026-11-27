#!/usr/bin/env python3
"""What tests/layout/driver.c prints for a depth: `model.py N` (or `model.py N trap` for the
--trap=return driver), from a model of tests/layout/layout.clvr that loops where it recurses."""
import sys

M = 2**64 - 1


def cycle(n):
    acc, even = 7, True
    while n:
        acc = (acc + n) & M if even else acc ^ n
        even = not even
        n -= 1
    return acc if even else acc ^ 1


def unit_cycle(n):
    a, b, push = 1, 2, True
    while n:
        if push:
            a = (a + n) & M
        else:
            b ^= a
        push = not push
        n -= 1
    return (a * 31 + b) & M


def interpret(code, fuel):
    pc, acc = 0, 1
    while True:
        if fuel == 0:
            return acc
        at = pc if pc < len(code) else 0
        op = code[at]
        fuel -= 1
        if fuel == 0:
            return acc
        acc = (acc + 1) & M if op == 0 else (acc * 3) & M if op == 1 else acc ^ at
        pc = at + 1
        fuel -= 1


def self_call(n):
    acc = 1
    while n:
        acc = (acc * 5 + n) & M
        n -= 1
    return acc


def trap_cycle(n, d):
    return (10 if n % 2 == 0 else 20) // d + 1


def handles(n):
    s = 2 * n
    for _ in range(n):
        s = (s * 3 + n) & M
    return s


n = int(sys.argv[1])
if len(sys.argv) > 2:
    print(f"trapCycle 0 {trap_cycle(n, 2)}")
    print("trapCycle 2")      # the status of `division by zero`
    print("trapped 255")
    print(f"cycle 0 {cycle(n)}")
else:
    print(f"cycle {cycle(n)}")
    print(f"unitCycle {unit_cycle(n)}")
    print(f"interpret {interpret([0, 1, 2, 1, 0], n)}")
    print(f"selfCall {self_call(n)}")
    print(f"trapCycle {trap_cycle(n, 2)}")
    print(f"handles {handles(9)}")
