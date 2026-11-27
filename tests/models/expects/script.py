"""Expected outputs of the `script` cases of SPEC-v3 §7 (tests/cases/comptime_*.clvr and
macro_fields.clvr).
Loaded by tools/gen_case_expects.py, which calls `register`.

The constants are computed here by plain Python (trial division, the Fibonacci
recurrence, byte counting), not by anything Clever produced.
"""


def register(m):
    Trap, mul, OOB = m.Trap, m.mul, m.OOB
    CASE = m.CASE

    def primes(n):
        out, k = [], 2
        while len(out) < n:
            if all(k % d for d in range(2, int(k ** 0.5) + 1)):
                out.append(k)
            k += 1
        return out

    def fib(n):
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a + b
        return a

    PRIMES = primes(16)

    def prime(i):
        if i >= 16:
            raise Trap(OOB)
        return PRIMES[i]

    def cube(x):
        return mul(64, mul(64, x, x), x)

    PF, PM = 2**64 - 2**32 + 1, 2**61 - 1
    CASE["macro_fields"] = [
        ("addP", lambda a, b: (a + b) % PF, [[1, 2], [PF - 1, 1], [2**64 - 1, 2**64 - 1], [0, 0]]),
        ("addM", lambda a, b: (a + b) % PM, [[PM - 1, 5], [2**64 - 1, 0], [2**63, 2**63]]),
    ]

    CASE["comptime_table"] = [
        ("prime", prime, [[0], [5], [15], [16], [2**64 - 1]]),
        ("fib30", lambda: fib(30), [[]]),
        ("len", lambda: 5 + 1, [[]]),
        ("c27", lambda: 27, [[]]),
        ("cubeAt", cube, [[0], [3], [2642245], [2642246], [2**32]]),
        ("zerosLen", lambda: 2 + 1, [[]]),
        ("twice", lambda x: mul(64, x, 2), [[0], [21], [2**63 - 1], [2**63]]),
    ]
