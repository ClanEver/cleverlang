"""Expected outputs of tests/cases/std_heap_deque_model (SPEC-v3 §17.4: `MinHeap` and `Deque` of
lib/std/collections.clvr). Loaded by tools/gen_case_expects.py, which calls `register`.

Independent of the library: a heap is Python's `heapq` (or `sorted` where equal elements can
be told apart, since a heap promises no order among them, and for the heapsort by the sifts), a deque is `collections.deque`,
records are tuples (compared field by field like a derived `Ord`) and strings compare by
their bytes (ASCII here).
"""
import heapq
from collections import deque

M64 = (1 << 64) - 1


def lcg(x):
    return (x * 6364136223846793005 + 1442695040888963407) & M64


def str_digest(s):
    b = s.encode()
    h = len(b)
    for c in b:
        h = (h * 257 + c) & M64
    return h


# ---- MinHeap ----------------------------------------------------------------------------------

def heap_sizes(nmax, m, seed):
    x, h = seed, 0
    for n in range(nmax + 1):
        hp = []
        for _ in range(n):
            x = lcg(x)
            heapq.heappush(hp, (x >> 33) % m)
        h = (h * 7 + (hp[0] if hp else 5) + len(hp)) & M64
        while hp:
            h = (h * 31 + heapq.heappop(hp)) & M64
        h = (h + 3) & M64
    return h


def heap_mix(n, m, per, seed):
    hp, x, h = [], seed, 0
    for _ in range(n):
        x = lcg(x)
        heapq.heappush(hp, (x >> 33) % m)
        for _ in range(2):
            x = lcg(x)
            if (x >> 40) % 8 < per:
                h = (h * 31 + (heapq.heappop(hp) if hp else 77)) & M64
    h = (h * 7 + len(hp)) & M64
    while hp:
        h = (h * 31 + heapq.heappop(hp)) & M64
    return h


def heap_recs(n, m, seed):
    hp, x, h = [], seed, 0
    for i in range(n):
        x = lcg(x)
        heapq.heappush(hp, ((x >> 33) % m, i))
        if i % 3 == 2:
            k, v = heapq.heappop(hp)
            h = (h * 31 + k * 65599 + v) & M64
    while hp:
        k, v = heapq.heappop(hp)
        h = (h * 31 + k * 65599 + v) & M64
    return h


def heap_jobs(n, m, seed):
    x, jobs = seed, []
    for i in range(n):
        x = lcg(x)
        jobs.append(((x >> 33) % m, i))
    h = s = 0
    for k, i in sorted(jobs):
        h = (h * 31 + k) & M64
        s = (s + (i + 1) * (k * 2 + 1)) & M64
    return (h * 1000003 + s) & M64


def heap_strings(n, m, seed):
    hp, x, h = [], seed, 0
    for i in range(n):
        x = lcg(x)
        heapq.heappush(hp, "w%d" % ((x >> 33) % m))
        if i % 4 == 3:
            h = (h * 31 + str_digest(heapq.heappop(hp))) & M64
    h = (h * 7 + str_digest(hp[0] if hp else "empty")) & M64
    while hp:
        h = (h * 31 + str_digest(heapq.heappop(hp))) & M64
    return h


def heap_shared(n, m, seed):
    a, x = [], seed
    for _ in range(n):
        x = lcg(x)
        heapq.heappush(a, (x >> 33) % m)
    b = list(a)
    h = 0
    for _ in range(n // 2):
        h = (h * 31 + (heapq.heappop(a) if a else 99)) & M64
    heapq.heappush(b, 0)
    heapq.heappush(a, m)
    h = (h * 7 + len(a) * 1000 + len(b)) & M64
    while b:
        h = (h * 31 + heapq.heappop(b)) & M64
    while a:
        h = (h * 37 + heapq.heappop(a)) & M64
    return h


def sifts(n, m, seed, which):
    x, vals = seed, []
    for _ in range(n):
        x = lcg(x)
        vals.append((x >> 33) % m)
    if which == 0:
        key, dig, none = (lambda v: v), (lambda v: v), 7
    else:
        vals = ["w%d" % v for v in vals]
        key, dig, none = (lambda v: v.encode()), str_digest, str_digest("empty")
    h = dig(min(vals, key=key)) if vals else none
    least = None
    for v in sorted(vals, key=key, reverse=True):
        least = v if least is None or key(v) < key(least) else least
        h = (h * 1000003 + dig(v)) & M64
        h = (h * 31 + dig(least)) & M64
    return h


def sift_past(m_, n, m):
    if not (0 < m <= n) or not m < n:
        raise m_.Trap("precondition failed")
    return n


# ---- Deque ------------------------------------------------------------------------------------

def deque_digest(d):
    h = len(d)
    for v in d:
        h = (h * 1000003 + v) & M64
    return (h + 13) & M64


def deque_grow(c, mode):
    h = 0
    for r in range(c):
        d = deque()
        v = 1000 * r
        for _ in range(c // 2 + 1):
            v += 1
            d.append(v)
        for _ in range(r):
            h = (h + (d.popleft() if d else 7)) & M64
            v += 1
            d.append(v)
        while len(d) < c:
            v += 1
            if mode & 2:
                d.appendleft(v)
            else:
                d.append(v)
        v += 1
        if mode & 1:
            d.appendleft(v)
        else:
            d.append(v)
        h = (h * 31 + deque_digest(d)) & M64
        h = (h * 31 + (d.popleft() if d else 7)) & M64
        h = (h * 31 + (d.pop() if d else 7)) & M64
        h = (h * 31 + (d.pop() if d else 7)) & M64
        h = (h * 31 + (d.popleft() if d else 7)) & M64
        for i in range(3):
            d.appendleft(v + 10 + i)
            d.append(v + 20 + i)
        h = (h * 31 + deque_digest(d)) & M64
    return h


def named_digest(p):
    return (p[0] * 65599 + str_digest(p[1])) & M64


def named_all(d):
    h = len(d)
    for p in d:
        h = (h * 1000003 + named_digest(p)) & M64
    return h


NONE = (0, "none")


def deque_grow_named(c, mode):
    h = 0
    step = c // 16 + 1
    r = 0
    while r < c:
        d = deque()
        v = 1000 * r
        for _ in range(c // 2 + 1):
            v += 1
            d.append((v, "n%d" % v))
        for _ in range(r):
            h = (h + named_digest(d.popleft() if d else NONE)) & M64
            v += 1
            d.append((v, "n%d" % v))
        while len(d) < c:
            v += 1
            if mode & 2:
                d.appendleft((v, "n%d" % v))
            else:
                d.append((v, "n%d" % v))
        v += 1
        if mode & 1:
            d.appendleft((v, "g%d" % v))
        else:
            d.append((v, "g%d" % v))
        h = (h * 31 + named_all(d)) & M64
        h = (h * 31 + named_digest(d.popleft() if d else NONE)) & M64
        h = (h * 31 + named_digest(d.pop() if d else NONE)) & M64
        d.appendleft((v + 10, "f"))
        d.append((v + 20, "b"))
        h = (h * 31 + named_all(d)) & M64
        r += step
    return h


def deque_recs(n, seed):
    d, x, h = deque(), seed, 0
    for i in range(n):
        x = lcg(x)
        op = (x >> 40) % 8
        p = ((x >> 20) % 100, i)
        if op < 3:
            d.append(p)
        elif op < 6:
            d.appendleft(p)
        elif op == 6:
            h = (h * 31 + (d.popleft()[1] if d else 7)) & M64
        else:
            h = (h * 37 + (d.pop()[1] if d else 11)) & M64
    for k, i in d:
        h = (h * 1000003 + i + k) & M64
    return (h + len(d)) & M64


def deque_queue(n, seed):
    d, x, s = deque(), seed, 0
    for i in range(n):
        x = lcg(x)
        d.append(i)
        d.append(x >> 20)
        s = (s * 31 + d.popleft()) & M64
        if i % 8 == 0:
            d.appendleft((i * 3) & M64)
            s ^= d.pop()
    return (s * 1000003 + deque_digest(d)) & M64


def deque_shared(c, r):
    a = deque(range(1, c + 1))
    for _ in range(r):
        f = a.popleft() if a else 0
        a.append(f + 100)
    b = deque(a)
    a.append(5000)
    b.appendleft(6000)
    h1 = (deque_digest(a) * 31 + deque_digest(b)) & M64
    a.appendleft(7000)
    b.append(8000)
    return (h1 * 1000003 + deque_digest(a) * 31 + deque_digest(b)) & M64


def register(m):
    rings = [1, 3, 7, 15, 31, 63, 127]
    m.CASE["std_heap_deque_model"] = [
        ("heapSizes", heap_sizes, [[0, 10, 1], [40, 1000000, 2], [70, 3, 3], [33, 1, 4], [130, 50, 5]]),
        ("heapMix", heap_mix, [[0, 10, 4, 1], [1, 10, 8, 2], [500, 1000000, 3, 3], [2000, 5, 3, 4],
                               [2000, 2, 4, 5], [3000, 1000, 1, 6], [1000, 1, 2, 7], [300, 100, 8, 8]]),
        ("heapRecs", heap_recs, [[0, 1, 1], [1, 1, 2], [200, 5, 3], [3000, 100, 4], [1000, 1, 5]]),
        ("heapJobs", heap_jobs, [[0, 1, 1], [1, 1, 2], [300, 4, 3], [2000, 50, 4], [500, 1, 5], [1000, 2, 6]]),
        ("heapStrings", heap_strings, [[0, 1, 1], [1, 1, 2], [100, 1000, 3], [1500, 20, 4], [300, 1, 5]]),
        ("heapShared", heap_shared, [[0, 5, 1], [1, 5, 2], [10, 100, 3], [500, 20, 4]]),
        ("dequeGrow", deque_grow, [[c, mode] for c in rings for mode in range(4)]),
        ("dequeGrowNamed", deque_grow_named, [[c, mode] for c in [1, 3, 7, 31, 127] for mode in range(4)]),
        ("dequeRecs", deque_recs, [[0, 1], [10, 2], [300, 3], [5000, 4]]),
        ("dequeQueue", deque_queue, [[0, 1], [1, 2], [9, 3], [100, 4], [3000, 5], [20000, 6]]),
        ("dequeShared", deque_shared, [[c, r] for c in [1, 3, 7, 15, 63] for r in sorted({0, 1, c // 2, c - 1})]),
    ]
