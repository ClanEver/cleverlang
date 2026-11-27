#!/usr/bin/env python3
"""Check the Clever reference interpreter against Python's Base64 implementation."""
import base64
import json
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[2]
rng = random.Random(714920)
lengths = [0, 1, 2, 3, 11, 12, 13, 15, 16, 17, 23, 24, 25,
           47, 48, 49, 59, 60, 61, 63, 64, 65, 95, 96, 97, 1024]
count = 0
for n in lengths:
    for data in [bytes(n), bytes([255])*n, bytes(i % 256 for i in range(n)), rng.randbytes(n)]:
        expected = base64.b64encode(data)
        actual = subprocess.check_output([
            str(ROOT / ".lake/build/bin/clever"), "run",
            str(ROOT / "bench/base64/encode.clvr"), "base64_encode",
            json.dumps([0]*len(expected)), json.dumps(list(data)),
        ], text=True).splitlines()
        assert int(actual[0]) == len(expected), (n, actual)
        assert bytes(json.loads(actual[1].split(" = ", 1)[1])) == expected, (n, actual)
        count += 1
print(f"PASS: {count} reference-interpreter cases match Python base64")
