#!/usr/bin/env python3
"""Independent model of tests/macro/fields.clvr: (a + b) mod p for the two fields its
`generate` lines declare. `python3 tests/macro/model.py addP|addM A B`"""
import sys
P = {"addP": 2**64 - 2**32 + 1, "addM": 2**61 - 1}
f, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
print((a + b) % P[f])
