#!/usr/bin/env python3
"""Size in bytes of the code section (id 10) of a wasm binary, read with the binary format
of the WebAssembly specification (section 5.5): an independent check of the `size` row of
the trust report (SPEC-v3 §6.1, §6.7)."""
import sys

def leb(b, i):
    n, sh = 0, 0
    while True:
        x = b[i]; i += 1
        n |= (x & 0x7f) << sh; sh += 7
        if x < 0x80:
            return n, i

def code_size(b):
    assert b[:4] == b"\0asm", "not a wasm binary"
    i = 8
    while i < len(b):
        sid = b[i]
        size, j = leb(b, i + 1)
        if sid == 10:
            return size
        i = j + size
    return None

if __name__ == "__main__":
    print(code_size(open(sys.argv[1], "rb").read()))
