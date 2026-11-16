"""The files below a directory, one line each: the path and its bytes in hex (tests/io/sys.sh)."""
import os
import sys

root = sys.argv[1]
for d, _, fs in sorted(os.walk(root)):
    for f in sorted(fs):
        p = os.path.join(d, f)
        print(os.path.relpath(p, root), open(p, "rb").read().hex())
