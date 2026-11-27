#!/usr/bin/env python3
"""Expected outputs for lib/crypto/sha256.clvr (the model is tests/models/crypto/sha2_model.py).

  python3 tests/models/crypto/sha256_ref.py expect     # tests/crypto/sha256.expect (every target)
  python3 tests/models/crypto/sha256_ref.py native     # tests/crypto/sha256.native.expect (C, wasm)
  python3 tests/models/crypto/sha256_ref.py write      # write both files
  python3 tests/models/crypto/sha256_ref.py consts     # the K and IV tables are the FIPS 180-4 ones
"""
import sys

import sha2_model

if __name__ == "__main__":
    sys.exit(sha2_model.main(32, sys.argv[1:]))
