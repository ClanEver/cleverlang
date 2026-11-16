#!/usr/bin/env python3
"""The fold hasher of tests/models/expects/hashing.py, run with foldhash 0.2's keys, against
foldhash itself. First the byte path in tests/models/expects/hashing.py (`fold_bytes_core`, the model
the std_hash expectations come from) run with foldhash 0.2's keys reproduces foldhash's own
outputs (bench/hash/rust `foldhash-core`) for every length 0 .. 1099: the model's layout is
foldhash's, so its keys are the only difference from the real thing.

  check_model.py   (after `cargo build --release` in bench/hash/rust)
"""
import subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tests/models/expects"))
import hashing  # noqa: E402

# foldhash 0.2: FixedState::with_seed(s) starts the accumulator at s ^ ARBITRARY3 and uses the
# fixed shared seeds ARBITRARY6..11 (seeds[0] the multiplier key, seeds[1..5] the lane keys)
ARBITRARY3 = 0x082efa98ec4e6c89
SEEDS = [0xc0ac29b7c97c50dd, 0x3f84d5b5b5470917, 0x9216d5d98979fb1b, 0xd1310ba698dfb5ac,
         0x2ffd72dbd01adfb7, 0xb8e1afed6a267e96]
out = subprocess.check_output([HERE / "rust/target/release/hash_bench", "foldhash-core", "1100"],
                              text=True)
bad = 0
for line in out.split("\n"):
    if not line:
        continue
    n, want = map(int, line.split())
    b = bytes((i * 7 + 3) & 0xFF for i in range(n))
    got = hashing.fold_bytes_core(12345 ^ ARBITRARY3, b, SEEDS)
    bad += got != want
print(f"fold_bytes_core with foldhash's keys = foldhash on 1100 lengths: {'ok' if bad == 0 else f'{bad} differ'}")
# the whole hasher (sponge, byte path, finish): `[u8]` keys (length prefix, then the bytes, as
# `fold_bytes`) and u64 keys (as `fold_u64`)
out = subprocess.check_output([HERE / "rust/target/release/hash_bench", "foldhash-full", "600"],
                              text=True)
bad2 = 0
for line in out.split("\n"):
    if not line:
        continue
    n, want_b, want_u = map(int, line.split())
    b = bytes((i * 7 + 3) & 0xFF for i in range(n))
    h = hashing.Fold(12345 ^ ARBITRARY3, SEEDS)
    h.word(n)
    h.bytes(b)
    u = hashing.Fold(12345 ^ ARBITRARY3, SEEDS)
    u.word((n * 0x9E3779B97F4A7C15) & hashing.M64)
    bad2 += (h.finish() != want_b) + (u.finish() != want_u)
print(f"Fold with foldhash's keys = foldhash's hash_one on 600 [u8] and 600 u64 keys: {'ok' if bad2 == 0 else f'{bad2} differ'}")
bad += bad2
sys.exit(1 if bad else 0)
