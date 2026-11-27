#!/usr/bin/env python3
"""Alternate base Clever, current Clever and Rust on the same buffered I/O workload.

Run from the checkout with:
  mkdir -p out/base-std
  git archive $(git merge-base HEAD main) lib/std | tar -x -C out/base-std
  tools/heavy.sh python3 bench/io/run.py

Use --base-std to select a different standard library snapshot.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "out" / "iobench"


def build(clever, name, std):
    folder = OUT / name
    folder.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "io.clvr", folder / "io.clvr")
    (folder / "clever.toml").write_text(f'[deps]\nstd = {{ path = "{std.resolve()}" }}\n')
    compiler = dict(os.environ, CC=str(OUT / "cc"))
    subprocess.run([clever, "c", folder / "io.clvr", "--exe", "-o", folder / "driver"],
                   check=True, env=compiler)
    return folder / "driver"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clever", type=Path, default=ROOT / ".lake/build/bin/clever")
    parser.add_argument("--base-std", type=Path, default=ROOT / "out/base-std/lib/std")
    parser.add_argument("--std", type=Path, default=ROOT / "lib/std")
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--rows", default="", help="comma-separated operation names")
    options = parser.parse_args()
    if not (options.base_std / "clever.toml").is_file():
        parser.error(f"no std package at {options.base_std}; archive the base library as described in run.py")
    OUT.mkdir(parents=True, exist_ok=True)
    cc = OUT / "cc"
    cc.write_text('#!/bin/sh\nexec clang "$@" -O3 -mcpu=native\n')
    cc.chmod(0o755)
    drivers = {name: build(options.clever.resolve(), name, std)
               for name, std in (("before", options.base_std), ("after", options.std))}
    rust_env = dict(os.environ, RUSTFLAGS="-C target-cpu=native",
                    CARGO_TARGET_DIR=str(OUT / "rust"))
    subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=HERE / "rust",
                   env=rust_env, check=True)
    rust = OUT / "rust/release/io_bench"
    line = b"0123456789012345678901234567890123456789012345678901234567X\n"
    (OUT / "input.txt").write_bytes(line * 1_000_000)
    report = {}
    for mode in ("write-mem", "write-file", "read-mem", "read-file"):
        if options.rows and mode not in options.rows.split(","):
            continue
        commands = {name: [driver] for name, driver in drivers.items()}
        commands["Rust"] = [rust, mode]
        if mode.startswith("read"):
            commands["Rust lines"] = [rust, mode + "-lines"]
        samples = {name: [] for name in commands}
        expected = (13 if mode.startswith("write") else 60) * 1_000_000
        env = dict(os.environ, CLEVER_ROOT=str(OUT), BENCH_IO=mode)
        for round_number in range(options.rounds):
            order = list(commands) if round_number % 2 == 0 else list(reversed(commands))
            for name in order:
                raw = subprocess.check_output(commands[name], cwd=OUT, env=env, text=True)
                size, elapsed = map(int, raw.split())
                if size != expected or elapsed <= 0:
                    raise RuntimeError(f"{mode} {name}: invalid result {raw.strip()}")
                if mode == "write-file":
                    with (OUT / "output.txt").open("rb") as output:
                        end = output.seek(-13, os.SEEK_END)
                        if end != expected - 13 or output.read() != b"hello world!\n":
                            raise RuntimeError(f"{mode} {name}: invalid output file")
                samples[name].append(elapsed / 1_000_000)
        print(f"{mode:12} " + " | ".join(f"{name} {median(values):.2f} ns/op"
                                         for name, values in samples.items()), flush=True)
        for name in ("Rust", "Rust lines"):
            if name in samples:
                ratios = [median(a / b for a, b in zip(samples[variant], samples[name]))
                          for variant in ("before", "after")]
                print(f"  vs {name}: {ratios[0]:.3f}x → {ratios[1]:.3f}x", flush=True)
        report[mode] = samples
    (OUT / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
