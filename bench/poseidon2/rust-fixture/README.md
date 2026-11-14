# Matched Poseidon2 kernel fixture

Uses the unmodified `qp-poseidon-core = 3.1.0` crate. Both exported functions start from
[0..11], run a chain and normalize final values. No heap allocations occur in those kernels.

Default builds use the normal Rust runtime. `--features minimal-runtime --lib` selects
no_std, abort-only panics, and an allocator that returns null; it is suitable only for this
allocation-free fixture. Build that feature with `--lib`, not the std CLI binary. This
configuration measures the small Rust alternative rather than attributing standard-library
panic/formatting code size to the field algorithm.

`bench/poseidon2/bench_lazy_field.py` builds and compares both configurations with the same C native
driver and matched Wasm exports. Native builds use the system C library for abort/memcpy.
