//! Reference oracle for Clever's Poseidon2 (width 12 over Goldilocks).
//!
//! `poseidon2-oracle perm N`: start from the state [0, 1, ..., 11], apply N chained
//! permutations of qp-poseidon-core 3.1.0, print the 12 canonical output elements one per
//! line, then a timing line starting with `#`. The non-`#` lines are what
//! `tools/difftest.py` compares against `examples/poseidon2.clv`; the timing line is read by
//! the benchmarks (`bench/poseidon2/bench.py`, `bench/poseidon2/rust-baseline/bench.sh`).
//!
//! Build: `cargo build --release` in this directory (bench/poseidon2/oracle/target/release/).
use qp_poseidon_core::{Goldilocks, Poseidon2};
use std::time::Instant;

fn main() {
	let args: Vec<String> = std::env::args().collect();
	let cmd = args.get(1).map(String::as_str).unwrap_or("perm");
	let n: u64 = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(1);
	match cmd {
		"perm" => {
			let p = Poseidon2::new();
			let mut st: [Goldilocks; 12] = core::array::from_fn(|i| Goldilocks::from_u64(i as u64));
			let t = Instant::now();
			for _ in 0..n {
				p.permute_mut(&mut st);
			}
			let dt = t.elapsed();
			for v in st.iter() {
				println!("{}", v.as_canonical_u64());
			}
			println!("# perm x{n}: {:.3} ms, {:.1} ns/perm", dt.as_secs_f64() * 1e3, dt.as_nanos() as f64 / n as f64);
		},
		other => {
			eprintln!("usage: poseidon2-oracle perm N (unknown command `{other}`)");
			std::process::exit(2);
		},
	}
}
