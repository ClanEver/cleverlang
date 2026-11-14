//! `oracle perm N`: the 12 canonical elements after N chained permutations from
//! [0, 1, ..., 11], one per line, then `# perm xN: <ms> ms, <ns> ns/perm` (the time of the
//! chain alone). Read by bench/poseidon2/bench.py, bench_baseline.sh and
//! bench/compiler/bench_optimizer.py.
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::{default_goldilocks_poseidon2_12, Goldilocks};
use p3_symmetric::Permutation;
use std::time::Instant;

fn main() {
	let args: Vec<String> = std::env::args().collect();
	if args.get(1).map(String::as_str) != Some("perm") {
		eprintln!("usage: oracle perm N");
		std::process::exit(2);
	}
	let n: u64 = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(1);
	let p = default_goldilocks_poseidon2_12();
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
}
