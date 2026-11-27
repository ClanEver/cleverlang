//! The Rust side of the Poseidon2 benchmarks: Plonky3's width-12 Goldilocks Poseidon2
//! (`p3_goldilocks::default_goldilocks_poseidon2_12`), behind the C ABI of the Clever
//! programs `examples/poseidon2.clvr` and `examples/poseidon2_lazy.clvr`.
//!
//! Every function starts from the state [0, 1, ..., 11] and applies `n` chained
//! permutations. The same symbols are wasm exports (wasm32-unknown-unknown cdylib) and native
//! C symbols (staticlib).
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::{default_goldilocks_poseidon2_12, Goldilocks};
use p3_symmetric::Permutation;

/// The state after `n` chained permutations from [0, 1, ..., 11].
pub fn chain(n: u32) -> [Goldilocks; 12] {
	let p = default_goldilocks_poseidon2_12();
	let mut st: [Goldilocks; 12] = core::array::from_fn(|i| Goldilocks::from_u64(i as u64));
	for _ in 0..n {
		p.permute_mut(&mut st);
	}
	st
}

fn xor(st: &[Goldilocks; 12]) -> u64 {
	st.iter().fold(0u64, |acc, x| acc ^ x.as_canonical_u64())
}

/// The xor of the 12 canonical output elements.
#[no_mangle]
pub extern "C" fn perm_chain_xor(n: u32) -> u64 {
	xor(&chain(n))
}

/// The same, under the name of the Clever programs' fast entry point.
#[no_mangle]
pub extern "C" fn perm_chain_xor_fast(n: u32) -> u64 {
	xor(&chain(n))
}

/// Output element `i`.
#[no_mangle]
pub extern "C" fn perm_chain_out_fast(n: u32, i: u32) -> u64 {
	chain(n)[i as usize].as_canonical_u64()
}

#[cfg(test)]
mod tests {
	/// Every line of tests/vectors/poseidon2_perm_vectors.txt.
	#[test]
	fn matches_recorded_vectors() {
		let text = include_str!("../../../../tests/vectors/poseidon2_perm_vectors.txt");
		let mut lines = 0;
		for line in text.lines().filter(|l| l.starts_with("perm")) {
			let (head, vals) = line.split_once(':').unwrap();
			let n: u32 = head.split_whitespace().nth(1).unwrap().parse().unwrap();
			let want: Vec<u64> = vals.split_whitespace().map(|v| v.parse().unwrap()).collect();
			let got: Vec<u64> = super::chain(n).iter().map(|x| super::PrimeField64::as_canonical_u64(x)).collect();
			assert_eq!(got, want, "perm {n}");
			lines += 1;
		}
		assert!(lines > 0);
	}
}
