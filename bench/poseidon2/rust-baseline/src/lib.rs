//! Rust baseline for the Clever Poseidon2 benchmark.
//!
//! `perm_chain_xor(n)` mirrors `perm_chain_xor` in `examples/poseidon2.clv`
//! and the oracle's `perm N`: start from the state [0, 1, ..., 11], apply
//! `n` chained Poseidon2 permutations (qp-poseidon-core 3.1.0, width 12 over
//! Goldilocks), return the xor of the 12 canonical output elements.
//!
//! Exported with the C ABI so the same symbol is a wasm export
//! (wasm32-unknown-unknown cdylib) and a native C symbol (staticlib).
use qp_poseidon_core::{Goldilocks, Poseidon2};

#[no_mangle]
pub extern "C" fn perm_chain_xor(n: u32) -> u64 {
	let p = Poseidon2::new();
	let mut st: [Goldilocks; 12] = core::array::from_fn(|i| Goldilocks::from_u64(i as u64));
	for _ in 0..n {
		p.permute_mut(&mut st);
	}
	st.iter().fold(0u64, |acc, x| acc ^ x.as_canonical_u64())
}

#[cfg(test)]
mod tests {
	/// xor of the 12 elements of each `perm N` line in
	/// tests/vectors/poseidon2_perm_vectors.txt (the oracle's output).
	#[test]
	fn matches_reference_vectors() {
		for (n, want) in [
			(1, 4431999780350215413u64),
			(2, 13659549149761438599),
			(10, 17727728094230692268),
			(1000, 7053248924285007583),
		] {
			assert_eq!(super::perm_chain_xor(n), want, "perm {n}");
		}
	}
}
