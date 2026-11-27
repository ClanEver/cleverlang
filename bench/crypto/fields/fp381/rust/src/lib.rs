//! Rust baselines for the BLS12-381 Montgomery multiplications of examples/mont.clvr,
//! behind the C signature of the Clever exports: `f(r, a, b)` on little-endian 64-bit
//! limbs in Montgomery form (R = 2^384 for Fq, 2^256 for Fr).
//!
//! * `ark_*`: ark-ff 0.5, pure Rust (its `asm` feature is x86-64 only and is off).
//! * blst 0.3: hand-written assembly on aarch64 (`mul_mont_384`, `mul_mont_sparse_256`),
//!   reached through its own exports `blst_fp_mul` / `blst_fr_mul`.
use ark_bls12_381::{Fq, Fr};
use ark_ff::BigInt;

#[no_mangle]
pub unsafe extern "C" fn base_ark_fq_mul(r: *mut u64, a: *const u64, b: *const u64) {
    let x = Fq::new_unchecked(BigInt::new(*(a as *const [u64; 6])));
    let y = Fq::new_unchecked(BigInt::new(*(b as *const [u64; 6])));
    *(r as *mut [u64; 6]) = (x * y).0 .0;
}

#[no_mangle]
pub unsafe extern "C" fn base_ark_fr_mul(r: *mut u64, a: *const u64, b: *const u64) {
    let x = Fr::new_unchecked(BigInt::new(*(a as *const [u64; 4])));
    let y = Fr::new_unchecked(BigInt::new(*(b as *const [u64; 4])));
    *(r as *mut [u64; 4]) = (x * y).0 .0;
}

/// Keeps blst in the archive: the driver calls `blst_fp_mul` / `blst_fr_mul` directly (they
/// have its signature), so that blst pays no wrapper call.
#[no_mangle]
pub unsafe extern "C" fn base_blst_keep() -> usize {
    blst::blst_fp_mul as usize ^ blst::blst_fr_mul as usize
}
