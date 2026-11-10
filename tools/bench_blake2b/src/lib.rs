//! C entry points for the BLAKE2b baselines: the 64-byte unkeyed digest of `msg`.
//! `blake2b_simd` picks its fastest implementation at run time (AVX2 / SSE4.1 on x86-64,
//! its portable code elsewhere); RustCrypto `blake2` is portable (its `simd` feature needs
//! nightly).

use blake2::Digest;

#[no_mangle]
pub unsafe extern "C" fn rs_simd_512(msg: *const u8, len: usize, out: *mut u8) {
    let m = std::slice::from_raw_parts(msg, len);
    let h = blake2b_simd::blake2b(m);
    std::ptr::copy_nonoverlapping(h.as_bytes().as_ptr(), out, 64);
}

#[no_mangle]
pub unsafe extern "C" fn rs_rc_512(msg: *const u8, len: usize, out: *mut u8) {
    let m = std::slice::from_raw_parts(msg, len);
    let h = blake2::Blake2b512::digest(m);
    std::ptr::copy_nonoverlapping(h.as_ptr(), out, 64);
}
