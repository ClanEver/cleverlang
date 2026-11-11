//! BLAKE2b-512 and SHA3-256 / SHA3-512 behind the C signature of the Clever exports
//! (`f(out, msg, len)`), linked into bench/crypto/sha2/driver.c by bench/scoreboard.py.
use sha3::{Digest, Sha3_256, Sha3_512};

/// # Safety
/// `out` is valid for 64 bytes, `msg` for `len` bytes, and they do not overlap.
#[no_mangle]
pub unsafe extern "C" fn rs_blake2b512(out: *mut u8, msg: *const u8, len: u64) {
    let h = blake2b_simd::blake2b(core::slice::from_raw_parts(msg, len as usize));
    core::ptr::copy_nonoverlapping(h.as_bytes().as_ptr(), out, 64);
}

/// # Safety
/// `out` is valid for 32 bytes, `msg` for `len` bytes, and they do not overlap.
#[no_mangle]
pub unsafe extern "C" fn rs_sha3_256(out: *mut u8, msg: *const u8, len: u64) {
    let d = Sha3_256::digest(core::slice::from_raw_parts(msg, len as usize));
    core::ptr::copy_nonoverlapping(d.as_ptr(), out, 32);
}

/// # Safety
/// `out` is valid for 64 bytes, `msg` for `len` bytes, and they do not overlap.
#[no_mangle]
pub unsafe extern "C" fn rs_sha3_512(out: *mut u8, msg: *const u8, len: u64) {
    let d = Sha3_512::digest(core::slice::from_raw_parts(msg, len as usize));
    core::ptr::copy_nonoverlapping(d.as_ptr(), out, 64);
}
