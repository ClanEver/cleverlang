//! SHA-256 / SHA-512 from the RustCrypto `sha2` crate behind the C signature the Clever
//! exports have: `f(out, msg, len)`. bench.py builds it several times: with
//! `--cfg sha2_backend="soft"` (the portable backend) and without (the crate then detects
//! the CPU's SHA instructions at run time), each with and without `-C target-cpu=native`.
use sha2::{Digest, Sha256, Sha512};

/// # Safety
/// `out` is valid for 32 bytes, `msg` for `len` bytes, and they do not overlap.
#[no_mangle]
pub unsafe extern "C" fn rust_sha256(out: *mut u8, msg: *const u8, len: u64) {
    let d = Sha256::digest(core::slice::from_raw_parts(msg, len as usize));
    core::ptr::copy_nonoverlapping(d.as_ptr(), out, 32);
}

/// # Safety
/// `out` is valid for 64 bytes, `msg` for `len` bytes, and they do not overlap.
#[no_mangle]
pub unsafe extern "C" fn rust_sha512(out: *mut u8, msg: *const u8, len: u64) {
    let d = Sha512::digest(core::slice::from_raw_parts(msg, len as usize));
    core::ptr::copy_nonoverlapping(d.as_ptr(), out, 64);
}
