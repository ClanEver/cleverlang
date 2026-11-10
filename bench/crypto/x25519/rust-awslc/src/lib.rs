//! AWS-LC's X25519 and Ed25519 (hand-written s2n-bignum assembly on aarch64) behind the C
//! signatures of the Clever exports. Not a Rust implementation: it is the reference point
//! for what assembly achieves on this machine.

/// out = X25519(k, u).
///
/// # Safety
/// The three pointers are valid for 32 bytes.
#[no_mangle]
pub unsafe extern "C" fn awslc_x25519(out: *mut u8, k: *const u8, u: *const u8) {
    aws_lc_sys::X25519(out, k, u);
}
