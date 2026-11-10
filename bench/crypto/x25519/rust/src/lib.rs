//! Rust baselines with the C signatures of the Clever exports in lib/crypto/x25519.clv and
//! lib/crypto/ed25519.clv, so one driver (../driver.c) times every implementation.
#![no_std]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

/// out = X25519(k, u), RFC 7748 (x25519-dalek's byte-oriented function).
///
/// # Safety
/// The three pointers are valid for 32 bytes and `out` overlaps neither input.
#[no_mangle]
pub unsafe extern "C" fn base_x25519(out: *mut [u8; 32], k: *const [u8; 32], u: *const [u8; 32]) {
    *out = x25519_dalek::x25519(*k, *u);
}
