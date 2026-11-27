//! Rust baselines with the C signatures of the Clever exports in lib/crypto/x25519.clvr and
//! lib/crypto/ed25519.clvr, so one driver (../driver.c) times every implementation.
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

/// RFC 8032 Ed25519 verification (ed25519-dalek's `Verifier::verify`: decode the key,
/// check s < L, compare the encoding of [s]B - [k]A with R).
///
/// # Safety
/// `pk` is valid for 32 bytes, `sig` for 64 and `msg` for `len`.
#[no_mangle]
pub unsafe extern "C" fn base_ed25519_verify(
    pk: *const [u8; 32],
    sig: *const [u8; 64],
    msg: *const u8,
    len: u64,
) -> bool {
    use ed25519_dalek::Verifier;
    let Ok(key) = ed25519_dalek::VerifyingKey::from_bytes(&*pk) else {
        return false;
    };
    let sig = ed25519_dalek::Signature::from_bytes(&*sig);
    key.verify(core::slice::from_raw_parts(msg, len as usize), &sig).is_ok()
}
