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

/// Ed25519 verification.
///
/// # Safety
/// `pk` is valid for 32 bytes, `sig` for 64 and `msg` for `len`.
#[no_mangle]
pub unsafe extern "C" fn awslc_ed25519_verify(pk: *const u8, sig: *const u8, msg: *const u8, len: u64) -> bool {
    aws_lc_sys::ED25519_verify(msg, len as usize, sig, pk) == 1
}

// AWS-LC on Linux recognises only Arm Neoverse cores by MIDR (cpu_aarch64_linux.c), so on
// an Apple core under Linux (the OrbStack VM reports MIDR 0x610f0000, implementer Apple)
// it never sets ARMV8_APPLE_M and runs s2n-bignum's non-`_alt` code; on macOS
// (cpu_aarch64_apple.c) it sets the bit and runs `_alt`, the faster code on these cores.
// The `awslcalt_` exports set the bit after AWS-LC's own capability probe, so that Linux
// runs what macOS runs on the same cores.
extern "C" {
    static mut aws_lc_0_47_0_OPENSSL_armcap_P: u32;
}
const ARMV8_APPLE_M: u32 = 1 << 13;

fn force_alt() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| unsafe {
        // the first call runs the probe (it would overwrite a bit set before it)
        let (mut o, k, u) = ([0u8; 32], [9u8; 32], [9u8; 32]);
        aws_lc_sys::X25519(o.as_mut_ptr(), k.as_ptr(), u.as_ptr());
        let p = std::ptr::addr_of_mut!(aws_lc_0_47_0_OPENSSL_armcap_P);
        p.write_volatile(p.read_volatile() | ARMV8_APPLE_M);
    });
}

/// `awslc_x25519` with s2n-bignum's `_alt` code (see `force_alt`).
///
/// # Safety
/// As `awslc_x25519`.
#[no_mangle]
pub unsafe extern "C" fn awslcalt_x25519(out: *mut u8, k: *const u8, u: *const u8) {
    force_alt();
    aws_lc_sys::X25519(out, k, u);
}

/// `awslc_ed25519_verify` with s2n-bignum's `_alt` code (see `force_alt`).
///
/// # Safety
/// As `awslc_ed25519_verify`.
#[no_mangle]
pub unsafe extern "C" fn awslcalt_ed25519_verify(pk: *const u8, sig: *const u8, msg: *const u8, len: u64) -> bool {
    force_alt();
    aws_lc_sys::ED25519_verify(msg, len as usize, sig, pk) == 1
}
