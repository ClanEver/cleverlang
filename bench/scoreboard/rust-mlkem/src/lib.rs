//! ML-KEM-768 (FIPS 203) from libcrux-ml-kem's NEON instantiation (on aarch64; the portable
//! one elsewhere, for bench/wasm_direct's wasm32 build) behind the C signatures of the Clever
//! exports of lib/crypto/mlkem768.clvr (the deterministic `_internal` algorithms: keygen from
//! d || z, encaps from m), for bench/scoreboard/mlkem.c.
#![no_std]
#[cfg(target_arch = "aarch64")]
use libcrux_ml_kem::mlkem768::neon;
#[cfg(not(target_arch = "aarch64"))]
use libcrux_ml_kem::mlkem768::portable as neon;
use libcrux_ml_kem::mlkem768::{MlKem768Ciphertext, MlKem768PrivateKey, MlKem768PublicKey};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

/// # Safety
/// `ek` 1184, `dk` 2400, `d` and `z` 32 valid bytes each.
#[no_mangle]
pub unsafe extern "C" fn rs_mlkem768Keygen(ek: *mut u8, dk: *mut u8, d: *const u8, z: *const u8) {
    let mut seed = [0u8; 64];
    core::ptr::copy_nonoverlapping(d, seed.as_mut_ptr(), 32);
    core::ptr::copy_nonoverlapping(z, seed.as_mut_ptr().add(32), 32);
    let kp = neon::generate_key_pair(seed);
    core::ptr::copy_nonoverlapping(kp.public_key().as_slice().as_ptr(), ek, 1184);
    core::ptr::copy_nonoverlapping(kp.private_key().as_slice().as_ptr(), dk, 2400);
}

/// # Safety
/// `ct` 1088, `ss` 32, `ek` 1184, `m` 32 valid bytes.
#[no_mangle]
pub unsafe extern "C" fn rs_mlkem768Encaps(ct: *mut u8, ss: *mut u8, ek: *const u8, m: *const u8) {
    let pk = MlKem768PublicKey::from(&*(ek as *const [u8; 1184]));
    let (c, k) = neon::encapsulate(&pk, *(m as *const [u8; 32]));
    core::ptr::copy_nonoverlapping(c.as_slice().as_ptr(), ct, 1088);
    core::ptr::copy_nonoverlapping(k.as_ptr(), ss, 32);
}

/// # Safety
/// `ss` 32, `dk` 2400, `ct` 1088 valid bytes.
#[no_mangle]
pub unsafe extern "C" fn rs_mlkem768Decaps(ss: *mut u8, dk: *const u8, ct: *const u8) {
    let sk = MlKem768PrivateKey::from(&*(dk as *const [u8; 2400]));
    let c = MlKem768Ciphertext::from(&*(ct as *const [u8; 1088]));
    let k = neon::decapsulate(&sk, &c);
    core::ptr::copy_nonoverlapping(k.as_ptr(), ss, 32);
}

