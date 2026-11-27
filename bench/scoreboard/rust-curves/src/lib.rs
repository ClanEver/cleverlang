//! Competitors for the curve rows of bench/scoreboard.py, behind the C signatures of the
//! Clever exports in lib/crypto/ecdsa.clvr and lib/crypto/bls12381.clvr, so one driver
//! (../curve.c) times every implementation:
//!
//!   bool ECDH(uint8_t out[32], const uint8_t d[32], const uint8_t *pub, uint32_t len);
//!   bool PAIR(uint64_t out[72], const uint8_t g1[97], const uint8_t g2[193]);
//!
//! * RustCrypto k256 0.13.4 and p256 0.13.2 (`ecdh::diffie_hellman`: SEC 1 decoding, the
//!   constant-time variable-base multiplication, the x coordinate);
//! * AWS-LC 0.47 (`EC_POINT_oct2point` + `EC_POINT_mul` + the affine x), its fastest
//!   deployed code for the curve (s2n-bignum / nistz assembly for P-256);
//! * blst 0.3.16 with its assembly: `blst_miller_loop` + `blst_final_exp` on points from
//!   `blst_p1_deserialize` / `blst_p2_deserialize` (on-curve checks, as the Clever export).

use core::slice;

unsafe fn ecdh_k256(out: *mut u8, d: *const u8, pub_: *const u8, len: u32) -> bool {
    let Ok(pk) = k256::PublicKey::from_sec1_bytes(slice::from_raw_parts(pub_, len as usize)) else {
        return false;
    };
    let Ok(sk) = k256::SecretKey::from_slice(slice::from_raw_parts(d, 32)) else {
        return false;
    };
    let ss = k256::ecdh::diffie_hellman(sk.to_nonzero_scalar(), pk.as_affine());
    slice::from_raw_parts_mut(out, 32).copy_from_slice(ss.raw_secret_bytes());
    true
}

unsafe fn ecdh_p256(out: *mut u8, d: *const u8, pub_: *const u8, len: u32) -> bool {
    let Ok(pk) = p256::PublicKey::from_sec1_bytes(slice::from_raw_parts(pub_, len as usize)) else {
        return false;
    };
    let Ok(sk) = p256::SecretKey::from_slice(slice::from_raw_parts(d, 32)) else {
        return false;
    };
    let ss = p256::ecdh::diffie_hellman(sk.to_nonzero_scalar(), pk.as_affine());
    slice::from_raw_parts_mut(out, 32).copy_from_slice(ss.raw_secret_bytes());
    true
}

/// # Safety
/// `out` and `d` are valid for 32 bytes, `pub_` for `len`.
#[no_mangle]
pub unsafe extern "C" fn rs_k256_ecdh(out: *mut u8, d: *const u8, pub_: *const u8, len: u32) -> bool {
    ecdh_k256(out, d, pub_, len)
}

/// # Safety
/// `out` and `d` are valid for 32 bytes, `pub_` for `len`.
#[no_mangle]
pub unsafe extern "C" fn rs_p256_ecdh(out: *mut u8, d: *const u8, pub_: *const u8, len: u32) -> bool {
    ecdh_p256(out, d, pub_, len)
}

unsafe fn awslc_ecdh(nid: i32, out: *mut u8, d: *const u8, pub_: *const u8, len: u32) -> bool {
    use aws_lc_sys::*;
    let group = EC_GROUP_new_by_curve_name(nid); // static groups: not freed
    let q = EC_POINT_new(group);
    let r = EC_POINT_new(group);
    let k = BN_bin2bn(d, 32, core::ptr::null_mut());
    let x = BN_new();
    let ok = EC_POINT_oct2point(group, q, pub_, len as usize, core::ptr::null_mut()) == 1
        && EC_POINT_mul(group, r, core::ptr::null(), q, k, core::ptr::null_mut()) == 1
        && EC_POINT_get_affine_coordinates_GFp(group, r, x, core::ptr::null_mut(), core::ptr::null_mut()) == 1
        && BN_bn2bin_padded(out, 32, x) == 1;
    BN_free(x);
    BN_free(k);
    EC_POINT_free(r);
    EC_POINT_free(q);
    ok
}

/// # Safety
/// As `rs_k256_ecdh`.
#[no_mangle]
pub unsafe extern "C" fn awslc_k256_ecdh(out: *mut u8, d: *const u8, pub_: *const u8, len: u32) -> bool {
    awslc_ecdh(aws_lc_sys::NID_secp256k1 as i32, out, d, pub_, len)
}

/// # Safety
/// As `rs_k256_ecdh`.
#[no_mangle]
pub unsafe extern "C" fn awslc_p256_ecdh(out: *mut u8, d: *const u8, pub_: *const u8, len: u32) -> bool {
    awslc_ecdh(aws_lc_sys::NID_X9_62_prime256v1 as i32, out, d, pub_, len)
}

/// e(P, Q) for P = g1 (SEC 1 uncompressed, 97 bytes) and Q = g2 (04 || x.c1 || x.c0 ||
/// y.c1 || y.c0, 193 bytes), as the 72 words of the 12 Fp coefficients (plain, little-
/// endian limbs) in the tower's order c0.c0.c0, c0.c0.c1, c0.c1.c0, ..., c1.c2.c1.
///
/// # Safety
/// `out` is valid for 72 words, `g1` for 97 bytes, `g2` for 193.
#[no_mangle]
pub unsafe extern "C" fn blst_pair(out: *mut u64, g1: *const u8, g2: *const u8) -> bool {
    use blst::*;
    let mut a = blst_p1_affine::default();
    let mut b = blst_p2_affine::default();
    if *g1 != 4 || *g2 != 4 {
        return false;
    }
    if blst_p1_deserialize(&mut a, g1.add(1)) != BLST_ERROR::BLST_SUCCESS
        || blst_p2_deserialize(&mut b, g2.add(1)) != BLST_ERROR::BLST_SUCCESS
    {
        return false;
    }
    let mut f = blst_fp12::default();
    blst_miller_loop(&mut f, &b, &a);
    let ml = f;
    blst_final_exp(&mut f, &ml);
    let mut i = 0;
    for c in 0..2 {
        for k in 0..3 {
            for j in 0..2 {
                blst_uint64_from_fp(out.add(6 * i), &f.fp6[c].fp2[k].fp[j]);
                i += 1;
            }
        }
    }
    true
}
