//! C-ABI wrappers around zakura-pasta-curves 4.0.0, the field and curve code Zakura's Halo 2
//! verifier runs on this machine (on aarch64 its field multiply and square are hand-written
//! assembly). Field inputs and outputs are canonical little-endian limbs, not Montgomery form.
use ff::{Field, PrimeField};
use pasta_curves::{Fp, Fq};

macro_rules! field_abi {
    ($F:ident, $load:ident, $store:ident, $mul:ident, $sq:ident, $add:ident, $sub:ident,
     $chain:ident, $sqchain:ident, $tput:ident) => {
        fn $load(p: *const u64) -> $F {
            let l = unsafe { std::slice::from_raw_parts(p, 4) };
            let mut b = [0u8; 32];
            for i in 0..4 {
                b[8 * i..8 * i + 8].copy_from_slice(&l[i].to_le_bytes());
            }
            Option::from($F::from_repr(b)).expect("canonical input")
        }
        fn $store(p: *mut u64, x: $F) {
            let b = x.to_repr();
            let l = unsafe { std::slice::from_raw_parts_mut(p, 4) };
            for i in 0..4 {
                l[i] = u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
            }
        }
        #[no_mangle]
        pub extern "C" fn $mul(o: *mut u64, a: *const u64, b: *const u64) { $store(o, $load(a) * $load(b)) }
        #[no_mangle]
        pub extern "C" fn $sq(o: *mut u64, a: *const u64) { $store(o, Field::square(&$load(a))) }
        #[no_mangle]
        pub extern "C" fn $add(o: *mut u64, a: *const u64, b: *const u64) { $store(o, $load(a) + $load(b)) }
        #[no_mangle]
        pub extern "C" fn $sub(o: *mut u64, a: *const u64, b: *const u64) { $store(o, $load(a) - $load(b)) }
        #[no_mangle]
        pub extern "C" fn $chain(x: *mut u64, y: *const u64, n: u32) {
            let (mut a, b) = ($load(x), $load(y));
            for _ in 0..n { a = a * b; }
            $store(x, a)
        }
        #[no_mangle]
        pub extern "C" fn $sqchain(x: *mut u64, n: u32) {
            let mut a = $load(x);
            for _ in 0..n { a = Field::square(&a); }
            $store(x, a)
        }
        #[no_mangle]
        pub extern "C" fn $tput(x: *mut u64, y: *const u64, n: u32) {
            let m = $load(y);
            let (mut a, mut b, mut c, mut d) =
                unsafe { ($load(x), $load(x.add(4)), $load(x.add(8)), $load(x.add(12))) };
            for _ in 0..n { a = a * m; b = b * m; c = c * m; d = d * m; }
            unsafe { $store(x, a); $store(x.add(4), b); $store(x.add(8), c); $store(x.add(12), d); }
        }
    };
}

field_abi!(Fp, load_p, store_p, rs_fp_mul, rs_fp_sq, rs_fp_add, rs_fp_sub,
           rs_fp_mul_chain, rs_fp_sq_chain, rs_fp_mul_tput);
field_abi!(Fq, load_q, store_q, rs_fq_mul, rs_fq_sq, rs_fq_add, rs_fq_sub,
           rs_fq_mul_chain, rs_fq_sq_chain, rs_fq_mul_tput);

// ---------------------------------------------------------------------------------------
// Vesta multi-scalar multiplication: Zakura's path (CurveExt::try_multiexp_vartime, the
// GLV backend halo2's best_multiexp takes first). Points are affine (x, y) as eight
// canonical limbs; scalars are canonical Fp limbs. Threads: RAYON_NUM_THREADS.

use group::{Curve, Group};
use pasta_curves::arithmetic::{CurveAffine, CurveExt};
use pasta_curves::vesta;

fn load_point(p: *const u64) -> vesta::Affine {
    let x = load_q(p);
    let y = load_q(unsafe { p.add(4) });
    Option::from(vesta::Affine::from_xy(x, y)).expect("point on the curve")
}

/// n points [s_i] G for s_i drawn from a 64-bit seeded generator (deterministic).
#[no_mangle]
pub extern "C" fn rs_vesta_points(out: *mut u64, n: usize, seed: u64) {
    let mut s = seed;
    let mut next = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    let pts: Vec<vesta::Point> = (0..n)
        .map(|_| vesta::Point::generator() * Fp::from_raw([next(), next(), next(), next() >> 2]))
        .collect();
    let mut aff = vec![vesta::Point::identity().to_affine(); n];
    vesta::Point::batch_normalize(&pts, &mut aff);
    for (i, a) in aff.iter().enumerate() {
        let c = a.coordinates().unwrap();
        store_q(unsafe { out.add(8 * i) }, *c.x());
        store_q(unsafe { out.add(8 * i + 4) }, *c.y());
    }
}

/// out = sum s_i P_i (affine); returns 1 if the sum is the identity (out untouched).
#[no_mangle]
pub extern "C" fn rs_vesta_msm(out: *mut u64, points: *const u64, scalars: *const u64, n: usize) -> u32 {
    let bases: Vec<vesta::Affine> = (0..n).map(|i| load_point(unsafe { points.add(8 * i) })).collect();
    let coeffs: Vec<Fp> = (0..n).map(|i| load_p(unsafe { scalars.add(4 * i) })).collect();
    rs_vesta_msm_prepared(out, &bases, &coeffs)
}

fn rs_vesta_msm_prepared(out: *mut u64, bases: &[vesta::Affine], coeffs: &[Fp]) -> u32 {
    let r = vesta::Point::try_multiexp_vartime(coeffs, bases)
        .unwrap_or_else(|| bases.iter().zip(coeffs).fold(vesta::Point::identity(), |a, (b, c)| a + *b * c));
    if bool::from(r.is_identity()) { return 1; }
    let c = r.to_affine().coordinates().unwrap();
    store_q(out, *c.x());
    store_q(unsafe { out.add(4) }, *c.y());
    0
}

/// Times `reps` MSMs on already-converted inputs (no conversion inside the timed loop);
/// returns nanoseconds per MSM and writes the last result.
#[no_mangle]
pub extern "C" fn rs_vesta_msm_bench(out: *mut u64, points: *const u64, scalars: *const u64, n: usize, reps: u32) -> f64 {
    let bases: Vec<vesta::Affine> = (0..n).map(|i| load_point(unsafe { points.add(8 * i) })).collect();
    let coeffs: Vec<Fp> = (0..n).map(|i| load_p(unsafe { scalars.add(4 * i) })).collect();
    let t = std::time::Instant::now();
    for _ in 0..reps { rs_vesta_msm_prepared(out, &bases, &coeffs); }
    t.elapsed().as_nanos() as f64 / reps as f64
}

/// Zakura's verifier path for the fixed bases: CurveExt::try_prepare_zero_check over the n
/// points, then the exact MSM on the prepared bases (msm_with_terms_vartime). Preparation is
/// done once, outside the timed loop (Zakura caches it in its params); returns ns per MSM,
/// or -1 if no preparation is available.
#[no_mangle]
pub extern "C" fn rs_vesta_prepared_bench(out: *mut u64, points: *const u64, scalars: *const u64, n: usize, reps: u32) -> f64 {
    let bases: Vec<vesta::Affine> = (0..n).map(|i| load_point(unsafe { points.add(8 * i) })).collect();
    let coeffs: Vec<Fp> = (0..n).map(|i| load_p(unsafe { scalars.add(4 * i) })).collect();
    let Some(prep) = vesta::Point::try_prepare_zero_check(&bases) else { return -1.0 };
    let mut r = vesta::Point::identity();
    let t = std::time::Instant::now();
    for _ in 0..reps { r = prep.multiexp_with_terms_vartime(&coeffs, &[]); }
    let ns = t.elapsed().as_nanos() as f64 / reps as f64;
    if !bool::from(r.is_identity()) {
        let c = r.to_affine().coordinates().unwrap();
        store_q(out, *c.x());
        store_q(unsafe { out.add(4) }, *c.y());
    }
    ns
}

/// One MSM between two calls of `mark` (bench/crypto/pasta/one.c raises SIGUSR1 there, so
/// bench/crypto/pasta/icount.c counts only the MSM). Inputs are converted before the first
/// mark, and preparation (`prepared` != 0: Zakura's fixed-base path) too. The MSM runs in a
/// one-thread rayon pool that uses the calling thread, so a tracer of that thread sees all
/// of its instructions. Returns 1 if the sum is the identity.
#[no_mangle]
pub extern "C" fn rs_vesta_msm_marked(out: *mut u64, points: *const u64, scalars: *const u64,
                                      n: usize, prepared: u32, mark: extern "C" fn()) -> u32 {
    let bases: Vec<vesta::Affine> = (0..n).map(|i| load_point(unsafe { points.add(8 * i) })).collect();
    let coeffs: Vec<Fp> = (0..n).map(|i| load_p(unsafe { scalars.add(4 * i) })).collect();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(1).use_current_thread().build()
        .expect("one-thread pool");
    let r = pool.install(|| {
        if prepared != 0 {
            let prep = vesta::Point::try_prepare_zero_check(&bases).expect("prepared path");
            mark();
            let r = prep.multiexp_with_terms_vartime(&coeffs, &[]);
            mark();
            r
        } else {
            mark();
            let r = vesta::Point::try_multiexp_vartime(&coeffs, &bases).expect("GLV path");
            mark();
            r
        }
    });
    if bool::from(r.is_identity()) { return 1; }
    let c = r.to_affine().coordinates().unwrap();
    store_q(out, *c.x());
    store_q(unsafe { out.add(4) }, *c.y());
    0
}
