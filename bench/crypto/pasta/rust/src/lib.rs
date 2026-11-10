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
