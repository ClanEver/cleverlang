// SPEC-v3 §4.8: a Rust host of tests/interop/interop.clvr, written against the declarations
// that `clever rust` prints (included below as `interop.rs`; its `const` assertions check the
// layouts when this file compiles). Every expected value is computed here by hand; prints
// `rust: N checks ok` or panics.
mod interop;
use interop::*;

fn main() {
    let mut checks = 0;
    let mut check = |c: bool, what: &str| {
        assert!(c, "rust: check failed: {what}");
        checks += 1;
    };
    unsafe {
        let p = Point { x: 3, y: 4 };
        check(norm1(&p) == 7, "norm1");
        let mut q = Point { x: 5, y: 6 };
        let mut r = Point { x: 0, y: 0 };
        scale(&mut r, &mut q, 10);
        check(r == Point { x: 50, y: 60 }, "scale");
        let mut m = Mixed { flag: true, small: 255, wide: 1u128 << 100, p: Point { x: 1, y: 2 },
                            arr: [10, 20, 30], s: -5 };
        bump(&mut m);
        check(m == Mixed { flag: false, small: 0, wide: 1u128 << 101, p: Point { x: 2, y: 1 },
                           arr: [30, 20, 10], s: -6 }, "bump");
        let xs: [u32; 5] = [1, 2, 3, 4, u32::MAX];
        check(total(xs.as_ptr(), 5) == 10 + u32::MAX as u64, "total");
        check(widen((1u128 << 64) + 1, 3) == (3u128 << 64) + 3, "widen");
        check(negate(-9) == 9 && negate(i64::MAX) == -i64::MAX, "negate");
        let dm = divmod(17, 5);
        check(dm.r0 == 3 && dm.r1 == 2, "divmod");
        let b = clv_bytes_new(6);
        std::ptr::copy_nonoverlapping(b"banana".as_ptr(), clv_bytes_data(b), 6);
        check(count(b, b'a') == 3, "count");
        let rb = ramp(300);
        let s = std::slice::from_raw_parts(clv_bytes_data(rb), clv_bytes_len(rb) as usize);
        check(s.len() == 300 && s[0] == 0 && s[255] == 255 && s[299] == 43, "ramp");
        clv_drop(rb);
    }
    println!("rust: {checks} checks ok");
}
