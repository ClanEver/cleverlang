use poseidon_wasm_comparison::perm_chain_xor_fast;
fn main() {
    let n: u32 = std::env::args().nth(1).unwrap_or("100000".into()).parse().unwrap();
    let want = perm_chain_xor_fast(n);
    let mut times = vec![];
    let reps: usize = std::env::args().nth(2).unwrap_or("7".into()).parse().unwrap();
    for _ in 0..reps {
        let t = std::time::Instant::now();
        let v = perm_chain_xor_fast(std::hint::black_box(n));
        times.push(t.elapsed().as_secs_f64() * 1e3);
        assert_eq!(want, v);
    }
    times.sort_by(|a,b| a.partial_cmp(b).unwrap());
    println!("R {want}\nTIME {:.6}", times[times.len()/2]);
}
