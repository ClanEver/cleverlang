// bench/map/run.sh: the work of bench/map/map.clvr on std::collections::BTreeMap.
// Usage: map_btree OP N REPS; prints `OP N result best_seconds`. `finsert`, `flookup` and
// `fremove` use the keys of seed 1 + 1000003 k on repetition k (as driver.c) and print the sum
// of the results.
use std::collections::BTreeMap;
use std::hint::black_box;
use std::time::Instant;

#[cfg(feature = "mi")]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

const GOLDEN: u64 = 11400714819323198485;

fn mix(s: u64) -> u64 {
    let mut z = s;
    z = (z ^ (z >> 30)).wrapping_mul(13787848793156543929);
    z = (z ^ (z >> 27)).wrapping_mul(10723151780598845931);
    z ^ (z >> 31)
}

fn build(n: u64, seed: u64) -> BTreeMap<u64, u64> {
    let mut m = BTreeMap::new();
    for i in 0..n {
        m.insert(mix(seed.wrapping_add(i.wrapping_mul(GOLDEN))), i);
    }
    m
}

fn fresh(op: &str, n: u64, seed: u64) -> u64 {
    match op {
        "finsert" => build(n, seed).len() as u64,
        "flookup" => {
            let m = build(n, seed);
            let mut hits = 0;
            for i in 0..n {
                let k = if i % 2 == 0 { mix(seed.wrapping_add(i.wrapping_mul(GOLDEN))) } else { mix(seed.wrapping_add(7).wrapping_add(i.wrapping_mul(GOLDEN))) };
                if m.contains_key(&k) { hits += 1; }
            }
            hits
        }
        "fremove" => {
            let mut m = build(n, seed);
            let mut i = n;
            while i > 0 {
                i -= 1;
                let k = mix(seed.wrapping_add((i.wrapping_mul(7919) % n).wrapping_mul(GOLDEN)));
                m.remove(&k);
            }
            m.len() as u64
        }
        _ => panic!("unknown op"),
    }
}

fn run(op: &str, n: u64) -> u64 {
    match op {
        "insert" => build(n, 1).len() as u64,
        "lookup" => {
            let m = build(n, 1);
            let mut hits = 0;
            for i in 0..n {
                let k = if i % 2 == 0 { mix(1u64.wrapping_add(i.wrapping_mul(GOLDEN))) } else { mix(2u64.wrapping_add(i.wrapping_mul(GOLDEN))) };
                if m.contains_key(&k) { hits += 1; }
            }
            hits
        }
        "remove" => {
            let mut m = build(n, 1);
            let mut i = n;
            while i > 0 {
                i -= 1;
                let k = mix(1u64.wrapping_add((i.wrapping_mul(7919) % n).wrapping_mul(GOLDEN)));
                m.remove(&k);
            }
            m.len() as u64
        }
        "iterate" => {
            let m = build(n, 1);
            let mut s = 0u64;
            for _ in 0..10 {
                for (k, v) in m.iter() { s = s.wrapping_add(k ^ v); }
            }
            s
        }
        _ => panic!("unknown op"),
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let op = a[1].as_str();
    let n: u64 = a[2].parse().unwrap();
    let reps: usize = a[3].parse().unwrap();
    let mut best = f64::MAX;
    let mut r = 0;
    for k in 0..reps {
        let seed = 1 + (k as u64) * 1000003;
        let t0 = Instant::now();
        if op.starts_with('f') {
            r += black_box(fresh(op, black_box(n), seed));
        } else {
            r = black_box(run(op, black_box(n)));
        }
        let t = t0.elapsed().as_secs_f64();
        if t < best { best = t; }
    }
    println!("{} {} {} {:.6}", op, n, r, best);
}
