// bench/hashmap/run.sh: the work of bench/hashmap/hashmap.clvr on std::collections::HashMap
// (hashbrown) with three hashers. Usage: hashmap_bench OP N REPS HASHER (sip: the default
// RandomState, SipHash-1-3; fold: foldhash::fast::FixedState; ahash: ahash::RandomState;
// fx: rustc_hash::FxBuildHasher; hb: the hashbrown crate's own HashMap with its default
// foldhash, the newest hashbrown rather than the one std vendors);
// prints `OP N result best_seconds`.
use std::collections::HashMap;
use std::hash::BuildHasher;
use std::hint::black_box;
use std::time::Instant;

const GOLDEN: u64 = 11400714819323198485;

fn mix(s: u64) -> u64 {
    let mut z = s;
    z = (z ^ (z >> 30)).wrapping_mul(13787848793156543929);
    z = (z ^ (z >> 27)).wrapping_mul(10723151780598845931);
    z ^ (z >> 31)
}

fn key16(x: u64) -> Vec<u8> {
    let mut v = Vec::with_capacity(16);
    v.extend_from_slice(&x.to_le_bytes());
    v.extend_from_slice(&(x ^ GOLDEN).to_le_bytes());
    v
}

macro_rules! work {
    ($Map:ident, $build:ident, $run:ident) => {
fn $build<S: BuildHasher + Clone>(n: u64, seed: u64, s: &S) -> $Map<u64, u64, S> {
    let mut m = $Map::with_hasher(s.clone());
    for i in 0..n {
        m.insert(mix(seed.wrapping_add(i.wrapping_mul(GOLDEN))), i);
    }
    m
}

fn $run<S: BuildHasher + Clone>(op: &str, n: u64, s: &S) -> u64 {
    let build = $build::<S>;
    match op {
        "insert" => build(n, 1, s).len() as u64,
        "lookup" => {
            let m = build(n, 1, s);
            let mut hits = 0;
            for i in 0..n {
                let k = if i % 2 == 0 { mix(1u64.wrapping_add(i.wrapping_mul(GOLDEN))) } else { mix(2u64.wrapping_add(i.wrapping_mul(GOLDEN))) };
                if m.contains_key(&k) { hits += 1; }
            }
            hits
        }
        "remove" => {
            let mut m = build(n, 1, s);
            let mut i = n;
            while i > 0 {
                i -= 1;
                m.remove(&mix(1u64.wrapping_add(((i.wrapping_mul(7919)) % n).wrapping_mul(GOLDEN))));
            }
            m.len() as u64
        }
        "iterate" => {
            let m = build(n, 1, s);
            let mut t = 0u64;
            for _ in 0..10 {
                for (k, v) in m.iter() { t = t.wrapping_add(k ^ v); }
            }
            t
        }
        "reserved" => {
            let mut m: $Map<u64, u64, S> = $Map::with_capacity_and_hasher(n as usize, s.clone());
            for i in 0..n { m.insert(mix(1u64.wrapping_add(i.wrapping_mul(GOLDEN))), i); }
            m.len() as u64
        }
        "bytes" => {
            let mut m: $Map<Vec<u8>, u64, S> = $Map::with_hasher(s.clone());
            for i in 0..n { m.insert(key16(mix(1u64.wrapping_add(i.wrapping_mul(GOLDEN)))), i); }
            let mut hits = 0;
            for i in 0..n {
                let k = if i % 2 == 0 { mix(1u64.wrapping_add(i.wrapping_mul(GOLDEN))) } else { mix(2u64.wrapping_add(i.wrapping_mul(GOLDEN))) };
                if m.contains_key(&key16(k)) { hits += 1; }
            }
            hits
        }
        _ => panic!("unknown op"),
    }
}
    };
}

type StdMap<K, V, S> = HashMap<K, V, S>;
type HbMap<K, V, S> = hashbrown::HashMap<K, V, S>;
work!(StdMap, build_std, run);
work!(HbMap, build_hb, run_hb);

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let op = a[1].as_str();
    let n: u64 = a[2].parse().unwrap();
    let reps: usize = a[3].parse().unwrap();
    let hasher = a[4].as_str();
    let mut best = f64::MAX;
    let mut r = 0;
    for _ in 0..reps {
        let t0 = Instant::now();
        r = match hasher {
            "sip" => run(op, black_box(n), &std::collections::hash_map::RandomState::new()),
            "fold" => run(op, black_box(n), &foldhash::fast::FixedState::default()),
            "ahash" => run(op, black_box(n), &ahash::RandomState::new()),
            "fx" => run(op, black_box(n), &rustc_hash::FxBuildHasher),
            "hb" => run_hb(op, black_box(n), &hashbrown::DefaultHashBuilder::default()),
            "hbfx" => run_hb(op, black_box(n), &rustc_hash::FxBuildHasher),
            _ => panic!("unknown hasher"),
        };
        let t = t0.elapsed().as_secs_f64();
        if t < best { best = t; }
        black_box(r);
    }
    println!("{} {} {} {:.6}", op, n, r, best);
}
