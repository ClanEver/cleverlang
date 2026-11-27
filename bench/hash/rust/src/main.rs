// bench/hash (SPEC-v3 §17.11): the hashers Clever's FoldHasher and SipHasher compete with, on
// the same work as bench/hash/hash.clvr: `bytes LEN COUNT` hashes COUNT windows of LEN bytes
// of a 4 KiB + LEN buffer (window i at (i * 61) & 4095) as a `[u8]` key (the length prefix,
// then the bytes, as `Hash for [u8]` writes them); `u64 COUNT` hashes the keys i * golden.
// Every hash is summed (independent hashes: the throughput a hash table sees). The keys are
// not hidden behind `black_box` (hash.clvr has no such barrier either: both compilers see the
// same loop; the sums keep the work). Prints
// `name sum best_seconds` per hasher (best of REPS).
use std::hash::BuildHasher;
use std::time::Instant;

const GOLDEN: u64 = 0x9E3779B97F4A7C15;

fn input(len: usize) -> Vec<u8> {
    // splitmix64 bytes, as hash.clvr's `input`
    let mut s: u64 = 1;
    let mut v = Vec::with_capacity(4096 + len);
    while v.len() < 4096 + len {
        s = s.wrapping_add(GOLDEN);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^= z >> 31;
        for k in 0..8 {
            if v.len() < 4096 + len { v.push((z >> (8 * k)) as u8); }
        }
    }
    v
}

#[inline(never)]
fn run_bytes<S: BuildHasher>(s: &S, buf: &[u8], len: usize, count: u64) -> u64 {
    let mut acc = 0u64;
    for i in 0..count {
        let off = (i.wrapping_mul(61) & 4095) as usize;
        acc = acc.wrapping_add(s.hash_one(&buf[off..off + len]));
    }
    acc
}

#[inline(never)]
fn run_u64<S: BuildHasher>(s: &S, count: u64) -> u64 {
    let mut acc = 0u64;
    for i in 0..count {
        acc = acc.wrapping_add(s.hash_one(i.wrapping_mul(GOLDEN)));
    }
    acc
}

#[derive(Clone, Default)]
struct Sip24(u64, u64);
impl BuildHasher for Sip24 {
    type Hasher = siphasher::sip::SipHasher24;
    fn build_hasher(&self) -> Self::Hasher { siphasher::sip::SipHasher24::new_with_keys(self.0, self.1) }
}
#[derive(Clone, Default)]
struct Sip13(u64, u64);
impl BuildHasher for Sip13 {
    type Hasher = siphasher::sip::SipHasher13;
    fn build_hasher(&self) -> Self::Hasher { siphasher::sip::SipHasher13::new_with_keys(self.0, self.1) }
}
// std's DefaultHasher (SipHash-1-3) with fixed keys is not constructible; std's RandomState
// is, and it is the same SipHasher13 code.

fn time<F: FnMut() -> u64>(reps: usize, mut f: F) -> (u64, f64) {
    let mut best = f64::MAX;
    let mut r = 0;
    for _ in 0..reps {
        let t = Instant::now();
        r = f();
        best = best.min(t.elapsed().as_secs_f64());
    }
    (r, best)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let op = a[1].as_str();
    if op == "foldhash-core" {
        // foldhash's byte path alone (no length prefix, no sponge): for check_model.py
        use std::hash::Hasher;
        for n in 0..a[2].parse::<usize>().unwrap() {
            let b: Vec<u8> = (0..n).map(|i| (i * 7 + 3) as u8).collect();
            let mut h = foldhash::fast::FixedState::with_seed(12345).build_hasher();
            h.write(&b);
            println!("{} {}", n, h.finish());
        }
        return;
    }
    if op == "foldhash-full" {
        // hash_one of a [u8] (length prefix, then the bytes) and of a u64: for check_model.py
        let s = foldhash::fast::FixedState::with_seed(12345);
        for n in 0..a[2].parse::<usize>().unwrap() {
            let b: Vec<u8> = (0..n).map(|i| (i * 7 + 3) as u8).collect();
            let x = (n as u64).wrapping_mul(GOLDEN);
            println!("{} {} {}", n, s.hash_one(&b[..]), s.hash_one(x));
        }
        return;
    }
    let reps: usize = a[a.len() - 2].parse().unwrap();
    let which = a[a.len() - 1].as_str();
    macro_rules! go {
        ($name:expr, $s:expr) => {{
            if which == "all" || which == $name {
                let s = $s;
                let (r, t) = match op {
                    "bytes" => {
                        let len: usize = a[2].parse().unwrap();
                        let count: u64 = a[3].parse().unwrap();
                        let buf = input(len);
                        time(reps, || run_bytes(&s, &buf, len, count))
                    }
                    _ => {
                        let count: u64 = a[2].parse().unwrap();
                        time(reps, || run_u64(&s, count))
                    }
                };
                println!("{} {} {:.6}", $name, r, t);
            }
        }};
    }
    go!("foldhash-fast", foldhash::fast::FixedState::with_seed(1));
    // foldhash's default (foldhash::HashMap): per-process random shared keys and seed
    go!("foldhash-random", foldhash::fast::RandomState::default());
    go!("foldhash-quality", foldhash::quality::FixedState::with_seed(1));
    go!("ahash", ahash::RandomState::with_seeds(1, 2, 3, 4));
    go!("rapidhash", rapidhash::fast::SeedableState::new(1));
    go!("fxhash", rustc_hash::FxBuildHasher);
    go!("std-sip13", std::collections::hash_map::RandomState::new());
    go!("siphasher13", Sip13(1, 2));
    go!("siphasher24", Sip24(1, 2));
}
