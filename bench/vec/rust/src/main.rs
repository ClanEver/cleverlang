// bench/vec/run.sh: the work of bench/vec/vec.clv on Vec, String and BTreeMap.
// Usage: vec_bench OP N REPS; prints `OP N result best_seconds`.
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

struct Rec {
    k: u64,
    v: u64,
    w: u32,
}

fn recs(n: u64) -> Vec<Rec> {
    let mut b = Vec::new();
    for i in 0..n {
        b.push(Rec { k: mix(i.wrapping_mul(GOLDEN)), v: i, w: i as u32 });
    }
    b
}

fn strs(n: u64) -> Vec<String> {
    let mut b = Vec::new();
    for i in 0..n {
        b.push(format!("s{}", mix(i.wrapping_mul(GOLDEN)) % 1000000007));
    }
    b
}

fn key(i: u64, m: u64) -> String {
    format!("k{}", mix(i.wrapping_mul(GOLDEN)) % m)
}

fn groups(n: u64) -> BTreeMap<String, Vec<u64>> {
    let mut m: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    let g = n / 4 + 1;
    for i in 0..n {
        m.entry(key(i, g)).or_default().push(i);
    }
    m
}

fn run(op: &str, n: u64) -> u64 {
    match op {
        "recPush" => {
            let b = recs(n);
            (b.len() as u64).wrapping_add(b[(n / 2) as usize].k)
        }
        "recIter" => {
            let b = recs(n);
            let mut s = 0u64;
            for _ in 0..10 {
                for x in black_box(&b).iter() {
                    s = s.wrapping_add(x.k ^ x.v).wrapping_add(x.w as u64);
                }
            }
            s
        }
        "recSort" => {
            let mut b = recs(n);
            b.sort_by(|x, y| x.k.cmp(&y.k));
            b[0].v.wrapping_add(b[(n / 2) as usize].v.wrapping_mul(3)).wrapping_add(b[(n - 1) as usize].v.wrapping_mul(7))
        }
        "strPush" => {
            let b = strs(n);
            (b.len() as u64).wrapping_add(b[(n / 2) as usize].len() as u64)
        }
        "strSort" => {
            let mut b = strs(n);
            b.sort();
            (b[0].len() as u64)
                .wrapping_add((b[(n / 2) as usize].len() as u64).wrapping_mul(3))
                .wrapping_add(b[(n - 1) as usize].as_bytes()[1] as u64)
        }
        "mapInsert" => groups(n).len() as u64,
        "mapLookup" => {
            let m = groups(n);
            let g = n / 4 + 1;
            let mut s = 0u64;
            for i in 0..n {
                let k = key(i.wrapping_add(7), g + g / 3);
                if let Some(v) = m.get(&k) {
                    s = s.wrapping_add(v.len() as u64);
                }
            }
            s
        }
        "u64Push" => {
            let mut b: Vec<u64> = Vec::new();
            for i in 0..n { b.push(i.wrapping_mul(GOLDEN)); }
            (b.len() as u64).wrapping_add(b[(n / 2) as usize])
        }
        "bytePush" => {
            let mut b: Vec<u8> = Vec::new();
            for i in 0..n { b.push((i.wrapping_mul(GOLDEN) >> 56) as u8); }
            (b.len() as u64).wrapping_add(b[(n / 2) as usize] as u64)
        }
        "capPush" => {
            let mut b: Vec<u64> = Vec::with_capacity(n as usize);
            for i in 0..n { b.push(i.wrapping_mul(GOLDEN)); }
            (b.len() as u64).wrapping_add(b[(n / 2) as usize])
        }
        _ => panic!("unknown op {op}"),
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let op = &a[1];
    let n: u64 = a[2].parse().unwrap();
    let reps: u32 = a[3].parse().unwrap();
    let mut best = f64::MAX;
    let mut r = 0;
    for _ in 0..reps {
        let t0 = Instant::now();
        r = black_box(run(op, black_box(n)));
        let t = t0.elapsed().as_secs_f64();
        if t < best {
            best = t;
        }
    }
    println!("{op} {n} {r} {best:.6}");
}
