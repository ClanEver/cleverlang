// bench/vec/run.sh: the work of bench/vec/vec.clvr on Vec, String and BTreeMap.
// Usage: vec_bench OP N REPS; prints `OP N result best_seconds best_cycles`.
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, VecDeque};
use std::hint::black_box;
use std::time::Instant;
use voracious_radix_sort::{RadixSort, Radixable};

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

#[derive(Copy, Clone, Debug)]
struct Rec {
    k: u64,
    v: u64,
    w: u32,
}

// voracious_radix_sort sorts a struct by the key its Radixable impl names
impl PartialOrd for Rec {
    fn partial_cmp(&self, other: &Rec) -> Option<std::cmp::Ordering> {
        self.k.partial_cmp(&other.k)
    }
}
impl PartialEq for Rec {
    fn eq(&self, other: &Self) -> bool {
        self.k == other.k
    }
}
impl Radixable<u64> for Rec {
    type Key = u64;
    #[inline]
    fn key(&self) -> Self::Key {
        self.k
    }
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

fn u64s(n: u64) -> Vec<u64> {
    let mut b = Vec::new();
    for i in 0..n {
        b.push(mix(i.wrapping_mul(GOLDEN)));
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
        "recSortU" => {
            let mut b = recs(n);
            b.sort_unstable_by(|x, y| x.k.cmp(&y.k));
            b[0].v.wrapping_add(b[(n / 2) as usize].v.wrapping_mul(3)).wrapping_add(b[(n - 1) as usize].v.wrapping_mul(7))
        }
        "u64Sort" | "u64SortU" | "dupSort" => {
            let mut b: Vec<u64> = if op == "dupSort" {
                let m = n / 16 + 1;
                (0..n).map(|i| mix(i.wrapping_mul(GOLDEN)) % m).collect::<Vec<_>>()
            } else {
                u64s(n)
            };
            if op == "u64SortU" { b.sort_unstable() } else { b.sort() }
            b[0].wrapping_add(b[(n / 2) as usize].wrapping_mul(3)).wrapping_add(b[(n - 1) as usize].wrapping_mul(7))
        }
        "strSortU" => {
            let mut b = strs(n);
            b.sort_unstable();
            (b[0].len() as u64)
                .wrapping_add((b[(n / 2) as usize].len() as u64).wrapping_mul(3))
                .wrapping_add(b[(n - 1) as usize].as_bytes()[1] as u64)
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
        "mixPush" => {
            let b = u64s(n);
            (b.len() as u64).wrapping_add(b[(n / 2) as usize])
        }
        "binSearch" => {
            let mut b = Vec::new();
            for i in 0..n {
                b.push(3 * i);
            }
            let b = black_box(b);
            let mut s = 0u64;
            for i in 0..n {
                let x = mix(i.wrapping_mul(GOLDEN)) % (3 * n);
                // binarySearch gives the first equal element: partition_point, then a compare
                let lo = b.partition_point(|&y| y < x);
                if lo < b.len() && b[lo] == x { s = s.wrapping_add(lo as u64) } else { s = s.wrapping_add(1) }
                s = s.wrapping_add(b.partition_point(|&y| y <= x) as u64);
            }
            s
        }
        "extend" => {
            let a = u64s(n);
            let mut b = Vec::new();
            for _ in 0..4 {
                b.extend_from_slice(black_box(&a));
            }
            (b.len() as u64).wrapping_add(b[(n / 2) as usize]).wrapping_add(b[(4 * n - 1) as usize])
        }
        "retain" => {
            let mut b = u64s(n);
            b.retain(|&x| x % 2 == 0);
            (b.len() as u64).wrapping_add(b[b.len() / 2])
        }
        "dedup" => {
            let mut b = Vec::new();
            for i in 0..n {
                b.push(mix((i / 4).wrapping_mul(GOLDEN)));
            }
            b.dedup();
            (b.len() as u64).wrapping_add(b[b.len() / 2])
        }
        "insRem" => {
            let mut b = u64s(n);
            let mut s = 0u64;
            for i in 0..100u64 {
                let p = mix(i) % (b.len() as u64 + 1);
                b.insert(p as usize, i);
            }
            for i in 0..100u64 {
                let p = mix(i.wrapping_add(1000)) % b.len() as u64;
                s = s.wrapping_add(b.remove(p as usize));
            }
            s.wrapping_add(b.len() as u64).wrapping_add(b[(n / 2) as usize])
        }
        "deque" => {
            let mut d = VecDeque::new();
            let mut s = 0u64;
            for i in 0..n {
                d.push_back(i);
                d.push_back(mix(i));
                s = s.wrapping_add(d.pop_front().unwrap_or(0));
                if i % 8 == 0 {
                    d.push_front(i.wrapping_mul(3));
                    s ^= d.pop_back().unwrap_or(0);
                }
            }
            s.wrapping_add(d.len() as u64)
        }
        "heap" => {
            let mut h = BinaryHeap::new();
            for i in 0..n {
                h.push(Reverse(mix(i.wrapping_mul(GOLDEN))));
            }
            let mut s = 0u64;
            let mut k = 0u64;
            while let Some(Reverse(x)) = h.pop() {
                k += 1;
                s = s.wrapping_add(x.wrapping_mul(k));
            }
            s
        }
        // the radix sorts: RADIX=radsort | voracious | std (sort_by_key / sort, driftsort); the
        // default is the fastest measured on the M5 Max (bench/vec/run.sh)
        "recSortKey" => {
            let mut b = recs(n);
            match std::env::var("RADIX").as_deref() {
                Ok("std") => b.sort_by_key(|x| x.k),
                Ok("voracious") => b.voracious_stable_sort(),
                _ => radsort::sort_by_key(&mut b, |x| x.k),
            }
            b[0].v.wrapping_add(b[(n / 2) as usize].v.wrapping_mul(3)).wrapping_add(b[(n - 1) as usize].v.wrapping_mul(7))
        }
        "u64SortKey" => {
            let mut b = u64s(n);
            match std::env::var("RADIX").as_deref() {
                Ok("std") => b.sort(),
                Ok("radsort") => radsort::sort(&mut b),
                _ => b.voracious_stable_sort(),
            }
            b[0].wrapping_add(b[(n / 2) as usize].wrapping_mul(3)).wrapping_add(b[(n - 1) as usize].wrapping_mul(7))
        }
        _ => panic!("unknown op {op}"),
    }
}

// this process's own cycles (proc_pid_rusage, RUSAGE_INFO_V4: ri_cycles is the 31st u64
// after the 16-byte uuid), as the C driver reads them
#[repr(C)]
struct RusageInfoV4 {
    uuid: [u8; 16],
    f: [u64; 40],
}
extern "C" {
    fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut RusageInfoV4) -> i32;
    fn getpid() -> i32;
}
fn cycles() -> u64 {
    let mut ri = RusageInfoV4 { uuid: [0; 16], f: [0; 40] };
    if unsafe { proc_pid_rusage(getpid(), 4, &mut ri) } != 0 {
        return 0;
    }
    ri.f[30]
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let op = &a[1];
    let n: u64 = a[2].parse().unwrap();
    let reps: u32 = a[3].parse().unwrap();
    let mut best = f64::MAX;
    let mut bestc = u64::MAX;
    let mut r = 0;
    for _ in 0..reps {
        let c0 = cycles();
        let t0 = Instant::now();
        r = black_box(run(op, black_box(n)));
        let t = t0.elapsed().as_secs_f64();
        let c = cycles() - c0;
        if t < best {
            best = t;
        }
        bestc = bestc.min(c);
    }
    println!("{op} {n} {r} {best:.6} {bestc}");
}
