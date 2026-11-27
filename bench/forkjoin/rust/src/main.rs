//! bench/forkjoin/run.sh: the programs of forkjoin.clvr written the idiomatic rayon way.
//! Usage: forkjoin_rayon PROG SIZE CUT REPS (threads from RAYON_NUM_THREADS), PROG one of
//!   fib N          rayon::join per call above CUT, sequential below
//!   sort N         the same mergesort as forkjoin.clvr (join above CUT elements)
//!   sortstd N      rayon's own par_sort_unstable (the fastest rayon sort), CUT ignored
//!   tree H         the same index tree as the C driver (DFS order, U32 links)
//!   boxtree H      a recursive enum tree (Box), built recursively, joined above height CUT
//!   queens N       par_iter over the columns of the rows above CUT
//! Prints `PROG SIZE CUT result best_seconds`, like bench/forkjoin/driver.c.
use std::time::Instant;

fn fib_seq(n: u64) -> u64 { if n < 2 { n } else { fib_seq(n - 1) + fib_seq(n - 2) } }
fn fib(n: u64, cut: u64) -> u64 {
    if n < 2 { n } else if n < cut { fib_seq(n) } else {
        let (a, b) = rayon::join(|| fib(n - 1, cut), || fib(n - 2, cut));
        a + b
    }
}

fn isort(a: &mut [u64]) {
    for i in 1..a.len() {
        let x = a[i];
        let mut j = i;
        while j > 0 && a[j - 1] > x { a[j] = a[j - 1]; j -= 1; }
        a[j] = x;
    }
}
fn merge(a: &[u64], h: usize, t: &mut [u64]) {
    let (mut i, mut j, mut k, n) = (0, h, 0, a.len());
    while i < h && j < n {
        let (x, y) = (a[i], a[j]);
        if x <= y { t[k] = x; i += 1 } else { t[k] = y; j += 1 }
        k += 1;
    }
    while i < h { t[k] = a[i]; i += 1; k += 1 }
    while j < n { t[k] = a[j]; j += 1; k += 1 }
}
fn msort_seq(a: &mut [u64], t: &mut [u64]) {
    let n = a.len();
    if n <= 24 { isort(a); return }
    let h = n - n / 2;
    { let (a1, a2) = a.split_at_mut(h); let (t1, t2) = t.split_at_mut(h); msort_seq(a1, t1); msort_seq(a2, t2); }
    merge(a, h, t);
    a.copy_from_slice(t);
}
fn msort(a: &mut [u64], t: &mut [u64], cut: usize) {
    let n = a.len();
    if n <= cut { msort_seq(a, t); return }
    let h = n - n / 2;
    {
        let (a1, a2) = a.split_at_mut(h);
        let (t1, t2) = t.split_at_mut(h);
        rayon::join(|| msort(a1, t1, cut), || msort(a2, t2, cut));
    }
    merge(a, h, t);
    a.copy_from_slice(t);
}

struct Tree { l: Vec<u32>, r: Vec<u32>, v: Vec<u64> }
fn tsum_seq(t: &Tree, i: usize) -> u64 {
    if i == 0 { 0 } else {
        t.v[i].wrapping_add(tsum_seq(t, t.l[i] as usize)).wrapping_add(tsum_seq(t, t.r[i] as usize))
    }
}
fn tsum(t: &Tree, i: usize, h: u64, cut: u64) -> u64 {
    if i == 0 || h == 0 { 0 } else if h <= cut { tsum_seq(t, i) } else {
        let (a, b) = rayon::join(|| tsum(t, t.l[i] as usize, h - 1, cut), || tsum(t, t.r[i] as usize, h - 1, cut));
        t.v[i].wrapping_add(a).wrapping_add(b)
    }
}
fn build(t: &mut Tree, next: &mut u64, h: u64) -> u32 {
    if h == 0 { return 0 }
    let me = *next as usize; *next += 1;
    t.v[me] = (me as u64).wrapping_mul(2654435761);
    let l = build(t, next, h - 1); t.l[me] = l;
    let r = build(t, next, h - 1); t.r[me] = r;
    me as u32
}

enum BTree { Leaf, Node(u64, Box<BTree>, Box<BTree>) }
fn bbuild(next: &mut u64, h: u64) -> BTree {
    if h == 0 { return BTree::Leaf }
    let me = *next; *next += 1;
    let l = bbuild(next, h - 1);
    let r = bbuild(next, h - 1);
    BTree::Node(me.wrapping_mul(2654435761), Box::new(l), Box::new(r))
}
fn bsum_seq(t: &BTree) -> u64 {
    match t { BTree::Leaf => 0, BTree::Node(v, l, r) => v.wrapping_add(bsum_seq(l)).wrapping_add(bsum_seq(r)) }
}
fn bsum(t: &BTree, h: u64, cut: u64) -> u64 {
    match t {
        BTree::Leaf => 0,
        BTree::Node(v, l, r) => if h <= cut { bsum_seq(t) } else {
            let (a, b) = rayon::join(|| bsum(l, h - 1, cut), || bsum(r, h - 1, cut));
            v.wrapping_add(a).wrapping_add(b)
        },
    }
}

fn q_seq(n: u32, cols: u64, d1: u64, d2: u64, row: u32) -> u64 {
    if row >= n { return 1 }
    let full = (1u64 << n) - 1;
    let mut free = full & !(cols | d1 | d2);
    let mut s = 0;
    while free != 0 {
        let b = free & free.wrapping_neg();
        free ^= b;
        s += q_seq(n, cols | b, ((d1 | b) << 1) & full, (d2 | b) >> 1, row + 1);
    }
    s
}
fn q_par(n: u32, cols: u64, d1: u64, d2: u64, row: u32, cut: u32) -> u64 {
    use rayon::prelude::*;
    if row >= n { return 1 }
    if row >= cut { return q_seq(n, cols, d1, d2, row) }
    let full = (1u64 << n) - 1;
    let free = full & !(cols | d1 | d2);
    (0..n).into_par_iter().filter(|c| (free >> c) & 1 == 1).map(|c| {
        let b = 1u64 << c;
        q_par(n, cols | b, ((d1 | b) << 1) & full, (d2 | b) >> 1, row + 1, cut)
    }).sum()
}

fn sm(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (p, n, cut, reps) = (a[1].as_str(), a[2].parse::<u64>().unwrap(), a[3].parse::<u64>().unwrap(), a[4].parse::<usize>().unwrap());
    let mut best = f64::MAX;
    let mut res = 0u64;
    let mut time = |f: &mut dyn FnMut() -> u64| {
        for _ in 0..reps {
            let t0 = Instant::now();
            res = std::hint::black_box(f());
            best = best.min(t0.elapsed().as_secs_f64());
        }
    };
    match p {
        "fib" => time(&mut || fib(std::hint::black_box(n), cut)),
        "sort" | "sortstd" => {
            let mut s = 1u64;
            let src: Vec<u64> = (0..n).map(|_| sm(&mut s)).collect();
            let std = p == "sortstd";
            let mut v = vec![0u64; src.len()];
            let mut t = if std { Vec::new() } else { vec![0u64; src.len()] };
            for _ in 0..reps {
                v.copy_from_slice(&src);
                let t0 = Instant::now();
                if std { use rayon::prelude::*; v.par_sort_unstable() } else { msort(&mut v, &mut t, cut as usize) }
                best = best.min(t0.elapsed().as_secs_f64());
            }
            assert!(v.windows(2).all(|w| w[0] <= w[1]));
            res = v.get(v.len() / 2).copied().unwrap_or(0);
        }
        "tree" => {
            let m = 1usize << n;
            let mut t = Tree { l: vec![0; m], r: vec![0; m], v: vec![0; m] };
            let mut next = 1;
            build(&mut t, &mut next, n);
            time(&mut || tsum(&t, 1, n, cut));
        }
        "boxtree" => {
            let mut next = 1;
            let t = bbuild(&mut next, n);
            time(&mut || bsum(&t, n, cut));
        }
        "queens" => time(&mut || q_par(n as u32, 0, 0, 0, 0, cut as u32)),
        _ => panic!("unknown program"),
    }
    println!("{} {} {} {} {:.6}", p, n, cut, res, best);
}
