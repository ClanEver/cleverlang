// bench/jsonstd: serde_json and sonic-rs on the work of bench/jsonstd/jsonstd.clvr.
//   jsonstd_bench parse FILE REPS IMPL        dynamic value: count of nodes
//   jsonstd_bench stringify FILE REPS IMPL    print a parsed value; writes it to FILE.out.IMPL
//   jsonstd_bench encode N REPS IMPL          typed records to text; writes it to people-N.IMPL
//   jsonstd_bench decode FILE REPS IMPL       typed records from text: the count
// IMPL: serde (serde_json 1) or sonic (sonic-rs). Prints `IMPL result best_seconds`, timed as
// bench/jsonstd/driver.c times Clever: parse is one call per rep, best of REPS; stringify,
// encode and decode run the work 1 and 1 + N times per rep (N = 10) and one call's time is
// (best T(1 + N) - best T(1)) / N.
use serde::{Deserialize, Serialize};
use std::time::Instant;

#[derive(Serialize, Deserialize)]
struct Point { x: i32, y: i32 }

#[derive(Serialize, Deserialize)]
struct Person {
    id: u64, name: String, email: String, age: u32, active: bool, score: i64,
    tags: Vec<u16>, home: Option<Point>,
}

#[derive(Serialize, Deserialize)]
struct People { people: Vec<Person> }

fn mix(s: u64) -> u64 {
    let mut z = s;
    z = (z ^ (z >> 30)).wrapping_mul(13787848793156543929);
    z = (z ^ (z >> 27)).wrapping_mul(10723151780598845931);
    z ^ (z >> 31)
}

fn word(x: u64) -> String {
    let mut b = Vec::new();
    let n = 3 + x % 10;
    for i in 0..n { b.push(97 + ((x >> (5 * (i % 12))) % 26) as u8); }
    if x % 7 == 0 { b.extend_from_slice(b"\"\\\n"); }
    String::from_utf8(b).unwrap()
}

fn people(n: u64) -> People {
    let mut ps = Vec::new();
    for i in 0..n {
        let r = mix(i.wrapping_add(1));
        let tags = (0..r % 6).map(|k| (r >> (8 * k)) as u16).collect();
        let home = if r % 3 == 0 { None } else {
            Some(Point { x: ((r >> 16) as u32 as i32) >> 8, y: ((r >> 40) as u32 as i32) >> 8 }) };
        ps.push(Person { id: r, name: word(r), email: format!("{}@{}.com", word(r >> 7), word(r >> 13)),
            age: (r % 100) as u32, active: r % 2 == 0, score: ((r >> 3) as i64) >> 20, tags, home });
    }
    People { people: ps }
}

fn count_serde(v: &serde_json::Value) -> u64 {
    match v {
        serde_json::Value::Array(a) => 1 + a.iter().map(count_serde).sum::<u64>(),
        serde_json::Value::Object(o) => 1 + o.values().map(count_serde).sum::<u64>(),
        _ => 1,
    }
}

fn count_sonic(v: &sonic_rs::Value) -> u64 {
    use sonic_rs::JsonContainerTrait;
    if let Some(a) = v.as_array() { return 1 + a.iter().map(count_sonic).sum::<u64>(); }
    if let Some(o) = v.as_object() { return 1 + o.iter().map(|(_, x)| count_sonic(x)).sum::<u64>(); }
    1
}

fn time<F: FnMut() -> u64>(reps: usize, mut f: F) -> (u64, f64) {
    let mut best = f64::MAX;
    let mut r = 0;
    for _ in 0..reps {
        let t = Instant::now();
        r = std::hint::black_box(f());
        best = best.min(t.elapsed().as_secs_f64());
    }
    (r, best)
}

// driver.c's estimator: `f(m)` does the work m times
fn time_diff<F: FnMut(u64) -> u64>(reps: usize, mut f: F) -> (u64, f64) {
    const N: u64 = 10;
    let (mut best1, mut best_n, mut r) = (f64::MAX, f64::MAX, 0);
    for _ in 0..reps {
        for (m, best) in [(1, &mut best1), (1 + N, &mut best_n)] {
            let t = Instant::now();
            r = std::hint::black_box(f(m));
            *best = best.min(t.elapsed().as_secs_f64());
        }
    }
    (r, (best_n - best1) / N as f64)
}

// `m` calls of `g`, the last one's result
fn times<G: FnMut() -> u64>(m: u64, mut g: G) -> u64 {
    let mut r = 0;
    for _ in 0..m { r = g(); }
    r
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (op, arg, reps, imp) = (a[1].as_str(), a[2].as_str(), a[3].parse::<usize>().unwrap(), a[4].as_str());
    let (r, t) = match (op, imp) {
        ("parse", "serde") => { let d = std::fs::read(arg).unwrap();
            time(reps, || count_serde(&serde_json::from_slice::<serde_json::Value>(&d).unwrap())) }
        ("parse", "sonic") => { let d = std::fs::read(arg).unwrap();
            time(reps, || count_sonic(&sonic_rs::from_slice::<sonic_rs::Value>(&d).unwrap())) }
        ("stringify", "serde") => { let d = std::fs::read(arg).unwrap();
            let v: serde_json::Value = serde_json::from_slice(&d).unwrap();
            let mut out = Vec::new();
            let r = time_diff(reps, |m| times(m, || { out = serde_json::to_vec(&v).unwrap(); out.len() as u64 }));
            std::fs::write(format!("{arg}.out.serde"), &out).unwrap(); r }
        ("stringify", "sonic") => { let d = std::fs::read(arg).unwrap();
            let v: sonic_rs::Value = sonic_rs::from_slice(&d).unwrap();
            let mut out = Vec::new();
            let r = time_diff(reps, |m| times(m, || { out = sonic_rs::to_vec(&v).unwrap(); out.len() as u64 }));
            std::fs::write(format!("{arg}.out.sonic"), &out).unwrap(); r }
        ("encode", _) => { let n: u64 = arg.parse().unwrap(); let ps = people(n);
            let mut out = Vec::new();
            let r = if imp == "serde" { time_diff(reps, |m| times(m, || { out = serde_json::to_vec(&ps).unwrap(); out.len() as u64 })) }
                    else { time_diff(reps, |m| times(m, || { out = sonic_rs::to_vec(&ps).unwrap(); out.len() as u64 })) };
            std::fs::write(format!("people-{n}.{imp}"), &out).unwrap(); r }
        ("decode", "serde") => { let d = std::fs::read(arg).unwrap();
            time_diff(reps, |m| times(m, || serde_json::from_slice::<People>(&d).unwrap().people.len() as u64)) }
        ("decode", "sonic") => { let d = std::fs::read(arg).unwrap();
            time_diff(reps, |m| times(m, || sonic_rs::from_slice::<People>(&d).unwrap().people.len() as u64)) }
        _ => panic!("usage"),
    };
    println!("{imp} {r} {t:.6}");
}
