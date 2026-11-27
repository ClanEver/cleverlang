// bench/scale: parity-scale-codec 3 (derive) on the work of bench/scale/scale.clvr.
//   scale_bench encode N REPS     a block of N transactions to bytes; writes block-N.rust
//   scale_bench decode FILE REPS  the block back: its transaction count
// Prints `rust result best_seconds` (each rep one call, best of REPS).
use parity_scale_codec::{Decode, Encode};
use std::time::Instant;

#[derive(Encode, Decode)]
struct Tx {
    #[codec(compact)]
    nonce: u64,
    from: [u8; 32],
    to: [u8; 32],
    amount: u128,
    #[codec(compact)]
    fee: u128,
    memo: Vec<u8>,
    tip: Option<u64>,
    ok: bool,
    ids: Vec<u32>,
}

#[derive(Encode, Decode)]
struct Block { number: u32, txs: Vec<Tx> }

fn mix(s: u64) -> u64 {
    let mut z = s;
    z = (z ^ (z >> 30)).wrapping_mul(13787848793156543929);
    z = (z ^ (z >> 27)).wrapping_mul(10723151780598845931);
    z ^ (z >> 31)
}

fn key(r: u64) -> [u8; 32] {
    let mut a = [0u8; 32];
    for i in 0..32u64 { a[i as usize] = (mix(r.wrapping_add(i)) >> 24) as u8; }
    a
}

fn block(n: u64) -> Block {
    let mut txs = Vec::new();
    for i in 0..n {
        let r = mix(i.wrapping_add(1));
        let memo = (0..r % 40).map(|k| (r >> (k % 56)) as u8).collect();
        let ids = (0..(r >> 8) % 5).map(|k| (r >> (8 * k)) as u32).collect();
        let tip = if r % 3 == 0 { None } else { Some(r >> 20) };
        txs.push(Tx { nonce: r >> ((r % 8) * 8), from: key(r), to: key(r >> 1),
            amount: (r as u128) * ((r ^ 0x5555) as u128), fee: (r as u128) >> ((r % 5) * 13),
            memo, tip, ok: r % 2 == 0, ids });
    }
    Block { number: n as u32, txs }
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

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (op, arg, reps) = (a[1].as_str(), a[2].as_str(), a[3].parse::<usize>().unwrap());
    let (r, t) = match op {
        "encode" => {
            let n: u64 = arg.parse().unwrap();
            let b = block(n);
            let mut out = Vec::new();
            let r = time(reps, || { out = b.encode(); out.len() as u64 });
            std::fs::write(format!("block-{n}.rust"), &out).unwrap();
            r
        }
        "decode" => {
            let d = std::fs::read(arg).unwrap();
            time(reps, || Block::decode(&mut &d[..]).unwrap().txs.len() as u64)
        }
        _ => panic!("usage"),
    };
    println!("rust {r} {t:.6}");
}
