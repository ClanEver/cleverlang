// bench/text (SPEC-v3 §17.2): the Rust side of the text benchmark, and the input generator.
//
//   text_bench gen DIR                       write the input files (deterministic)
//   text_bench OP IMPL ARG REPS              time OP with IMPL; prints `OP IMPL checksum best_ns`
//
// OP and IMPL: fmt_f64 (ryu, zmij, std) and fmt_u64 (itoa, std) with ARG = MODE (N values:
// mode 0 random bits / uniform u64, mode 1 short values: cents / mixed lengths); parse_f64
// (std, fast_float2), parse_u64 (std, atoi_simd), utf8 (std, simdutf8) and find (memmem,
// std), b64enc / b64dec (base64, base64_simd: the bytes of the file / their encoding) with
// ARG = an input file (find: FILE:NEEDLE). Every output byte or parsed value goes
// into the checksum, so nothing is optimized away; the Clever side (driver.c) computes the
// same checksums where the outputs agree. The formatters' timed runs keep only the length of
// the text (black_box); their checksum comes from one more, untimed run.
use std::hint::black_box;
use std::io::Write;
use std::time::Instant;

fn mix(s: u64) -> u64 {
    let mut z = s;
    z = (z ^ (z >> 30)).wrapping_mul(13787848793156543929);
    z = (z ^ (z >> 27)).wrapping_mul(10723151780598845931);
    z ^ (z >> 31)
}

pub const N: u64 = 100_000;

pub fn gen_f64(i: u64, mode: u64) -> f64 {
    let r = mix(i.wrapping_mul(0x9e3779b97f4a7c15));
    if mode == 0 {
        let b = if (r >> 52) & 0x7ff == 0x7ff { r ^ (1 << 62) } else { r };
        f64::from_bits(b)
    } else {
        (r % 10_000_000) as f64 / 100.0
    }
}

pub fn gen_u64(i: u64, mode: u64) -> u64 {
    let r = mix(i.wrapping_mul(0x9e3779b97f4a7c15));
    if mode == 0 { r } else { r >> (mix(r) % 64) }
}

fn sum_bytes(b: &[u8]) -> u64 {
    let mut h = b.len() as u64;
    for &x in b {
        h = h.wrapping_mul(31).wrapping_add(x as u64);
    }
    h
}

fn fmt_owned<T>(xs: &[T], reps: u32, mut format: impl FnMut(&T) -> String) -> (u64, f64) {
    let mut run = |check| {
        xs.iter().fold(0u64, |sum, x| {
            let s = format(x);
            black_box(&s);
            sum.wrapping_add(if check { sum_bytes(s.as_bytes()) } else { s.len() as u64 })
        })
    };
    let sum = run(true);
    let (_, ns) = time(reps, || run(false));
    (sum, ns)
}

fn time<F: FnMut() -> u64>(reps: u32, mut f: F) -> (u64, f64) {
    let mut best = f64::MAX;
    let mut r = 0;
    for _ in 0..reps {
        let t = Instant::now();
        r = black_box(f());
        let d = t.elapsed().as_secs_f64() * 1e9;
        if d < best {
            best = d;
        }
    }
    (r, best)
}

fn gen(dir: &str) {
    let w = |name: &str, data: &[u8]| std::fs::write(format!("{dir}/{name}"), data).unwrap();
    for mode in 0..2 {
        let mut s = String::new();
        for i in 0..N {
            s.push_str(ryu::Buffer::new().format_finite(gen_f64(i, mode)));
            s.push('\n');
        }
        w(&format!("f64_{mode}.txt"), s.as_bytes());
        let mut s = String::new();
        for i in 0..N {
            s.push_str(itoa::Buffer::new().format(gen_u64(i, mode)));
            s.push('\n');
        }
        w(&format!("u64_{mode}.txt"), s.as_bytes());
    }
    // UTF-8 corpora: letters of each script, with spaces and newlines; latin and emoji are
    // mostly ASCII, every 8th letter from the other range
    let scripts: [(&str, &[u32]); 4] = [
        ("ascii", &[0x61, 26]),
        ("latin", &[0x61, 26, 0xe0, 30]),
        ("cjk", &[0x4e00, 2000]),
        ("emoji", &[0x61, 26, 0x1f600, 80]),
    ];
    for (name, ranges) in scripts {
        for size in [16usize << 10, 1 << 20] {
            let mut s = String::new();
            let mut k = 1u64;
            while s.len() < size - 8 {
                k += 1;
                let r = mix(k);
                let (base, span) = if ranges.len() > 2 && r % 8 == 0 { (ranges[2], ranges[3]) } else { (ranges[0], ranges[1]) };
                s.push(char::from_u32(base + (mix(r) % span as u64) as u32).unwrap());
                if r % 7 == 0 {
                    s.push(if r % 5 == 0 { '\n' } else { ' ' });
                }
            }
            while s.len() < size {
                s.push('.');
            }
            w(&format!("utf8_{name}_{size}.txt"), s.as_bytes());
        }
    }
    // a haystack of 1 MiB of words, `needle` every 12000 words, `the` common
    let words = ["the", "of", "and", "a", "to", "in", "is", "you", "that", "it", "he", "was", "for", "on", "are",
        "as", "with", "his", "they", "at", "be", "this", "have", "from", "or", "one", "had", "by", "word", "but"];
    let mut s = String::new();
    let mut k = 0u64;
    while s.len() < (1 << 20) {
        k += 1;
        if k % 12000 == 0 {
            s.push_str("needle");
        } else {
            s.push_str(words[(mix(k) % words.len() as u64) as usize]);
        }
        s.push(' ');
    }
    w("haystack.txt", s.as_bytes());
    // 1 MiB of random bytes for Base64
    let b: Vec<u8> = (0..(1u64 << 20)).map(|i| mix(i) as u8).collect();
    w("random_1048576.bin", &b);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "gen" {
        gen(&a[2]);
        return;
    }
    let (op, imp, arg, reps) = (a[1].as_str(), a[2].as_str(), a[3].as_str(), a[4].parse::<u32>().unwrap());
    let (r, ns) = match op {
        "fmt_f64" => {
            let mode: u64 = arg.parse().unwrap();
            let xs: Vec<f64> = (0..N).map(|i| gen_f64(i, mode)).collect();
            let run = |check: bool| {
                let mut out: Vec<u8> = Vec::new();
                match imp {
                    "ryu" => {
                        let mut b = ryu::Buffer::new();
                        for &x in &xs {
                            out.extend_from_slice(b.format_finite(x).as_bytes());
                        }
                    }
                    "zmij" => {
                        let mut b = zmij::Buffer::new();
                        for &x in &xs {
                            out.extend_from_slice(b.format_finite(x).as_bytes());
                        }
                    }
                    _ => {
                        for &x in &xs {
                            write!(out, "{}", x).unwrap();
                        }
                    }
                }
                if check { sum_bytes(&out) } else { black_box(&out); out.len() as u64 }
            };
            let sum = run(true);
            let (_, ns) = time(reps, || run(false));
            (sum, ns)
        }
        "fmt_u64" => {
            let mode: u64 = arg.parse().unwrap();
            let xs: Vec<u64> = (0..N).map(|i| gen_u64(i, mode)).collect();
            let run = |check: bool| {
                let mut out: Vec<u8> = Vec::new();
                if imp == "itoa" {
                    let mut b = itoa::Buffer::new();
                    for &x in &xs {
                        out.extend_from_slice(b.format(x).as_bytes());
                    }
                } else {
                    for &x in &xs {
                        write!(out, "{}", x).unwrap();
                    }
                }
                if check { sum_bytes(&out) } else { black_box(&out); out.len() as u64 }
            };
            let sum = run(true);
            let (_, ns) = time(reps, || run(false));
            (sum, ns)
        }
        "fmt_u64_owned" => {
            let mode = arg.parse().unwrap();
            let xs: Vec<_> = (0..N).map(|i| gen_u64(i, mode)).collect();
            let mut buf = itoa::Buffer::new();
            fmt_owned(&xs, reps, |x| if imp == "itoa" { buf.format(*x).to_owned() } else { x.to_string() })
        }
        "fmt_u128_owned" => {
            let mode: u64 = arg.parse().unwrap();
            let xs: Vec<_> = (0..N).map(|i| {
                let lo = gen_u64(i, 0);
                let hi = mix(lo ^ 0xcd361fea6d708165);
                let x = (hi as u128) << 64 | lo as u128;
                x >> if mode == 0 { 0 } else { mix(lo) % 128 }
            }).collect();
            let mut buf = itoa::Buffer::new();
            fmt_owned(&xs, reps, |x| if imp == "itoa" { buf.format(*x).to_owned() } else { x.to_string() })
        }
        "fmt_f64_owned" => {
            let mode = arg.parse().unwrap();
            let xs: Vec<_> = (0..N).map(|i| gen_f64(i, mode)).collect();
            let mut buf = ryu::Buffer::new();
            fmt_owned(&xs, reps, |x| if imp == "ryu" { buf.format_finite(*x).to_owned() } else { x.to_string() })
        }
        "fmt_f64_fixed" => {
            let mode = arg.parse().unwrap();
            let xs: Vec<_> = (0..N).map(|i| gen_f64(i, mode)).collect();
            fmt_owned(&xs, reps, |x| format!("{x:.2}"))
        }
        "parse_f64" | "parse_u64" => {
            let text = std::fs::read(arg).unwrap();
            time(reps, || {
                let mut h = 0u64;
                for line in black_box(&text[..]).split(|&c| c == b'\n') {
                    if line.is_empty() {
                        continue;
                    }
                    let v = match (op, imp) {
                        ("parse_f64", "fast_float2") => fast_float2::parse::<f64, _>(line).unwrap().to_bits(),
                        ("parse_f64", _) => unsafe { std::str::from_utf8_unchecked(line) }.parse::<f64>().unwrap().to_bits(),
                        (_, "atoi_simd") => atoi_simd::parse_pos::<u64>(line).unwrap(),
                        _ => unsafe { std::str::from_utf8_unchecked(line) }.parse::<u64>().unwrap(),
                    };
                    h = h.wrapping_mul(31).wrapping_add(v);
                }
                h
            })
        }
        "utf8" | "from_utf8" => {
            let text = std::fs::read(arg).unwrap();
            // short inputs: enough calls for about 1 MiB, the time per call (as driver.c)
            let passes = if text.len() < (1 << 20) { (1 << 20) / text.len() } else { 1 };
            let (r, ns) = time(reps, || {
                let mut ok = 0u64;
                for _ in 0..passes {
                    let t = black_box(&text[..]);
                    ok += match imp {
                        "simdutf8" => simdutf8::basic::from_utf8(t).is_ok(),
                        "owned" => black_box(String::from_utf8(t.to_vec())).is_ok(),
                        _ => std::str::from_utf8(t).is_ok(),
                    } as u64;
                }
                ok / passes as u64
            });
            (r, ns / passes as f64)
        }
        "find" => {
            let (file, needle) = arg.split_once(':').unwrap();
            let text = std::fs::read(file).unwrap();
            let needle = needle.as_bytes().to_vec();
            let finder = memchr::memmem::Finder::new(&needle);
            time(reps, || {
                let h = black_box(&text[..]);
                if imp == "memmem" {
                    finder.find_iter(h).count() as u64
                } else {
                    let s = unsafe { std::str::from_utf8_unchecked(h) };
                    let n = unsafe { std::str::from_utf8_unchecked(&needle) };
                    s.matches(n).count() as u64
                }
            })
        }
        "fmt_radix" => {
            let xs: Vec<_> = (0..N).map(|i| gen_u64(i, 0)).collect();
            let base: u32 = arg.parse().unwrap();
            fmt_owned(&xs, reps, |x| match base {
                2 => format!("{x:b}"),
                8 => format!("{x:o}"),
                16 => format!("{x:x}"),
                _ => panic!("unsupported benchmark radix"),
            })
        }
        "upper" | "lower" | "lossy" => {
            let input = std::fs::read(arg).unwrap();
            let text = if op == "lossy" { "" } else { std::str::from_utf8(&input).unwrap() };
            time(reps, || {
                let s = if op == "lossy" {
                    String::from_utf8_lossy(black_box(&input)).into_owned()
                } else {
                    let text = black_box(text);
                    if op == "upper" { text.to_ascii_uppercase() } else { text.to_ascii_lowercase() }
                };
                let s = black_box(s);
                sum_bytes(&s.as_bytes()[s.len().saturating_sub(64)..]) ^ s.len() as u64
            })
        }
        "rfind" => {
            let (file, needle) = arg.split_once(':').unwrap();
            let text = std::fs::read_to_string(file).unwrap();
            let finder = memchr::memmem::FinderRev::new(needle);
            let (r, ns) = time(reps, || {
                (0..100).map(|_| {
                    let h = black_box(&text);
                    let hit = if imp == "memrmem" {
                        finder.rfind(h.as_bytes())
                    } else {
                        h.rfind(needle)
                    };
                    hit.map_or(0, |i| i as u64 + 1)
                }).sum::<u64>() / 100
            });
            (r, ns / 100.0)
        }
        "lines" | "split" | "replace" => {
            let input = std::fs::read_to_string(arg).unwrap();
            time(reps, || {
                let text = black_box(&input);
                if op == "replace" {
                    let out = black_box(text.replace('\n', "!"));
                    (out.len() + out.as_bytes()[out.len() / 2] as usize) as u64
                } else {
                    let pieces: Vec<_> = if op == "lines" {
                        text.lines().collect()
                    } else {
                        text.split('\n').collect()
                    };
                    let pieces = black_box(pieces);
                    (pieces.iter().map(|s| s.len()).sum::<usize>() + pieces.len()) as u64
                }
            })
        }
        "hexenc" | "hexdec" => {
            let bytes = std::fs::read(arg).unwrap();
            let encoded = hex::encode(&bytes);
            time(reps, || {
                let out = if op == "hexenc" {
                    let input = black_box(&bytes);
                    match imp {
                        "faster_hex" => {
                            let mut out = vec![0; input.len() * 2];
                            faster_hex::hex_encode(input, &mut out).unwrap();
                            out
                        }
                        "const_hex" => const_hex::encode(input).into_bytes(),
                        _ => hex::encode(input).into_bytes(),
                    }
                } else {
                    let text = black_box(encoded.as_bytes());
                    match imp {
                        "faster_hex" => {
                            let mut out = vec![0; text.len() / 2];
                            faster_hex::hex_decode(text, &mut out).unwrap();
                            out
                        }
                        "const_hex" => const_hex::decode(text).unwrap(),
                        _ => hex::decode(text).unwrap(),
                    }
                };
                let out = black_box(out);
                sum_bytes(&out[out.len().saturating_sub(64)..]) ^ out.len() as u64
            })
        }
        "b64enc" | "b64dec" => {
            use base64::Engine;
            let data = std::fs::read(arg).unwrap();
            let text = base64::engine::general_purpose::STANDARD.encode(&data).into_bytes();
            time(reps, || {
                if op == "b64enc" {
                    let s = if imp == "base64_simd" {
                        base64_simd::STANDARD.encode_to_string(black_box(&data[..]))
                    } else {
                        base64::engine::general_purpose::STANDARD.encode(black_box(&data[..]))
                    };
                    sum_bytes(&s.as_bytes()[s.len() - 64..]) ^ s.len() as u64
                } else {
                    let d = if imp == "base64_simd" {
                        base64_simd::STANDARD.decode_to_vec(black_box(&text[..])).unwrap()
                    } else {
                        base64::engine::general_purpose::STANDARD.decode(black_box(&text[..])).unwrap()
                    };
                    sum_bytes(&d[d.len() - 64..]) ^ d.len() as u64
                }
            })
        }
        _ => panic!("unknown op {op}"),
    };
    println!("{op} {imp} {r} {ns:.3}");
}
