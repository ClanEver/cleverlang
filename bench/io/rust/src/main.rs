use std::fs::File;
use std::hint::black_box;
use std::io::{BufRead, BufReader, BufWriter, Cursor, Read, Write};
use std::time::Instant;

const COUNT: usize = 1_000_000;
const CAP: usize = 8192;
const LINE: &[u8] = b"0123456789012345678901234567890123456789012345678901234567X\n";

fn write_lines<W: Write>(target: W) -> (W, usize, u128) {
    let start = Instant::now();
    let mut writer = BufWriter::with_capacity(CAP, target);
    let mut size = 0;
    for _ in 0..COUNT {
        let data = black_box(b"hello world!\n");
        writer.write_all(data).unwrap();
        size += data.len();
    }
    let target = writer.into_inner().ok().unwrap();
    (target, size, start.elapsed().as_nanos())
}

fn read_lines<R: Read>(source: R, owned: bool) -> (usize, u128) {
    let start = Instant::now();
    let reader = BufReader::with_capacity(CAP, source);
    let mut size = 0;
    if owned {
        for line in reader.lines().take(COUNT) {
            let line = line.unwrap();
            assert_eq!(black_box(&line).len(), LINE.len() - 1);
            size += line.len() + 1;
        }
    } else {
        let mut reader = reader;
        let mut line = Vec::new();
        for _ in 0..COUNT {
            line.clear();
            let n = reader.read_until(b'\n', &mut line).unwrap();
            assert_eq!(n, LINE.len());
            assert_eq!(black_box(&line).len(), n);
            assert_eq!(line[n - 1], b'\n');
            size += n;
        }
    }
    (size, start.elapsed().as_nanos())
}

fn main() {
    let (size, ns) = match std::env::args().nth(1).as_deref().unwrap() {
        "write-mem" => {
            let (bytes, size, ns) = write_lines(Vec::new());
            assert_eq!(black_box(bytes).len(), size);
            (size, ns)
        }
        "write-file" => {
            let (_, size, ns) = write_lines(File::create("output.txt").unwrap());
            (size, ns)
        }
        "read-mem" => read_lines(Cursor::new(LINE.repeat(COUNT)), false),
        "read-file" => read_lines(File::open("input.txt").unwrap(), false),
        "read-mem-lines" => read_lines(Cursor::new(LINE.repeat(COUNT)), true),
        "read-file-lines" => read_lines(File::open("input.txt").unwrap(), true),
        _ => panic!("unknown operation"),
    };
    println!("{size} {ns}");
}
