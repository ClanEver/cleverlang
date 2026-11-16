# HashMap and Buf growth: measurements (2026-11-17, stream `std-alloc-hashmap`)

Host: Apple M5 Max, macOS, 1 thread. The host bench lock was held for every table here. The
load average was 17–48 throughout (other streams were building). It stayed above 10 for
well over 10 minutes, so the tables were measured anyway, as the benchmark rules allow.
Absolute times are inflated against quiet runs (about 1.8x for the HashMap rows compared
with SPEC-v3 §17.11's 2026-11-15 table); the ratios are same-session and alternate the
implementations. A difference under 5% is a tie. The specification's summary is in
SPEC-v3 §2.4 ("Uninitialized capacity") and §17.11 ("Benchmark after private fields and
the rebuild").

Before = main at 2187d47 (its compiler and `lib/std`); after = branch
`work/std-alloc-hashmap`. Clever: `clever c` + clang -O3. Rust 1.98.1, `cargo --release`.
The HashMap bench uses fat LTO and one codegen unit.

## HashMap, same-session A/B against hashbrown + FxHash

`bench/hashmap` ops at `HashMap<U64, U64>` with FoldHasher (mode 0). Each cell is the best
of 7 runs per process over 4 rounds, alternating before, after and Rust (hashbrown 0.16 crate
with `rustc_hash::FxBuildHasher`).

```
 2:02  up  6:36, 1 user, load averages: 16.86 47.63 77.64
insert        10000 | before     0.318ms after     0.232ms rust     0.186ms | after/before  0.73 before/rust  1.71 after/rust  1.25
insert       100000 | before     3.438ms after     2.383ms rust     2.037ms | after/before  0.69 before/rust  1.69 after/rust  1.17
insert      1000000 | before    49.377ms after    35.614ms rust    30.692ms | after/before  0.72 before/rust  1.61 after/rust  1.16
lookup        10000 | before     0.421ms after     0.293ms rust     0.237ms | after/before  0.70 before/rust  1.78 after/rust  1.24
lookup       100000 | before     4.911ms after     3.721ms rust     3.054ms | after/before  0.76 before/rust  1.61 after/rust  1.22
lookup      1000000 | before    68.195ms after    47.725ms rust    38.825ms | after/before  0.70 before/rust  1.76 after/rust  1.23
remove        10000 | before     0.487ms after     0.410ms rust     0.277ms | after/before  0.84 before/rust  1.76 after/rust  1.48
remove       100000 | before     5.836ms after     5.117ms rust     3.210ms | after/before  0.88 before/rust  1.82 after/rust  1.59
remove      1000000 | before    79.057ms after    58.512ms rust    46.342ms | after/before  0.74 before/rust  1.71 after/rust  1.26
iterate       10000 | before     0.475ms after     0.349ms rust     0.448ms | after/before  0.73 before/rust  1.06 after/rust  0.78
iterate      100000 | before     4.185ms after     3.169ms rust     4.503ms | after/before  0.76 before/rust  0.93 after/rust  0.70
iterate     1000000 | before    68.333ms after    54.975ms rust    57.624ms | after/before  0.80 before/rust  1.19 after/rust  0.95
bytes         10000 | before     0.600ms after     0.507ms rust     0.470ms | after/before  0.84 before/rust  1.28 after/rust  1.08
bytes        100000 | before     8.164ms after     6.532ms rust     5.370ms | after/before  0.80 before/rust  1.52 after/rust  1.22
bytes       1000000 | before   196.448ms after   171.862ms rust   123.205ms | after/before  0.87 before/rust  1.59 after/rust  1.39
reserved      10000 | before     0.094ms after     0.071ms rust     0.039ms | after/before  0.76 before/rust  2.41 after/rust  1.82
reserved     100000 | before     1.065ms after     0.844ms rust     0.461ms | after/before  0.79 before/rust  2.31 after/rust  1.83
reserved    1000000 | before    12.705ms after    10.618ms rust     6.432ms | after/before  0.84 before/rust  1.98 after/rust  1.65
 2:03  up  6:37, 1 user, load averages: 29.79 44.45 74.17
```

## HashMap, `bench/hashmap/run.sh 7` (after), every competitor configuration

`best` is the fastest of Rust std with foldhash, ahash and FxHash, and the hashbrown crate
with foldhash and FxHash. The sip lookup row at 10^6 (281 ms) is a load spike; the A/B above
and the instruction counts below are the ones to read.

```
 2:03  up  6:37, 1 user, load averages: 29.79 44.45 74.17
op              n |      fold       sip       Map |  rust-sip  foldhash     ahash        fx   hb-fold     hb-fx | fold/best sip/rs Map/fold
insert       1000 |   0.021ms   0.040ms   0.065ms |   0.046ms   0.016ms   0.023ms   0.016ms   0.020ms   0.016ms |   1.31   0.87   3.10
insert      10000 |   0.170ms   0.390ms   0.934ms |   0.421ms   0.142ms   0.194ms   0.158ms   0.193ms   0.151ms |   1.20   0.93   5.49
insert     100000 |   1.879ms   3.070ms  14.612ms |   4.438ms   1.661ms   1.832ms   1.572ms   1.696ms   1.613ms |   1.20   0.69   7.78
insert    1000000 |  26.514ms  56.766ms 314.967ms |  71.870ms  24.810ms  27.202ms  24.724ms  25.389ms  25.676ms |   1.07   0.79  11.88
lookup       1000 |   0.024ms   0.057ms   0.106ms |   0.058ms   0.021ms   0.027ms   0.021ms   0.025ms   0.021ms |   1.14   0.98   4.42
lookup      10000 |   0.227ms   0.535ms   1.607ms |   0.614ms   0.205ms   0.253ms   0.200ms   0.231ms   0.187ms |   1.21   0.87   7.08
lookup     100000 |   3.443ms   4.684ms  23.942ms |   7.077ms   2.401ms   2.905ms   2.415ms   2.636ms   2.564ms |   1.43   0.66   6.95
lookup    1000000 |  44.375ms 280.949ms 485.249ms |  92.080ms  30.470ms  37.049ms  31.526ms  32.583ms  31.618ms |   1.46   3.05  10.94
remove       1000 |   0.033ms   0.060ms   0.215ms |   0.062ms   0.025ms   0.030ms   0.024ms   0.028ms   0.024ms |   1.38   0.97   6.52
remove      10000 |   0.336ms   0.515ms   3.448ms |   0.621ms   0.234ms   0.306ms   0.204ms   0.250ms   0.203ms |   1.66   0.83  10.26
remove     100000 |   3.942ms   6.108ms  50.163ms |   6.619ms   2.602ms   2.987ms   2.568ms   2.544ms   2.571ms |   1.55   0.92  12.73
remove    1000000 |  58.433ms 107.988ms 947.127ms | 128.898ms  41.141ms  54.689ms  38.112ms  39.262ms  37.430ms |   1.56   0.84  16.21
iterate      1000 |   0.044ms   0.069ms   0.108ms |   0.088ms   0.036ms   0.061ms   0.032ms   0.059ms   0.036ms |   1.38   0.78   2.45
iterate     10000 |   0.291ms   0.620ms   1.447ms |   0.838ms   0.396ms   0.535ms   0.436ms   0.505ms   0.416ms |   0.73   0.74   4.97
iterate    100000 |   3.188ms   4.542ms  18.983ms |   7.736ms   4.402ms   4.432ms   4.184ms   4.595ms   4.411ms |   0.76   0.59   5.95
iterate   1000000 |  50.102ms  98.629ms 342.526ms | 101.407ms  49.583ms  64.649ms  51.671ms  52.213ms  57.646ms |   1.01   0.97   6.84
bytes        1000 |   0.046ms   0.070ms   0.202ms |   0.096ms   0.056ms   0.062ms   0.061ms   0.061ms   0.059ms |   0.82   0.73   4.39
bytes       10000 |   0.460ms   0.677ms   2.743ms |   0.878ms   0.426ms   0.462ms   0.429ms   0.447ms   0.427ms |   1.08   0.77   5.96
bytes      100000 |   7.210ms  10.149ms  51.946ms |   9.902ms   4.651ms   5.264ms   4.693ms   4.752ms   4.610ms |   1.56   1.02   7.20
bytes     1000000 | 168.937ms 354.641ms 1836.497ms | 184.099ms 104.356ms 143.515ms 113.357ms 102.710ms  96.140ms |   1.76   1.93  10.87
reserved     1000 |   0.005ms   0.009ms   0.009ms |   0.008ms   0.003ms   0.003ms   0.003ms   0.003ms   0.003ms |   1.67   1.12   1.80
reserved    10000 |   0.050ms   0.090ms   0.090ms |   0.135ms   0.029ms   0.034ms   0.028ms   0.030ms   0.028ms |   1.79   0.67   1.80
reserved   100000 |   0.569ms   0.953ms   0.950ms |   1.436ms   0.327ms   0.417ms   0.319ms   0.367ms   0.327ms |   1.78   0.66   1.67
reserved  1000000 |   6.434ms  10.635ms  10.486ms |  18.806ms   5.280ms   5.585ms   5.100ms   5.871ms   5.042ms |   1.28   0.57   1.63
fold/best: Clever FoldHasher over the fastest Rust fast-hasher configuration of the row;
sip/rs: both SipHash-1-3 (std's default); Map/fold: the B+tree over the HashMap; 1 thread
 2:05  up  6:38, 1 user, load averages: 31.99 42.69 70.60
```

Instructions retired and cycles over 5 runs at 10^6 (`/usr/bin/time -l`; instructions do
not depend on the load):

| op | before instr | after instr | Rust foldhash instr | Rust FxHash instr |
|---|---|---|---|---|
| reserved | 919 M | 728 M | 405 M | 390 M |
| insert | 2069 M | 1347 M | 795 M | 755 M |
| lookup | 2391 M | 1645 M | 1009 M | 963 M |
| remove | 2552 M | 1849 M | 1119 M | 1083 M |

With every bounds and overflow trap of the generated C replaced by `__builtin_unreachable()`
(an experiment only), instructions fall by about 11% and cycles by less than 5%. The table
is memory-bound, and the checks are not what is left.

## Buf growth (`bench/vec`), first run of a fresh process

Each cell is the best of 15 processes of one run each, alternating before, after and Rust
`Vec`. Growth happens once per process, as it does in a program.

```
 1:44  up  6:18, 1 user, load averages: 47.63 74.15 120.42
u64Push       10000 | before    0.096ms after    0.087ms rust    0.021ms | after/before 0.91 before/rust 4.57 after/rust 4.14
u64Push      100000 | before    0.293ms after    0.202ms rust    0.142ms | after/before 0.69 before/rust 2.06 after/rust 1.42
u64Push     1000000 | before    1.776ms after    1.267ms rust    1.253ms | after/before 0.71 before/rust 1.42 after/rust 1.01
u64Push    10000000 | before   19.570ms after    9.191ms rust    8.921ms | after/before 0.47 before/rust 2.19 after/rust 1.03
recPush       10000 | before    0.197ms after    0.144ms rust    0.033ms | after/before 0.73 before/rust 5.97 after/rust 4.36
recPush      100000 | before    0.745ms after    0.619ms rust    0.366ms | after/before 0.83 before/rust 2.04 after/rust 1.69
recPush     1000000 | before    5.254ms after    3.282ms rust    2.138ms | after/before 0.62 before/rust 2.46 after/rust 1.54
recPush    10000000 | before   65.429ms after   31.422ms rust   21.015ms | after/before 0.48 before/rust 3.11 after/rust 1.50
bytePush      10000 | before    0.162ms after    0.166ms rust    0.013ms | after/before 1.02 before/rust 12.46 after/rust 12.77
bytePush     100000 | before    0.288ms after    0.274ms rust    0.078ms | after/before 0.95 before/rust 3.69 after/rust 3.51
bytePush    1000000 | before    1.121ms after    0.935ms rust    0.647ms | after/before 0.83 before/rust 1.73 after/rust 1.45
bytePush   10000000 | before    8.527ms after    7.087ms rust    6.380ms | after/before 0.83 before/rust 1.34 after/rust 1.11
capPush       10000 | before    0.018ms after    0.019ms rust    0.016ms | after/before 1.06 before/rust 1.12 after/rust 1.19
capPush      100000 | before    0.132ms after    0.153ms rust    0.157ms | after/before 1.16 before/rust 0.84 after/rust 0.97
capPush     1000000 | before    1.014ms after    0.994ms rust    1.425ms | after/before 0.98 before/rust 0.71 after/rust 0.70
capPush    10000000 | before   10.924ms after   10.944ms rust   13.084ms | after/before 1.00 before/rust 0.83 after/rust 0.84
strPush       10000 | before    0.420ms after    0.395ms rust    0.526ms | after/before 0.94 before/rust 0.80 after/rust 0.75
strPush      100000 | before    2.535ms after    2.491ms rust    4.305ms | after/before 0.98 before/rust 0.59 after/rust 0.58
strPush     1000000 | before   27.292ms after   27.022ms rust   43.621ms | after/before 0.99 before/rust 0.63 after/rust 0.62
strPush    10000000 | before  267.038ms after  255.147ms rust  393.270ms | after/before 0.96 before/rust 0.68 after/rust 0.65
 1:45  up  6:19, 1 user, load averages: 32.99 67.57 116.16
```

The same ops in one process, best of 7 repetitions, 4 rounds. Here the large rows lose
because macOS `realloc` maps fresh pages. The copying version reused the pages that the
previous repetition freed: 3,878 page reclaims against 1,350 at u64Push 10^6 over 7 runs.

```
 1:42  up  6:16, 1 user, load averages: 17.84 79.38 130.52
u64Push       10000 | before     0.019ms after     0.009ms rust     0.010ms | after/before  0.47 before/rust  1.90 after/rust  0.90
u64Push      100000 | before     0.166ms after     0.084ms rust     0.212ms | after/before  0.51 before/rust  0.78 after/rust  0.40
u64Push     1000000 | before     1.236ms after     1.543ms rust     1.929ms | after/before  1.25 before/rust  0.64 after/rust  0.80
u64Push    10000000 | before    15.717ms after    15.428ms rust    16.669ms | after/before  0.98 before/rust  0.94 after/rust  0.93
bytePush      10000 | before     0.009ms after     0.008ms rust     0.007ms | after/before  0.89 before/rust  1.29 after/rust  1.14
bytePush     100000 | before     0.087ms after     0.078ms rust     0.047ms | after/before  0.90 before/rust  1.85 after/rust  1.66
bytePush    1000000 | before     0.658ms after     0.614ms rust     0.544ms | after/before  0.93 before/rust  1.21 after/rust  1.13
bytePush   10000000 | before     5.016ms after     5.247ms rust     5.307ms | after/before  1.05 before/rust  0.95 after/rust  0.99
capPush       10000 | before     0.005ms after     0.004ms rust     0.003ms | after/before  0.80 before/rust  1.67 after/rust  1.33
capPush      100000 | before     0.047ms after     0.041ms rust     0.154ms | after/before  0.87 before/rust  0.31 after/rust  0.27
capPush     1000000 | before     0.517ms after     0.478ms rust     1.360ms | after/before  0.92 before/rust  0.38 after/rust  0.35
capPush    10000000 | before     5.785ms after     5.303ms rust    14.837ms | after/before  0.92 before/rust  0.39 after/rust  0.36
recPush       10000 | before     0.032ms after     0.020ms rust     0.012ms | after/before  0.63 before/rust  2.67 after/rust  1.67
recPush      100000 | before     0.378ms after     0.289ms rust     0.156ms | after/before  0.76 before/rust  2.42 after/rust  1.85
recPush     1000000 | before     3.834ms after     4.772ms rust     3.987ms | after/before  1.24 before/rust  0.96 after/rust  1.20
recPush    10000000 | before    44.137ms after    46.163ms rust    35.104ms | after/before  1.05 before/rust  1.26 after/rust  1.32
strPush       10000 | before     0.338ms after     0.308ms rust     0.608ms | after/before  0.91 before/rust  0.56 after/rust  0.51
strPush      100000 | before     3.332ms after     3.051ms rust     6.233ms | after/before  0.92 before/rust  0.53 after/rust  0.49
strPush     1000000 | before    29.526ms after    27.975ms rust    55.807ms | after/before  0.95 before/rust  0.53 after/rust  0.50
strPush    10000000 | before   304.169ms after   331.366ms rust   815.761ms | after/before  1.09 before/rust  0.37 after/rust  0.41
 1:43  up  6:17, 1 user, load averages: 84.20 83.17 126.42
```
