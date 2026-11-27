# kv: a Redis-compatible server in Clever

A key-value server that speaks RESP2, so `redis-cli` and `redis-benchmark` work against
it, written entirely in Clever: the protocol, the hash table, the commands and the event
loop. The runtime underneath is the standard `Net`, `Clock`, `Fs` and `Rng` capabilities
(SPEC-v3 §4.13, with the readiness amendment of 2026-11-13) and the task executor (§10.11).

```sh
clever c apps/kv/main.clvr --exe -o kv          # or: clang -O3 kv.c runtime/clever_rt.c -lpthread
CLEVER_THREADS=2 ./kv --port 6379              # one event loop
CLEVER_THREADS=5 ./kv --port 6379 --threads 4  # 4 loops on one key space of 16 locked stripes
CLEVER_THREADS=5 ./kv --port 6379 --shards 4   # 4 loops, each owning a shard of the keys
./kv --aof appendonly.aof                      # with an append-only file, replayed at start
```

The append-only file holds the commands that changed the data, as clients sent them; it is
replayed at the current time, so an `EX`/`PX` expiry restarts (the clock is monotonic and
there is no wall-time capability to store an absolute time).


`CLEVER_THREADS` sizes the executor (`main` is a `suspend fun`); a loop never yields, so it
needs one thread per loop plus one.

## Files

| File | What |
|---|---|
| `resp.clvr` | RESP2: the incremental command parser (`@noabort`), a value decoder, the encoder, their laws |
| `table.clvr` | the key space: open addressing over two byte buffers, seeded wyhash, expiry, compaction |
| `table_laws.clvr` | the table against a `Map` model over random operation sequences |
| `lists.clvr` | lists as linked nodes in the table's arena |
| `cmd.clvr` | the commands |
| `cmd_laws.clvr` | laws of the glob matcher and the integer parser |
| `server.clvr` | connection buffers, reading, flushing, running a batch of commands |
| `main.clvr` | arguments, the single loop, starting the multi-loop modes, the append-only file |
| `stripes.clvr` | `--threads N`: the `locked class Stripe` (SPEC-v3 §10.12), 16 stripes, commands over them, the loop |
| `shards.clvr` | `--shards N`: share-nothing loops, routing by key, frames between loops, replies in order |
| `test.sh` | the suite's section: laws, `@noabort`, an oracle session on three hosts, TCP on localhost |

## Commands

Strings `GET SET` (`EX PX NX XX KEEPTTL GET`) `SETNX SETEX PSETEX GETSET GETDEL APPEND
STRLEN MGET MSET INCR DECR INCRBY DECRBY`; keys `DEL UNLINK EXISTS TYPE RENAME EXPIRE PEXPIRE
TTL PTTL PERSIST KEYS SCAN DBSIZE FLUSHALL FLUSHDB`; lists `LPUSH RPUSH LPOP RPOP LRANGE LLEN
LINDEX`; server `PING ECHO INFO SELECT QUIT TIME COMMAND CONFIG CLIENT HELLO SAVE BGSAVE
LASTSAVE` (the last few answer just enough for clients). Inline commands (telnet) work.
Expiry is lazy (a read deletes an expired key) and active (64 slots per loop iteration).

## Design

**Table.** `ix` is a 64-byte header and `cap` 8-byte slots: 0 empty, 1 deleted, else a
7-bit hash tag and an arena offset; linear probing at most 3/4 full. `ar` holds entries
`[klen][vlen][room][kind][expireAt][key][value]` appended; a value that fits its room is
overwritten in place, so `SET` of a same-size value and `INCR` do not allocate. Garbage
over half of an arena of at least 1 MiB is compacted in slot order. Iteration order (KEYS,
SCAN) is slot order: a function of the seed and the operations, the same for the same seed
(`--seed`, else from `Rng`).

**Loops.** One loop: a poller over the listener and every connection; a readable
connection is read once, all complete commands are run, the replies go out in one send.

`--threads N`: N loops on the executor's threads. Loop 0 accepts the connections and deals
them out in turn (the handle goes over a local socket pair); each loop runs its own
connections' commands itself, on one key space of 16 stripes, each a `Locked<Stripe>` holding
a `Table` (SPEC-v3 §10.12: a member call takes the stripe's lock, runs on this thread, makes
the stripe's heap values unique and unlocks). A command of one key takes one lock; MGET,
MSET, DEL, UNLINK and EXISTS take each key's stripe in turn (not atomic over stripes),
DBSIZE, FLUSHALL, KEYS and SCAN every stripe in turn, RENAME over two stripes takes the key
out of one and sets it in the other. No loop waits for another unless both want one stripe.

`--shards N`: share-nothing. Loop k owns the keys whose shard hash is k and the connections
dealt to it; a command of another shard's key goes to that loop in one frame per loop
iteration over a mesh of socket pairs, its reply waits in a slot, and a connection's replies
go out, in order, once none is waiting. Commands of one connection on keys of different
shards run in parallel (as Redis Cluster pipelines); RENAME over two shards is refused with
CROSSSLOT.

## What is proven or tested

- `parseCommand`, `decimalAt`, `lineEnd`, `parseInline` are `@noabort`: `clever prove`
  shows no trap site remains on any input (index and overflow checks all discharged), so the
  parser never traps on any bytes (allocation is the only excluded trap).
- Laws, tested by `clever test` (`test.sh`): `decode(encode(x)) == x` for every encodable
  value, also followed by arbitrary bytes; every proper prefix of an encoding is incomplete;
  a client-encoded command parses to its arguments in place; the parser never claims bytes
  it was not given and records at most one argument per 4 consumed bytes (bounded allocation
  whatever lengths the input claims); the table equals its `Map` model after any operation
  sequence (sets, deletes, expiry, ticks, compaction, growth, clears), get after set, delete
  removes only its key.
- The glob matcher: `*` matches everything, an escaped string matches exactly itself, `?`
  exactly one byte, `prefix*` every extension; `parseI64` reads back `writeI64` for every
  I64 (`cmd_laws.clvr`).
- The server on the network oracle (`clever run --net`) gives byte-identical transcripts on
  the interpreter, natively and on wasm, read whole and 5 bytes at a time.

## What Clever made hard, and what was fixed

Fixed on the way (landed separately, SPEC-v3 §15, 2026-11-13):

- `Net` could only block: no readiness, no non-blocking sockets, so one thread could serve
  one connection. `Net` now has `poller`/`watch`/`wait`/`pair` (kqueue or epoll) and
  `netAgain`, with oracle rules that keep the simulated network deterministic.
- `clever c --exe` did not link the task runtime for a `suspend fun main`.
- The C host called `getenv` at every clock reading (it showed in the profile).
- Smart casts did not compose through `&&`, `||`, `!` (`x == null || x < 0` was an error).
- `b.append(b"...")` and `b.append(f())` were refused (only places could be appended).
- `clever fmt` printed `s !is T` as `s! is T`.
- `==` on a smart-cast `y != null` of a heap enum with a derived `Eq` was refused as if the
  enum had no impl (`resp.clvr`'s laws compare decoded values with it).

Not fixed (worked around):

- Records are immutable values: no `r.f = v` and no `r.f[i] = v`, even through `&mut r`
  (methods such as `push` and `storeLe64` are allowed). Mutable scalars live in byte
  buffers (`Table.ix`'s header words) or `Buf<U64>` "registers" (`cfg`, `stats`).
- `Buf` holds only scalars (no `Buf<Bytes>`, no arrays of records holding heap values), so
  per-connection buffers are packed into one byte buffer by hand (`Pool`), and the table
  is offsets into an arena. `Map` values are only scalars, so the table's model maps keys
  to value digests.
- The checks engine behind `@noabort` does not use facts from `a && b` or `a || b`
  conditions: the parser's guards are nested single-condition `if`s.
- A `suspend fun` needs measured loops; tasks are spawned one statement each (a capability
  cannot move into a task in a loop), so `main` has eight `spawn`s and a tree of `split()`s.
  A loop task never yields, so each needs an executor thread (`CLEVER_THREADS`). The
  seeded scheduler cannot run them, so the threaded mode is native only.
- A growing `Bytes` doubles: RSS is up to twice the live arena after a bulk load.
- There is no wall-clock capability, so append-only-file expiries restart on replay.

## Performance (2026-11-13, this Mac: 18 cores, 6 P + 12 E)

`bench/run.sh` under the host benchmark lock, each configuration started only below a load
average of 8 (recorded). `redis-benchmark -t set,get,incr,lpush,mget -n 1000000 -r 100000
-c 50 --threads 4`; persistence off. `/opt/homebrew/bin/redis-server` on this host is
Valkey 9.1.3's compatibility link (no other Redis is installed), so Valkey stands for both.
kv: `clever c` then `clang -O3 -mcpu=native`. ops/s, p50 / p99 ms.

| P1 | load | SET | GET | INCR | LPUSH | MGET (10) |
|---|---|---|---|---|---|---|
| Valkey, io-threads 1 | 7.5 | 117.6k .351/.743 | 121.2k .311/.735 | 133.3k .287/.591 | 142.8k .255/.471 | 142.8k .239/.503 |
| Valkey, io-threads 4 | 6.3 | 114.3k .415/.511 | 105.2k .431/.583 | 111.1k .415/.527 | 111.1k .415/.503 | 111.1k .415/.503 |
| Valkey, io-threads 8 | 6.9 | 111.1k .415/.535 | 105.3k .423/.575 | 102.6k .431/.615 | 108.1k .423/.543 | 102.5k .431/.607 |
| kv, one loop | 7.5 | **142.8k** .231/.559 | **153.8k** .215/.463 | **148.1k** .231/.615 | 137.9k .247/.703 | **148.1k** .231/.551 |
| kv, `--threads 4` | 5.9 | 125.0k .343/.559 | 114.3k .399/.503 | 114.3k .399/.519 | 111.1k .407/.559 | 111.1k .415/.575 |
| kv, `--threads 8` | 6.5 | 111.1k .415/.567 | 111.1k .423/.519 | 105.3k .439/.527 | 105.3k .439/.583 | 105.3k .447/.591 |

| P16 (`-n 10000000`) | load | SET | GET | INCR | LPUSH | MGET (10) |
|---|---|---|---|---|---|---|
| Valkey, io-threads 1 | 3.5 | 1.60M .447/.655 | 1.82M .383/.639 | 1.90M .359/.559 | 1.67M .423/.639 | 0.71M 1.047/1.255 |
| Valkey, io-threads 4 | 6.5 | 1.67M .431/.607 | 1.90M .351/.559 | 1.90M .359/.559 | 1.67M .415/.631 | 0.71M 1.031/1.415 |
| kv, one loop | 6.8 | **2.35M** .223/.535 | **2.35M** .223/.511 | **2.22M** .247/.591 | **2.35M** .223/.519 | **1.74M** .383/.927 |
| kv, `--threads 4` | 7.7 | 1.82M .391/.527 | 1.82M .407/.543 | 1.67M .439/.543 | 1.67M .431/.567 | 1.67M .375/.951 |

(redis-benchmark times in milliseconds, so rates are coarse: at `-n 1000000` every P16 run
of both servers read 1.33M or 2.0M, which is why P16 was rerun with ten times the requests.)

Memory, 1,000,000 keys `key:N` with 16-byte values loaded with `redis-cli --pipe`: Valkey
85 bytes/key of RSS (65 by its `used_memory`); kv 117 bytes/key of RSS (67 by its own count
of index and arena). kv's extra RSS is the arena's doubling growth: the blocks it outgrew
stay resident in the allocator.

At P1 with 50 connections both servers are latency-bound (each client waits for its reply),
so handing commands to another thread costs more than it saves: kv's one loop is its best
configuration, as io-threads 1 is Valkey's. The loop spends ~99% of its samples in `recv`,
`send` and `kevent` at P1 and ~72% at P16; the Clever code (parsing ~11%, `set` ~8%, the
probe ~5% at P16) is not the bottleneck. LPUSH's worst case (16-20 ms) is the arena of a
10-million-element list doubling.

### Multi-core (2026-11-13, this Mac, memtier_benchmark)

`memtier_benchmark -t 8 -c 25` (200 connections), 1,000,000 keys of 32-byte values loaded
first, 1:10 and 1:1 SET:GET, one command at a time and 16 pipelined, 15 s, two rounds (best
shown; the rounds differ by up to 25%: the 18-core host runs the client and the server, and
its load was 7 to 12.7, mostly the benchmark itself). Garnet 2.2.11 (`osx-arm64` build,
defaults: every core), Valkey 9.1.3 (`--io-threads 1`, its best here). ops/s, p99 ms.

| | 1:10, P1 | 1:10, P16 | 1:1, P1 | 1:1, P16 |
|---|---|---|---|---|
| Garnet | 104k 2.29 | 1.61M 2.32 | 102k 2.34 | 1.64M 2.21 |
| Valkey | **204k** 1.47 | 1.77M 3.01 | 201k 1.52 | 1.53M 3.74 |
| kv, one loop | 199k 1.76 | 2.10M 2.94 | **208k** 1.42 | 2.08M 2.98 |
| kv, `--threads 4` | 181k 1.70 | 2.34M **1.85** | 184k 1.66 | 2.30M **1.75** |
| kv, `--shards 2` | 175k 1.90 | **2.47M** 2.11 | 186k 1.63 | **2.45M** 2.01 |

On this host the loopback network is the limit near 2.5M ops/s: with `--threads 8` kv used
2.4 of its 8 cores and memtier 2.9 of its 8, and `--threads 2` to `8` all gave 2.3-2.6M. So
these numbers do not show how the multi-loop modes scale; Garnet's published and measured
multi-core figures are from Linux (5.5M on 8 cores in an OrbStack VM, which this host's
benchmark rule does not count). Before replies were held until a connection's whole batch
was answered, `--shards 4` broke each batch into pieces and fell to 245k at P16; before loop 0
dealt the connections, four loops racing for the listener took 147, 45, 8 and 0 of 200.
