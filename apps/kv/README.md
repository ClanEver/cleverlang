# kv: a Redis-compatible server in Clever

A key-value server that speaks RESP2, so `redis-cli` and `redis-benchmark` work against
it, written entirely in Clever: the protocol, the hash table, the commands and the event
loop. The runtime underneath is the standard `Net`, `Clock`, `Fs` and `Rng` capabilities
(SPEC-v3 §4.13, with the readiness amendment of 2026-11-13) and the task executor (§10.11).

```sh
clever c apps/kv/main.clv --exe -o kv          # or: clang -O3 kv.c runtime/clever_rt.c -lpthread
CLEVER_THREADS=2 ./kv --port 6379              # one event loop
CLEVER_THREADS=6 ./kv --port 6379 --threads 4  # 4 I/O loops and a data loop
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
| `resp.clv` | RESP2: the incremental command parser (`@noabort`), a value decoder, the encoder, their laws |
| `table.clv` | the key space: open addressing over two byte buffers, seeded wyhash, expiry, compaction |
| `table_laws.clv` | the table against a `Map` model over random operation sequences |
| `lists.clv` | lists as linked nodes in the table's arena |
| `cmd.clv` | the commands |
| `cmd_laws.clv` | laws of the glob matcher and the integer parser |
| `server.clv` | connection buffers, reading, flushing, running a batch of commands |
| `main.clv` | arguments, the single loop, the I/O loops and the data loop, the append-only file |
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
With `--threads N` the I/O loops forward complete command batches as frames over local
socket pairs to the data loop, which owns the table; nothing is shared between threads.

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
  I64 (`cmd_laws.clv`).
- The server on the network oracle (`clever run --net`) gives byte-identical transcripts on
  the interpreter, natively and on wasm, read whole and 5 bytes at a time.
