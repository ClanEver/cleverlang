#!/usr/bin/env bash
# apps/kv: the Redis-compatible server (apps/kv/README.md).
# 1. the laws: RESP2 round trips, the parser's bounds, the table against its Map model
#    (`clever test`); the parser's @noabort obligations (`clever prove`);
# 2. a session over the network oracle (apps/kv/tests/session.net: six clients, pipelined
#    commands, expiry, lists, errors) on the interpreter, natively and on wasm, read whole
#    and in pieces of 5 bytes, against the recorded transcripts;
# 3. natively over TCP on localhost (skipped when the server cannot listen): a client that
#    sends a 1 MiB value and 1000 pipelined commands in pieces of 7 bytes, and a session over
#    300 keys checked against a model (pipelined batches, multi-key commands, KEYS, SCAN,
#    QUIT behind waiting replies, clients leaving with replies in flight), on one loop, on
#    3 loops sharing the locked stripes (--threads 3) and on 3 shards (--shards 3).
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=$PWD/out/kv
rm -rf "$OUT"
mkdir -p "$OUT"
K=apps/kv
fail() { echo "kv: $*"; exit 1; }

"$CLEVER" test $K/resp.clvr --n 60 > "$OUT/resp.laws" || { cat "$OUT/resp.laws"; fail "RESP laws"; }
"$CLEVER" test $K/table_laws.clvr --n 50 > "$OUT/table.laws" || { cat "$OUT/table.laws"; fail "table laws"; }
"$CLEVER" test $K/cmd_laws.clvr --n 100 > "$OUT/cmd.laws" || { cat "$OUT/cmd.laws"; fail "command laws"; }
# the parser's @noabort obligations (decimalAt, lineEnd, parseInline, parseCommand): the
# build fails if any trap site is left (`clever prove apps/kv/resp.clvr` names each)
"$CLEVER" c $K/resp.clvr --require-noabort -o "$OUT/resp.c" > "$OUT/resp.noabort" 2>&1 \
  || { cat "$OUT/resp.noabort"; fail "the parser's @noabort obligations"; }
grep -c '^@noabort' $K/resp.clvr | grep -q '^4$' || fail "resp.clvr should have four @noabort functions"

"$CLEVER" c $K/main.clvr --exe -o "$OUT/kv"
"$CLEVER" wasm $K/main.clvr -o "$OUT/kv.wasm"
n=0
for chunk in 65536 5; do
  want=$K/tests/session; [ $chunk = 5 ] && want=$K/tests/session5
  for h in interp native wasm; do
    d=$OUT/$h.$chunk
    mkdir -p "$d"
    case $h in
      interp) "$CLEVER" run $K/main.clvr main --net $K/tests/session.net --clock 1000000000 -- --seed 1 --chunk $chunk \
                > "$d/out" 2> "$d/err" ;;
      native) CLEVER_NET=$K/tests/session.net CLEVER_CLOCK=1000000000 "$OUT/kv" --seed 1 --chunk $chunk > "$d/out" 2> "$d/err" ;;
      wasm) CLEVER_NET=$K/tests/session.net CLEVER_CLOCK=1000000000 "$NODE" tests/io/main.mjs "$OUT/kv.wasm" --seed 1 --chunk $chunk \
                > "$d/out" 2> "$d/err" ;;
    esac
    cmp -s "$want.out" "$d/out" && cmp -s "$want.err" "$d/err" \
      || { diff "$want.err" "$d/err" | head; fail "the oracle session ($h, chunk $chunk) differs"; }
    n=$((n + 1))
  done
done

tcp="skipped (cannot listen)"
for attempt in 1 2 3; do
  port=$((20000 + RANDOM % 20000))
  "$OUT/kv" --port $port --seed 2 > "$OUT/tcp.out" 2> "$OUT/tcp.err" &
  server=$!
  for _ in $(seq 100); do
    grep -q listening "$OUT/tcp.err" 2>/dev/null && break
    kill -0 $server 2>/dev/null || break
    sleep 0.05
  done
  if grep -q listening "$OUT/tcp.err"; then
    python3 $K/tests/client.py $port || { kill $server; fail "the TCP client's replies differ"; }
    kill $server; wait $server 2>/dev/null || true
    # the append-only file: written by one server, replayed by the next
    mkdir -p "$OUT/aof"
    for round in 1 2; do
      rm -f "$OUT/aof.err"
      CLEVER_ROOT="$OUT/aof" "$OUT/kv" --port $port --seed 3 --aof kv.aof > /dev/null 2> "$OUT/aof.err" &
      server=$!
      for _ in $(seq 100); do grep -q listening "$OUT/aof.err" 2>/dev/null && break; sleep 0.05; done
      if [ $round = 1 ]; then
        python3 $K/tests/client.py $port aof-write || { kill $server; fail "the append-only file's writes"; }
      else
        python3 $K/tests/client.py $port aof-read || { kill $server; fail "the append-only file was not replayed"; }
        grep -q 'replayed' "$OUT/aof.err" || { kill $server; fail "no replay reported"; }
      fi
      kill $server; wait $server 2>/dev/null || true
    done
    # the shard-spanning session against one loop, then the same clients against 3 shards
    rm -f "$OUT/one.err"
    "$OUT/kv" --port $port --seed 5 > /dev/null 2> "$OUT/one.err" &
    server=$!
    for _ in $(seq 100); do grep -q listening "$OUT/one.err" 2>/dev/null && break; sleep 0.05; done
    python3 $K/tests/client.py $port shards || { kill $server; fail "the shard session differs on one loop"; }
    kill $server; wait $server 2>/dev/null || true
    for mode in threads shards; do
      rm -f "$OUT/thr.err"
      CLEVER_THREADS=4 "$OUT/kv" --port $port --seed 4 --$mode 3 > /dev/null 2> "$OUT/thr.err" &
      server=$!
      for _ in $(seq 100); do grep -q listening "$OUT/thr.err" 2>/dev/null && break; sleep 0.05; done
      python3 $K/tests/client.py $port || { kill $server; fail "the TCP client's replies differ with --$mode 3"; }
      python3 $K/tests/client.py $port shards || { kill $server; fail "the multi-key session differs with --$mode 3"; }
      kill $server; wait $server 2>/dev/null || true
    done
    tcp="ok (one loop, 3 loops on the locked stripes, 3 shards; the append-only file replayed)"
    break
  fi
  wait $server 2>/dev/null || true
done
echo "kv: laws ok, @noabort parser proven, $n oracle runs agree (interp, native, wasm), TCP on localhost $tcp"
