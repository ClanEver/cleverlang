#!/usr/bin/env bash
# apps/kv/bench/run.sh [KV_BINARY] [OUT_DIR]: kv against redis-server and valkey-server.
# Takes the host benchmark lock (retrying every 30 s) and runs each configuration only when
# the 1-minute load is below 8, recording the load before every run. Persistence is off on
# every server. For each server configuration: `redis-benchmark -t set,get,incr,lpush,mget
# -n 1000000 -r 100000 -c 50 --threads 4 --csv` with -P 1 and -P 16 (10,000,000 requests: a
# million pipelined ones take under a second, which redis-benchmark times in milliseconds),
# then memory per key:
# RSS after loading 1,000,000 keys (`key:N` -> 16-byte value, pipelined with redis-cli --pipe)
# minus RSS before, divided by the keys. Results: OUT_DIR/results.csv and memory.csv.
set -u
W=${CLEVER_WT:-$(cd "$(dirname "$0")/../../../.." && pwd)}
KV=${1:-$W/kv/out/kv-bench/kv}
OUT=${2:-$W/kv/out/kv-bench}
mkdir -p "$OUT"
RB=/opt/homebrew/bin/redis-benchmark
RC=/opt/homebrew/bin/redis-cli
LOCKED=${BENCH_LOCK_HELD:-0}
if [ "$LOCKED" != 1 ]; then
  until mkdir $W/.hostbench.lock 2>/dev/null; do sleep 30; done
  trap 'rm -rf $W/.hostbench.lock' EXIT
fi
load() { sysctl -n vm.loadavg | awk '{print $2}'; }
waitload() { while awk -v l="$(load)" 'BEGIN{exit !(l >= 8)}'; do sleep 30; done; }
port=17000
start() {  # start NAME CMD...: start a server on $port, wait until it answers PING
  "$@" > "$OUT/server.log" 2>&1 &
  pid=$!
  for _ in $(seq 100); do $RC -p $port ping > /dev/null 2>&1 && return 0; sleep 0.1; done
  echo "cannot start: $*"; return 1
}
stop() { kill $pid 2>/dev/null; wait $pid 2>/dev/null; sleep 0.5; }
rss() { ps -o rss= -p $pid | tr -d ' '; }
echo "server,config,pipeline,load,test,rps,avg_ms,min_ms,p50_ms,p95_ms,p99_ms,max_ms" > "$OUT/results.csv"
echo "server,config,load,keys,rss_before_kb,rss_after_kb,bytes_per_key" > "$OUT/memory.csv"
python3 - "$OUT/load.proto" <<'PY'
import sys
with open(sys.argv[1], "wb") as f:
    for i in range(1000000):
        k = b"key:%d" % i
        v = b"v" * 16
        f.write(b"*3\r\n$3\r\nSET\r\n$%d\r\n%s\r\n$16\r\n%s\r\n" % (len(k), k, v))
PY
configs=(
  # /opt/homebrew/bin/redis-server is Valkey's compatibility link on this host (Homebrew's
  # valkey 9.1.3); no other Redis is installed
  "valkey|io-threads 1|/opt/homebrew/bin/valkey-server --port $port --save '' --appendonly no --io-threads 1"
  "valkey|io-threads 4|/opt/homebrew/bin/valkey-server --port $port --save '' --appendonly no --io-threads 4"
  "valkey|io-threads 8|/opt/homebrew/bin/valkey-server --port $port --save '' --appendonly no --io-threads 8"
  "kv|one loop|env CLEVER_THREADS=2 $KV --port $port --seed 1"
  "kv|threads 4|env CLEVER_THREADS=6 $KV --port $port --seed 1 --threads 4"
  "kv|threads 8|env CLEVER_THREADS=10 $KV --port $port --seed 1 --threads 8"
)
for c in "${configs[@]}"; do
  IFS='|' read -r name conf cmd <<< "$c"
  for P in 1 16; do
    waitload
    l=$(load)
    eval start $cmd || continue
    n=1000000; [ $P = 16 ] && n=${N16:-10000000}   # P16 at 1M requests is too short to time
    $RB -p $port -t set,get,incr,lpush,mget -n $n -r 100000 -c 50 -P $P --threads 4 --csv 2> /dev/null \
      | tail -n +2 | tr -d '"' | while IFS=, read -r test rest; do echo "$name,$conf,$P,$l,$test,$rest"; done >> "$OUT/results.csv"
    stop
  done
  waitload
  l=$(load)
  eval start $cmd || continue
  before=$(rss)
  $RC -p $port --pipe < "$OUT/load.proto" > /dev/null
  keys=$($RC -p $port dbsize)
  sleep 1
  after=$(rss)
  echo "$name,$conf,$l,$keys,$before,$after,$(( (after - before) * 1024 / keys ))" >> "$OUT/memory.csv"
  stop
done
cat "$OUT/results.csv" "$OUT/memory.csv"
