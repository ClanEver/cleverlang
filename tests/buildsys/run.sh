#!/usr/bin/env bash
# The incremental build system (Clever/Pkg/Build.lean, Clever/Flow/Cache.lean,
# Backend.C.emitCSplitWith, Clever/Cli/Pkg.lean):
#
#   1. workspace: three packages (tests/buildsys/ws), `[[bin]]` and two `[[test]]`s; `clever
#      lock --accept`, `clever build` and `clever test-pkg` over the workspace;
#   2. capability budgets: a dependency declared `caps = []` that takes `Fs` fails `clever
#      build` (also with --no-lock) and `clever lock`; `caps = ["Fs"]` builds;
#   3. dependency conflicts: the same content at two paths is one package; two versions of a
#      package whose types stay private coexist (distinct symbols, each caller sees its own);
#      two versions whose type is in a public API fail with both hashes, the requesters and an
#      `[override]` snippet, and adding that snippet makes the build pass;
#   4. split units: --dev, --release and --asan builds of tests/buildsys/equiv (heap, recursion
#      with stack checks, `par for`, data) and of tests/io programs print exactly what the
#      single-unit build prints, with the same exit code;
#   5. cache soundness: a --no-cache build and a cached build write byte-identical C units,
#      and so do the parallel and the sequential (CLEVER_FLOW_SEQUENTIAL=1) optimizer;
#      editing one private function recompiles one unit and re-optimizes only the functions
#      whose inputs changed; a no-op rebuild takes < 150 ms; the Flow cache survives a
#      line-shifting edit elsewhere with identical C.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export CLEVER_BUILD_CACHE="$T/cache"
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }

# ---- 1. workspace
cp -r tests/buildsys/ws "$T/ws"
"$C" lock --accept "$T/ws" > "$T/lock.log" 2>&1 || { bad "workspace lock"; cat "$T/lock.log"; }
"$C" build "$T/ws" > "$T/build.log" 2>&1 || { bad "workspace build"; cat "$T/build.log"; }
grep -q '^built node (dev, ' "$T/build.log" && [[ -x $T/ws/packages/node/build/node ]] \
  && [[ -f $T/ws/packages/wire/build/wire.c && -f $T/ws/packages/crypto/build/crypto.c ]] \
  || { bad "workspace: members not built"; cat "$T/build.log"; }
out=$("$T/ws/packages/node/build/node")
want=$'15833508360044788621\n7763959600974169666\n12345'
[[ "$out" == "$want" ]] || bad "workspace: node printed $out"
"$C" test-pkg "$T/ws" > "$T/test.log" 2>&1 || { bad "workspace tests"; cat "$T/test.log"; }
grep -q '^PASS unit' "$T/test.log" && grep -q '^PASS roundtrip' "$T/test.log" && grep -q '^tests: 2 passed, 0 failed' "$T/test.log" \
  || { bad "workspace: test report"; cat "$T/test.log"; }
"$C" build "$T/ws" --package node --release > "$T/rel.log" 2>&1 && grep -q '^built node (release, ' "$T/rel.log" \
  || { bad "workspace: --package node --release"; cat "$T/rel.log"; }
[[ "$("$T/ws/packages/node/build/node")" == "$want" ]] || bad "workspace: release output"
set +e; "$C" build "$T/ws" --package nope > "$T/nope.log" 2>&1; code=$?; set -e
[[ $code != 0 ]] && grep -q 'no member of the workspace' "$T/nope.log" || bad "workspace: --package of no member"
ok "workspace: 3 packages, [[bin]], 2 [[test]]s, --package, profiles"

# ---- 2. capability budgets
cp -r tests/buildsys/caps "$T/caps"
for args in "--dev" "--dev --no-lock"; do
  set +e; "$C" build "$T/caps/app" $args > "$T/caps.log" 2>&1; code=$?; set -e
  [[ $code != 0 ]] && grep -q 'capability budget: dependency `jsonish`.*caps = \[\].*uses capability `Fs` (`jsonish::sneaky` takes it)' "$T/caps.log" \
    || { bad "caps: \`caps = []\` with Fs not rejected ($args)"; cat "$T/caps.log"; }
done
set +e; "$C" lock "$T/caps/app" > "$T/caps.log" 2>&1; code=$?; set -e
[[ $code != 0 ]] && grep -q 'capability budget' "$T/caps.log" || { bad "caps: clever lock does not check budgets"; cat "$T/caps.log"; }
grep -q 'pure' "$T/caps.log" && bad "caps: the pure dependency was blamed"
sed -i.bak 's/jsonish = { path = "..\/jsonish", caps = \[\] }/jsonish = { path = "..\/jsonish", caps = ["Fs"] }/' "$T/caps/app/clever.toml"
"$C" build "$T/caps/app" --dev --no-lock > "$T/caps.log" 2>&1 || { bad "caps: caps = [\"Fs\"] does not build"; cat "$T/caps.log"; }
ok "caps: a budget violation fails build and lock; a declared capability builds"

# ---- 3. dependency conflicts
cp -r tests/buildsys/conflict "$T/conflict"
"$C" build "$T/conflict/dedupe/app" --dev --no-lock > "$T/c.log" 2>&1 || { bad "conflict/dedupe"; cat "$T/c.log"; }
[[ "$("$T/conflict/dedupe/app/build/app")" == $'21\n22' ]] || bad "conflict/dedupe output"
ok "conflict: identical content at two paths is one package"
"$C" build "$T/conflict/private/app" --dev --no-lock > "$T/c.log" 2>&1 || { bad "conflict/private"; cat "$T/c.log"; }
[[ "$("$T/conflict/private/app/build/app")" == $'11\n12' ]] || bad "conflict/private output"
"$C" lock --accept "$T/conflict/private/app" > /dev/null 2>&1 || bad "conflict/private: lock"
grep -q '^\[codec__' "$T/conflict/private/app/clever.lock" || grep -q 'codec__' "$T/conflict/private/app/clever.lock" \
  || bad "conflict/private: the isolated version is not in the lock"
ok "conflict: two private versions coexist (codec v1 -> 11, codec v2 -> 12)"
set +e; "$C" build "$T/conflict/public/app" --dev --no-lock > "$T/c.log" 2>&1; code=$?; set -e
h1=$(grep -o 'sha256:[0-9a-f]\{64\} at .*shape1' "$T/c.log" | head -1)
h2=$(grep -o 'sha256:[0-9a-f]\{64\} at .*shape2' "$T/c.log" | head -1)
[[ $code != 0 && -n $h1 && -n $h2 ]] && grep -q 'required by `pa`' "$T/c.log" && grep -q 'required by `pb`' "$T/c.log" \
  && grep -q "exposes \`shape\`'s type \`Point\`" "$T/c.log" && grep -q '^\[override\]$' "$T/c.log" \
  || { bad "conflict/public: diagnostic"; cat "$T/c.log"; }
sed -n '/^\[override\]$/,$p' "$T/c.log" > "$T/override.toml"
printf '\n' >> "$T/conflict/public/app/clever.toml"
cat "$T/override.toml" >> "$T/conflict/public/app/clever.toml"
"$C" lock --accept "$T/conflict/public/app" > /dev/null 2>&1 || bad "conflict/public: lock after override"
"$C" build "$T/conflict/public/app" --dev > "$T/c.log" 2>&1 || { bad "conflict/public: build after override"; cat "$T/c.log"; }
[[ "$("$T/conflict/public/app/build/app")" == $'3\n7' ]] || bad "conflict/public: output after override"
ok "conflict: a public-API clash names both hashes and the [override] that resolves it"

# ---- 4. split units vs one unit
progs="tests/buildsys/equiv/equiv.clvr tests/io/hello.clvr tests/io/async_sim.clvr tests/stack/exe.clvr"
n=0
for f in $progs; do
  stem=$(basename "$f" .clvr)
  "$C" c "$f" --exe -o "$T/$stem.one" > /dev/null 2>&1 || { bad "split: $f single unit"; continue; }
  set +e; want=$("$T/$stem.one" < /dev/null 2>&1); wcode=$?; set -e
  for prof in --dev --release --asan; do
    "$C" c "$f" --exe --split-units $prof -o "$T/$stem$prof" > "$T/s.log" 2>&1 || { bad "split: $f $prof"; cat "$T/s.log"; continue; }
    set +e; got=$("$T/$stem$prof" < /dev/null 2>&1); gcode=$?; set -e
    [[ "$got" == "$want" && $gcode == $wcode ]] || bad "split: $f $prof printed/exit differ (exit $gcode vs $wcode)"
    n=$((n + 1))
  done
  "$C" c "$f" --exe --cache -o "$T/$stem.cache" > "$T/s.log" 2>&1 || { bad "split: $f --cache (single unit)"; cat "$T/s.log"; }
  set +e; got=$("$T/$stem.cache" < /dev/null 2>&1); gcode=$?; set -e
  [[ "$got" == "$want" && $gcode == $wcode ]] || bad "split: $f --cache differs"
done
ok "split units: $n builds (--dev, --release, --asan) agree with the single unit, ASan+UBSan clean"

# ---- 5. cache soundness and incrementality
cp -r tests/buildsys/ws "$T/inc"
node="$T/inc/packages/node"
CLEVER_BUILD_DUMP="$T/cold" "$C" build "$node" --no-lock --no-cache > /dev/null 2>&1 || bad "inc: cold --no-cache build"
cold_out=$("$node/build/node")
CLEVER_BUILD_DUMP="$T/warm" "$C" build "$node" --no-lock > "$T/i.log" 2>&1 || bad "inc: cached build"
diff -r "$T/cold" "$T/warm" > /dev/null || bad "inc: --no-cache and cached C units differ"
CLEVER_FLOW_SEQUENTIAL=1 CLEVER_BUILD_DUMP="$T/seq" "$C" build "$node" --no-lock --no-cache > /dev/null 2>&1 || bad "inc: sequential optimizer build"
diff -r "$T/cold" "$T/seq" > /dev/null || bad "inc: the parallel and the sequential optimizer write different C"
CLEVER_FLOW_SEQUENTIAL=1 CLEVER_BUILD_DUMP="$T/eqseq" "$C" c tests/buildsys/equiv/equiv.clvr --exe --dev --no-cache -o "$T/eqs" > /dev/null 2>&1
CLEVER_BUILD_DUMP="$T/eqpar" "$C" c tests/buildsys/equiv/equiv.clvr --exe --dev --no-cache -o "$T/eqp" > /dev/null 2>&1
diff -r "$T/eqseq" "$T/eqpar" > /dev/null || bad "inc: equiv: the parallel and the sequential optimizer write different C"
[[ "$("$node/build/node")" == "$cold_out" ]] || bad "inc: cached build behaves differently"
rm -rf "$T/cache/out"
"$C" build "$node" --no-lock > "$T/i.log" 2>&1
grep -Eq 'units: ([0-9]+) cached, 0 compiled, Flow cache ([0-9]+)/\2 hits' "$T/i.log" || { bad "inc: a warm rebuild missed a cache"; cat "$T/i.log"; }
# one private function edited: one unit compiled, the other functions from the Flow cache
sed -i.bak 's/private fun salt(): U64 = 7u64/private fun salt(): U64 = 8u64/' "$node/node.clvr"
CLEVER_BUILD_DUMP="$T/edit" "$C" build "$node" --no-lock > "$T/i.log" 2>&1 || bad "inc: build after edit"
line=$(grep '^built node' "$T/i.log")
units=$(echo "$line" | sed -E 's/.*\(dev, ([0-9]+) units: ([0-9]+) cached, ([0-9]+) compiled, Flow cache ([0-9]+)\/([0-9]+) hits.*/\1 \2 \3 \4 \5/')
read -r N cached compiled hits M <<< "$units"
[[ $compiled == 1 && $cached == $((N - 1)) ]] || bad "inc: an edit of one function compiled $compiled units ($line)"
[[ $hits -ge $((M - 3)) && $hits -lt $M ]] || bad "inc: Flow cache $hits/$M after editing one function ($line)"
[[ "$("$node/build/node" | sed -n 2p)" == "7763959600974169677" ]] || bad "inc: the edit is not in the binary"
CLEVER_BUILD_DUMP="$T/editcold" "$C" build "$node" --no-lock --no-cache > /dev/null 2>&1
diff -r "$T/edit" "$T/editcold" > /dev/null || bad "inc: after the edit, cached and --no-cache C differ"
# an edit that shifts every line below it (positions are not in the keys; sites are rebuilt)
{ head -1 "$T/inc/packages/wire/wire.clvr"; printf '\n\n// two lines more\n'; tail -n +2 "$T/inc/packages/wire/wire.clvr"; } > "$T/w.tmp"
mv "$T/w.tmp" "$T/inc/packages/wire/wire.clvr"
CLEVER_BUILD_DUMP="$T/shift" "$C" build "$node" --no-lock > "$T/i.log" 2>&1 || bad "inc: build after a line shift"
CLEVER_BUILD_DUMP="$T/shiftcold" "$C" build "$node" --no-lock --no-cache > /dev/null 2>&1
diff -r "$T/shift" "$T/shiftcold" > /dev/null || bad "inc: after a line shift, cached and --no-cache C differ"
# no-op
"$C" build "$node" --no-lock > /dev/null 2>&1
t0=$(python3 -c 'import time; print(time.time())')
"$C" build "$node" --no-lock > "$T/i.log" 2>&1
t1=$(python3 -c 'import time; print(time.time())')
ms=$(python3 -c "print(int(($t1 - $t0) * 1000))")
grep -q 'up to date' "$T/i.log" || bad "inc: a no-op rebuild was not up to date"
[[ $ms -lt 150 ]] || bad "inc: a no-op rebuild took $ms ms"
ok "cache: cached = --no-cache C, one edit -> 1 unit ($cached/$N cached, Flow $hits/$M), no-op ${ms} ms"

# ---- freestanding: a relocatable object with no undefined symbol
mkdir -p "$T/fs"
cat > "$T/fs/clever.toml" <<'EOF'
[package]
name = "fsdemo"
[[bin]]
name = "fsdemo"
entry = "fs.clvr"
EOF
cat > "$T/fs/fs.clvr" <<'EOF'
package fsdemo

export fun mix3(a: U64, b: U64, c: U64): U64 = (a ^ b) +% (c *% 3u64)
EOF
"$C" build "$T/fs" --freestanding --no-lock > "$T/f.log" 2>&1 && [[ -f $T/fs/build/fsdemo.o ]] \
  && [[ -z "$(nm -u "$T/fs/build/fsdemo.o")" ]] || { bad "freestanding object"; cat "$T/f.log"; }
ok "freestanding: one object, 0 undefined symbols"

if [[ $fail == 0 ]]; then echo "buildsys: all passed"; else echo "buildsys: FAILED"; fi
exit $fail
