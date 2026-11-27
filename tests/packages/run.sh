#!/usr/bin/env bash
# Packages (SPEC-v3 §8): the checks that are not differential runs. The workspace program
# tests/packages/ws/app/main.clvr runs in tools/difftest.py on every target.
#
#   1. ws_ref.py: main.expect is the model's;
#   2. errors/*/main.clvr: `clever check` fails with the text of expect.err;
#   3. the lock (§8.4): lockws/app is locked and built; then each lockws/variants/KIND
#      replaces its dependency's source, and `clever build` must fail printing every line
#      of KIND/expect (an empty expect: the change touches nothing app uses, and the build
#      must pass), until `clever lock --accept`; a changed toolchain and a missing lock
#      also block the build;
#   4. update review (§8.6): `clever update dep --to dep2 --review` against
#      lockws/review/dep.clvr prints lockws/review/expect.out (the laws re-proven by
#      `clever prove`); `--accept` points the manifest at it and the build passes;
#   5. store and fetch (§8.3): `clever fetch` copies the dependency into the store under
#      its content hash, from a path and from a git commit, and a manifest that names it by
#      hash alone builds from the store;
#   6. hermetic builds (§8.5): the workspace in two directories, built with no network
#      (when `unshare -rn` works), an empty environment and with unrelated variables set,
#      gives byte-identical locks, C and objects;
#   7. lib/crypto as a dependency: the surface of ws/app lists the crypto definitions it
#      uses (sha256 and what it calls, with its hardware intrinsics) and nothing else;
#   8. opacity/check.sh: the Lean module system hides a body from every tactic (PK2's
#      feasibility test).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
fail=0

python3 tests/packages/ws_ref.py --check

n=0
for d in tests/packages/errors/*; do
  set +e
  out=$("$C" check "$d/main.clvr" 2>&1)
  code=$?
  set -e
  want=$(cat "$d/expect.err")
  if [[ $code != 1 && $code != 2 ]] || [[ "$out" != *"$want"* ]]; then
    echo "FAIL $d (exit $code)"; echo "  got:  $out"; echo "  want: $want"; fail=1
  fi
  n=$((n + 1))
done
echo "package errors: $n fixtures"

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
L=tests/packages/lockws
fresh() { rm -rf "$T/app" "$T/dep"; cp -r "$L/app" "$L/dep" "$T/"; }
build() { "$C" build "$T/app" -o "$T/out" > "$T/build.log" 2>&1; }
fresh
"$C" lock --accept "$T/app" > /dev/null
build || { echo "FAIL lock: the locked workspace does not build"; cat "$T/build.log"; fail=1; }
n=0
for v in "$L"/variants/*; do
  kind=$(basename "$v")
  cp "$T/app/clever.lock" "$T/lock.saved"
  rm -rf "$T/dep"; cp -r "$L/dep" "$T/"; cp "$v/dep.clvr" "$T/dep/dep.clvr"
  set +e; build; code=$?; set -e
  if [[ ! -s $v/expect ]]; then
    [[ $code == 0 ]] || { echo "FAIL lock/$kind: an unused change blocks the build"; cat "$T/build.log"; fail=1; }
  else
    [[ $code == 1 ]] || { echo "FAIL lock/$kind: the build passed (exit $code)"; fail=1; }
    while IFS= read -r line; do
      grep -qxF -- "$line" "$T/build.log" || { echo "FAIL lock/$kind: missing \"$line\""; cat "$T/build.log"; fail=1; }
    done < "$v/expect"
    "$C" lock --accept "$T/app" > /dev/null
    build || { echo "FAIL lock/$kind: still blocked after --accept"; cat "$T/build.log"; fail=1; }
  fi
  # back to the base version for the next kind
  rm -rf "$T/dep"; cp -r "$L/dep" "$T/"; cp "$T/lock.saved" "$T/app/clever.lock"
  n=$((n + 1))
done
# a different compiler is a lock change
sed -i.bak -E 's/^toolchain clever sha256:[0-9a-f]+$/toolchain clever sha256:0000000000000000000000000000000000000000000000000000000000000000/' "$T/app/clever.lock"
set +e; build; code=$?; set -e
grep -q '^toolchain: clever changed from sha256:0000' "$T/build.log" && [[ $code == 1 ]] \
  || { echo "FAIL lock/toolchain: a changed compiler does not block the build"; cat "$T/build.log"; fail=1; }
rm "$T/app/clever.lock"
set +e; build; code=$?; set -e
grep -q 'no .*clever.lock: review the surface' "$T/build.log" && [[ $code == 1 ]] \
  || { echo "FAIL lock/missing: a build without a lock passes"; fail=1; }
echo "lock: $n surface changes, a toolchain change and a missing lock"

# 4. update review
Cabs=$(cd "$(dirname "$C")" && pwd)/$(basename "$C")
fresh
"$C" lock --accept "$T/app" > /dev/null
rm -rf "$T/dep2"; cp -r "$L/dep" "$T/dep2"; cp "$L/review/dep.clvr" "$T/dep2/dep.clvr"
(cd "$T" && "$Cabs" update dep --to dep2 --dir app --review) > "$T/review.out" 2>&1 || true
diff -u "$L/review/expect.out" "$T/review.out" || { echo "FAIL review: output differs"; fail=1; }
(cd "$T" && "$Cabs" update dep --to dep2 --dir app --accept) > /dev/null
grep -q '^dep = { path = "../dep2", hash = "sha256:[0-9a-f]\{64\}" }$' "$T/app/clever.toml" \
  || { echo "FAIL review: --accept did not point the manifest at dep2"; fail=1; }
build || { echo "FAIL review: the accepted update does not build"; cat "$T/build.log"; fail=1; }
echo "update review: golden output, --accept"

# 5. store and fetch
export CLEVER_CACHE="$T/cache"
fresh
"$C" fetch "$T/app" > "$T/fetch.log"
h=$(sed -n 's/^fetched dep \(sha256:[0-9a-f]*\)$/\1/p' "$T/fetch.log")
[[ -f "$T/cache/store/sha256-${h#sha256:}/dep.clvr" ]] || { echo "FAIL fetch: dep is not in the store"; fail=1; }
mkdir -p "$T/byhash"; cp "$L/app/main.clvr" "$T/byhash/"
printf '[package]\nname = "app"\n[deps]\ndep = { hash = "%s" }\n' "$h" > "$T/byhash/clever.toml"
"$C" lock --accept "$T/byhash" > /dev/null && "$C" build "$T/byhash" -o "$T/byhash/out" > /dev/null \
  || { echo "FAIL fetch: a dependency named by hash does not build from the store"; fail=1; }
cmp -s "$T/app/clever.lock" "$T/byhash/clever.lock" 2>/dev/null || "$C" lock --accept "$T/app" > /dev/null
cmp -s "$T/app/clever.lock" "$T/byhash/clever.lock" || { echo "FAIL fetch: the store copy has another surface"; fail=1; }
if command -v git > /dev/null; then
  rm -rf "$T/cache" "$T/gitdep"; cp -r "$L/dep" "$T/gitdep"
  git -C "$T/gitdep" init -q && git -C "$T/gitdep" add -A \
    && git -C "$T/gitdep" -c user.name=t -c user.email=t@t commit -qm dep
  rev=$(git -C "$T/gitdep" rev-parse HEAD)
  mkdir -p "$T/bygit"; cp "$L/app/main.clvr" "$T/bygit/"
  printf '[package]\nname = "app"\n[deps]\ndep = { git = "%s", rev = "%s", hash = "%s" }\n' "file://$T/gitdep" "$rev" "$h" > "$T/bygit/clever.toml"
  "$C" fetch "$T/bygit" > /dev/null && "$C" lock --accept "$T/bygit" > /dev/null \
    && "$C" build "$T/bygit" -o "$T/bygit/out" > /dev/null \
    || { echo "FAIL fetch: a git dependency pinned by hash does not fetch and build"; fail=1; }
  echo "fetch: path and git sources, a dependency named by its hash"
else
  echo "fetch: path source, a dependency named by its hash (git not installed: git source skipped)"
fi
unset CLEVER_CACHE

# 6. hermetic builds
H="$T/herm"
mkdir -p "$H/a" "$H/b/x/y" "$H/home"
cp -r "$L/app" "$L/dep" "$H/a/"; cp -r "$L/app" "$L/dep" "$H/b/x/y/"
NET=()
if unshare -rn true 2> /dev/null; then NET=(unshare -rn); fi
env -i PATH="$PATH" HOME="$H/home" ${NET[@]+"${NET[@]}"} "$Cabs" lock --accept "$H/a/app" > /dev/null
env -i PATH="$PATH" HOME="$H/home" ${NET[@]+"${NET[@]}"} "$Cabs" build "$H/a/app" -o "$H/a/out" > /dev/null
env -i PATH="$PATH" HOME="$H/home" LANG=C TZ=Pacific/Kiritimati SOURCE_DATE_EPOCH=1 CLEVER_UNRELATED=1 \
  ${NET[@]+"${NET[@]}"} "$Cabs" lock --accept "$H/b/x/y/app" > /dev/null
env -i PATH="$PATH" HOME="$H/home" LANG=C TZ=Pacific/Kiritimati SOURCE_DATE_EPOCH=1 CLEVER_UNRELATED=1 \
  ${NET[@]+"${NET[@]}"} "$Cabs" build "$H/b/x/y/app" -o "$H/b/x/y/out" > /dev/null
cmp "$H/a/app/clever.lock" "$H/b/x/y/app/clever.lock" || { echo "FAIL hermetic: locks differ"; fail=1; }
for f in "$H"/a/out/*; do
  cmp "$f" "$H/b/x/y/out/$(basename "$f")" || { echo "FAIL hermetic: $(basename "$f") differs"; fail=1; }
done
echo "hermetic: $(ls "$H/a/out" | wc -l | tr -d ' ') outputs byte-identical across directories and environments${NET[@]+ (no network)}"

# 7. lib/crypto's surface as seen by ws/app
set +e; "$C" lock tests/packages/ws/app > "$T/ws.lock" 2> /dev/null; set -e
for want in '^dep crypto$' '^  def crypto::sha256 fun ' '^  def crypto::sha256CompressHw fun ' \
            '^  intrinsic sha256Rounds4$' '^dep geom$' '^dep util.num$' '^  def util/num::Times3.apply fun '; do
  grep -q "$want" "$T/ws.lock" || { echo "FAIL crypto surface: no line $want"; fail=1; }
done
for absent in 'crypto::sha512' 'crypto::x25519' 'crypto::blake2b' 'util/num::area '; do
  if grep -q "$absent" "$T/ws.lock"; then echo "FAIL crypto surface: unused $absent is listed"; fail=1; fi
done
echo "crypto surface: $(grep -c '^  def crypto::' "$T/ws.lock") crypto definitions used by ws/app"

# 8. opacity
tests/packages/opacity/check.sh || fail=1

exit $fail
