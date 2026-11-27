#!/usr/bin/env bash
# Secret data: what the differential suite cannot see (SPEC-v1 §9.6).
#
#   1. Labels do not change the code: tests/sec/labels.clvr and its copy with its types
#      labelled (`U64` as `Secret<U64>`, the elements of `Array<U8, 16>`, `Vec<U8, 16>`)
#      compile to byte-identical C (native and wasm dialect).
#   2. Clever/Tests/Secrecy.lean: the wasm expansion and the model term of `ctSelect`
#      against its reference semantics for every mask word; checker unit tests.
#   3. tests/sec/check_ct.py: no conditional branch (beyond the listed public ones) and
#      the expected number of value barriers in the arm64 assembly at -O1, -O2, -O3, -Os,
#      and no `if` / `br_if` in the wasm from the LLVM route.
#   4. tests/sec/check_tbl16.py: `tbl16` on every lowering (SKIP_TBL16=1 leaves it out).
#
# 1 also covers the hardware intrinsics: the AES kernels of tests/hw/aes_kernel.clvr with every
# byte array Secret compile to the same C.
#
# The error cases (tests/cases/err_sec_*) and the value tests (tests/cases/sec_*) run in
# tests/run.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
[[ "${SKIP_BUILD:-0}" == 1 ]] || lake build clever 2>&1 | tail -n 1
CLEVER=.lake/build/bin/clever
OUT=out/sec
mkdir -p "$OUT"

echo "== labels do not change the generated code"
# every type position: `U64` as a word (`toU64`, `truncU64` and the suffix `u64` are not),
# `Array<U8, 16>`, and `Vec<U8, 16>` as a declared type (not `Vec<U8, 16>.loadLe`)
perl -pe 'next if m{^\s*//}; s/\bU64\b/Secret<U64>/g; s/\bArray<U8, 16>/Array<Secret<U8>, 16>/g; s/(: )(Vec<U8, 16>)(?= =)/$1Secret<$2>/g' tests/sec/labels.clvr > "$OUT/labels_secret.clvr"
for t in 'Secret<U64>' 'Array<Secret<U8>, 16>' ': Secret<Vec<U8, 16>> ='; do
  grep -qF "$t" "$OUT/labels_secret.clvr"
done
"$CLEVER" check "$OUT/labels_secret.clvr" > /dev/null
for cmd in c wasm-c; do
  "$CLEVER" $cmd tests/sec/labels.clvr -o "$OUT/labels_public.$cmd.c"
  "$CLEVER" $cmd "$OUT/labels_secret.clvr" -o "$OUT/labels_secret.$cmd.c"
  if cmp -s "$OUT/labels_public.$cmd.c" "$OUT/labels_secret.$cmd.c"; then
    echo "ok   clever $cmd: byte-identical ($(wc -c < "$OUT/labels_public.$cmd.c" | tr -d ' ') bytes)"
  else
    echo "FAIL clever $cmd: the secret-labelled copy compiles to different C"
    diff "$OUT/labels_public.$cmd.c" "$OUT/labels_secret.$cmd.c" | head -20
    exit 1
  fi
done

# every byte array and vector result of the AES kernels
perl -pe 's/\bArray<U8,/Array<Secret<U8>,/g; s/\): Vec<U8, 16> =/): Secret<Vec<U8, 16>> =/' \
  tests/hw/aes_kernel.clvr > "$OUT/aes_secret.clvr"
[[ $(grep -c 'Secret<U8>' "$OUT/aes_secret.clvr") -ge 4 ]]
for cmd in c wasm-c; do
  "$CLEVER" $cmd tests/hw/aes_kernel.clvr -o "$OUT/aes_public.$cmd.c"
  "$CLEVER" $cmd "$OUT/aes_secret.clvr" -o "$OUT/aes_secret.$cmd.c"
  if cmp -s "$OUT/aes_public.$cmd.c" "$OUT/aes_secret.$cmd.c"; then
    echo "ok   clever $cmd: the AES kernels on secrets are byte-identical"
  else
    echo "FAIL clever $cmd: the AES kernels on secrets compile to different C"
    diff "$OUT/aes_public.$cmd.c" "$OUT/aes_secret.$cmd.c" | head -20
    exit 1
  fi
done

echo "== primitives against their reference semantics; checker unit tests"
lake env lean Clever/Tests/Secrecy.lean
lake env lean --run Clever/Tests/Secrecy.lean > "$OUT/CtModel.lean"
lake env lean "$OUT/CtModel.lean"
echo "ok   expand? and emitLean of ctBool / ctSelect agree with eval ($(grep -c '^#guard' "$OUT/CtModel.lean") model guards)"

echo "== branches and barriers in the generated code"
python3 tests/sec/check_ct.py
if [[ "${SKIP_TBL16:-0}" != 1 ]]; then  # tests/run.sh has it as a section of its own
  echo "== tbl16 on every lowering: values, branches, data-dependent addresses"
  python3 tests/sec/check_tbl16.py
fi
echo "tests/sec: all checks passed"
