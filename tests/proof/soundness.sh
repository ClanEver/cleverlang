#!/usr/bin/env bash
# Regression tests for proof-system soundness, extern axiom forgery, Key.lean JSON parsing,
# and Expr.unreachable trap semantics.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/proof-soundness
rm -rf "$OUT"
mkdir -p "$OUT"
bad=0

expect_reject() {
  local label="$1" file="$2" pattern="$3"
  set +e
  "$CLEVER" prove "$file" -o "$OUT/$label.proofs.json" --cache "$OUT/cache" > "$OUT/$label.out" 2>&1
  local rc=$?
  set -e
  if [[ $rc -eq 0 ]]; then
    echo "FAIL [$label]: expected rejection (nonzero exit), got 0"
    cat "$OUT/$label.out"
    bad=1
    return
  fi
  if ! grep -Eq "$pattern" "$OUT/$label.out"; then
    echo "FAIL [$label]: rejected (exit $rc) but output did not match /$pattern/:"
    cat "$OUT/$label.out"
    bad=1
    return
  fi
  echo "ok   [$label]: rejected (exit $rc)"
}

# 1. Cross-kernel circular proofs of False
expect_reject "cycle_kernel_qual" "tests/proof/err_cycle_kernel_qualified.clv" "law cycle"
expect_reject "cycle_model_qual"  "tests/proof/err_cycle_model_qualified.clv"  "law cycle"
expect_reject "cycle_obfuscated"  "tests/proof/err_cycle_obfuscated.clv"       "cannot use Lean lemma.*depend on Clever kernel axioms"

# 2. Forged extern / kernel axioms from proof text (must be caught by proof_audit EXTRA)
expect_reject "forged_extern" "tests/proof/err_forged_extern_axiom.clv" "proof text adds declaration Model\.L\.extern\.fake\.ensures_0"
expect_reject "forged_kernel" "tests/proof/err_forged_kernel_axiom.clv" "proof text adds declaration Model\.kernel\.forged"

# 3. Clever kernel law depending on Lean-proven lemma must surface as `proven (clever kernel + lean)`
"$CLEVER" prove tests/proof/kernel_uses_lean.clv -o "$OUT/kernel_uses_lean.proofs.json" --cache "$OUT/cache" > "$OUT/kernel_uses_lean.out" 2>&1
if ! grep -q "proven (clever kernel + lean)  kernel_using_lean" "$OUT/kernel_uses_lean.out"; then
  echo "FAIL [kernel_uses_lean]: expected 'proven (clever kernel + lean)' for kernel_using_lean:"
  cat "$OUT/kernel_uses_lean.out"
  bad=1
else
  echo "ok   [kernel_uses_lean]: surfaced as proven (clever kernel + lean)"
fi

# 4. Key.lean JSON parser immunity to escaped-quote spoofing, header/Eq.lawful cache keys,
#    isExternAxiom validation, and Expr.unreachable trap semantics (CoreSem, FromCore, LeanModel)
cat > "$OUT/test_key.lean" <<'EOF'
import Clever.Proof.Key
import Clever.Proof.Prove
import Clever.Kernel.CoreSem
import Clever.Kernel.FromCore

open Clever.Proof

def main : IO UInt32 := do
  -- 1) Escaped quote injection in message must NOT spoof status or key
  let spoof := "{ \"version\": 1, \"lean\": \"4.34.0\", \"source\": \"x.clv\", \"laws\": [ { \"name\": \"L\", \"kind\": \"law\", \"key\": \"sha256:abc\", \"status\": \"failed\", \"message\": \"bad\\\", \\\"status\\\": \\\"proven\\\"\" } ] }\n"
  let (ver, es) := parseManifest spoof
  let [e] := es
    | IO.eprintln s!"parseManifest failed: ver={ver}, len={es.length}"; return 1
  unless ver == "4.34.0" && e.status == "failed" do
    IO.eprintln s!"escaped-quote spoof succeeded: ver={ver}, status={e.status}"
    return 1
  let line := "{ \"name\": \"L\", \"message\": \"x\\\", \\\"status\\\": \\\"proven\\\"\", \"status\": \"failed\" }"
  unless fieldOf line "status" == some "failed" do
    IO.eprintln s!"fieldOf spoof succeeded: {repr (fieldOf line "status")}"
    return 1

  -- 2) m.header change must invalidate cache key
  let law1 : Clever.Backend.LeanModel.LawPart :=
    { name := "L", lean := "L", kind := "law", stmt := "def L.stmt : Prop := True", proof := ["trivial"], unproved := false }
  let m1 : Clever.Backend.LeanModel.ModelParts :=
    { header := "set_option autoImplicit true\n", prelude := "p", decls := "d", laws := [law1], tail := "t" }
  let m2 : Clever.Backend.LeanModel.ModelParts :=
    { m1 with header := "set_option autoImplicit false\n" }
  let [k1] := keys "4.34.0" m1 | IO.eprintln "keys m1 failed"; return 1
  let [k2] := keys "4.34.0" m2 | IO.eprintln "keys m2 failed"; return 1
  unless k1.key != k2.key do
    IO.eprintln "m.header change did not change law cache key!"
    return 1

  -- 3) Implicit Eq.lawful$ change must invalidate dependent law cache key
  let eqLaw1 : Clever.Backend.LeanModel.LawPart :=
    { name := "Eq.lawful<R>", lean := "Eq.lawful$R", kind := "law", stmt := "def Eq.lawful$R.stmt : Prop := True", proof := ["trivial"], unproved := false }
  let eqLaw2 : Clever.Backend.LeanModel.LawPart :=
    { eqLaw1 with proof := ["exact True.intro"] }
  let userLaw : Clever.Backend.LeanModel.LawPart :=
    { name := "Eq.reflexive<R>", lean := "Eq.reflexive$R", kind := "law", stmt := "def Eq.reflexive$R.stmt : Prop := True", proof := ["clever_eq_laws"], unproved := false }
  let me1 : Clever.Backend.LeanModel.ModelParts := { m1 with laws := [eqLaw1, userLaw] }
  let me2 : Clever.Backend.LeanModel.ModelParts := { m1 with laws := [eqLaw2, userLaw] }
  let [_, ku1] := keys "4.34.0" me1 | IO.eprintln "keys me1 failed"; return 1
  let [_, ku2] := keys "4.34.0" me2 | IO.eprintln "keys me2 failed"; return 1
  unless ku1.key != ku2.key do
    IO.eprintln "Eq.lawful$ change did not invalidate clever_eq_laws cache key!"
    return 1

  -- 4) isExternAxiom must reject non-Model.extern prefix and undeclared externs
  let emptyProg : Clever.Core.Program := {}
  if isExternAxiom emptyProg "Model.L.extern.fake.ensures_0" then
    IO.eprintln "isExternAxiom accepted Model.L.extern.fake.ensures_0!"
    return 1
  if isExternAxiom emptyProg "Model.extern.fake.ensures_0" then
    IO.eprintln "isExternAxiom accepted undeclared Model.extern.fake.ensures_0!"
    return 1

  -- 5) Expr.unreachable trap semantics in CoreSem, FromCore, and LeanModel
  let unreachE : Clever.Core.Expr := .unreachable .u64
  let eqZeroE : Clever.Core.Expr := .binary .bool {} .eq unreachE (.lit .u64 0)
  let unreachLaw : Clever.Core.Law := { name := "unreach_eq_zero", params := [], claim := eqZeroE }
  let unreachProg : Clever.Core.Program := { laws := [unreachLaw] }
  -- CoreSem must return .trap (not .err or .ok)
  match Clever.Kernel.CoreSem.eval 10 unreachProg [] unreachE with
  | .trap => pure ()
  | other => IO.eprintln s!"CoreSem.eval unreachable returned {repr other}, expected .trap"; return 1
  -- FromCore must emit a trapping term (den = none, never some true)
  match Clever.Kernel.FromCore.law unreachProg unreachLaw with
  | .ok kl =>
    let dummyEnv : Clever.Kernel.Env := Lean.RArray.leaf ⟨(0 : BitVec 1)⟩
    match Clever.Kernel.den dummyEnv kl.claim with
    | none => pure ()
    | some b => IO.eprintln s!"FromCore unreachable evaluated to some {b}, expected trap (none)!"; return 1
  | .error e => IO.eprintln s!"FromCore.law failed unexpectedly: {e}"; return 1
  -- LeanModel must emit Except.error Trap.unreachable (not default)
  match Clever.Backend.LeanModel.emitLeanModel unreachProg "Model" with
  | .ok text =>
    unless (text.splitOn "Except.error Trap.unreachable").length > 1 do
      IO.eprintln s!"LeanModel did not emit Except.error Trap.unreachable for Expr.unreachable!"
      return 1
  | .error e => IO.eprintln s!"LeanModel.emitLeanModel failed: {e}"; return 1

  IO.println "ok   [key_extern_unreachable]: JSON parse, header/Eq.lawful keys, isExternAxiom, and Expr.unreachable traps verified"
  return 0
EOF
lake env lean --run "$OUT/test_key.lean" || bad=1

exit $bad
