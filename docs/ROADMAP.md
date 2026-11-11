# Clever — Roadmap

Staged plan with gates. A gate is a measurable condition; if it fails, the kill criterion says
what we stop or change. Durations are **estimates**. Baseline numbers are **measured** on an
Apple M5 Max unless stated.

---

## Baselines (measured)

quantus runtime, Bend-compiled wasm vs the real Rust Substrate runtime (wasm):

| Workload | Bend wasm | Rust wasm |
|---|---|---|
| Empty block | 0.93 ms | 0.31 ms |
| 1 transfer | 2.01 ms | 0.83 ms |
| 10 transfers | 10.77 ms | 5.52 ms |
| 50 transfers | 48.3 ms | 27.0 ms |

Other measured points:
- Poseidon2 per 10 transfers: Bend 1.84 ms vs Rust 2.51 ms. Rust's wasm build spends ~45% of
  Poseidon2 time in `__multi3` (software 128-bit multiply).
- Keccak, 1e6 permutations: Bend asm 0.272 s vs Rust 0.40 s.
- Native pre-verified Bend STF: 1.40 ms vs real wasm 5.5 ms per 10 transfers.
- Bend checker: 12,800 definitions in 0.3 s; Lean on the same: 36 s.

Note: a second run of the 50-transfer Bend block measured 46.4 ms. Week 3's target is stated
against Rust's 27 ms, so the difference does not change the gate.

---

## Gate 0 — Metatheory (before anything depends on it)

Check on paper and against `bendtt.lean`:
- the fragment rules (logic vs program, program-calls-logic-only, state-passing elaboration of
  `&mut` capabilities);
- define / accelerate / represent (`DESIGN.md` §3): an accelerated evaluator with an agreement
  proof leaves the consistency proof unchanged.

**Kill criterion**: if acceleration requires changing the kernel's consistency argument, stop and
redesign §3 (fallback: a minimal, separately proven kernel extension for machine words only).

**Status**: checked, on paper against `bendtt.lean` and in a Lean model (`proofs/gate0/`); the
kill criterion does not fire. Acceleration adds one agreement lemma per operation and, for
binary `Nat` literals, one erasure lemma; the consistency proof is reused unchanged. Details,
open points and the Gate 1 kernel design: [GATE0.md](GATE0.md).

---

## Clever Zero — this repo (~4 weeks, estimate)

Lean is the proof engine for v0: laws are emitted as Lean theorems. Language subset in `../BRIEF.md`.

### Week 1 — skeleton and first bit-exact programs
- Lexer, parser, elaborator, ownership check, Flow IR, interpreter, C and wasm backends, Lean model.
- `goldilocks.clv`, `poseidon2.clv` (width 12, bit-exact vs `qp-poseidon-core 3.1.0` oracle
  vectors), `u128.clv` exercising legalization.
- Differential tests: interpreter = C = wasm, bit-for-bit.
- Benchmark Poseidon2 vs Rust (native and wasm).

**Exit**: all oracle vectors match on all backends; benchmark published, whatever it says.

### Week 2 — enough language for a real state-transition core
- `Bytes`, `data`/enums, `when`, `Option`/`Result`, a `Storage` interface, `extern`.
- Port the quantus transfer core to Clever; link it into the Bend runtime.

**Exit**: identical results on all existing quantus harnesses (598 / 543 / 355 / 755 checks,
240 wormhole steps, 320/320 APIs, 20-block chain).

### Week 3 — proofs remove checks
- Prove conservation, fee split, overflow freedom, bounds for the transfer path.
- Remove the corresponding runtime checks, driven by the proofs.

**Exit**: 50-transfer wasm block faster than Rust's 27.0 ms (Bend today: 46.4–48.3 ms).

### Week 4 — GPU (Metal) and scorecard
- Metal first (SPEC-v3 §5): Poseidon2 as AOT-compiled Metal kernels on the host, bit-identical
  to the CPU build. WGSL/WebGPU is specified (SPEC-v3 §5.8) and built later.
- Publish a scorecard: correctness (harness parity), proofs (count, what is assumed), speed vs
  Rust, code size, trust report.

**Kill criteria for Clever Zero**:
- If after week 3 the STF is not within ~1.5x of Rust *and* there is no identified path to parity,
  stop optimising and reassess whether the speed claim in `PITCH.md` holds. (Threshold is a judgement call.)
- If harness parity cannot be reached in week 2, the "matches the original exactly" claim is not
  yet supported; do not proceed to proofs until it is.

---

## Gate 1 — Standalone fast checker

A fast checker written in Lean, independent of Lean's elaborator, within **~3x of Bend's checker**
speed on comparable inputs, with kernel recheck.

**Kill criterion**: if the checker cannot get within ~10x, AI-speed iteration (the core of the
pitch) is at risk; investigate before building more surface language.

**Status** (2026-11-11, `SPEC-v3.md` §9.7): partly met. Clever's own kernel exists
(`Clever/Kernel/`), proved sound and consistent in Lean, and checks laws written
`proof by bv` (bit-blasting with an LRAT certificate the kernel verifies); 34 laws of
`examples/`, SHA-256, SHA-512 and ML-KEM-768 are proven by it. Its calculus is Gate 0's
first-order semantic one, not BendTT. Measured on the host (`tools/bench_checker.py`): the
kernel rechecks the 34 laws' certificates in 5.66 s (median 10 ms per law), and Bend's checker
does `defs_12800` in 0.283 s in the same session, but the inputs are not comparable (LRAT
certificates of bit-vector laws against dependent definitions), so no ratio is claimed and the
kill criterion is not evaluated. Builds that check no proofs are not slower (0.995).

## Gate 2 — STF wasm ≤ Rust

The full quantus state-transition function compiled by Clever runs in wasm at or below the real
Rust runtime's time, on the same blocks, with harness parity.

**Kill criterion**: if Gate 2 fails with proofs in place, narrow the speed claim to the
components where Clever wins (e.g. hashing) and say so publicly.

## Gate 3 — Breadth

- Proven compiler passes (erasure, legalization); translation validation of the wasm-c
  output (the direct wasm emitter is frozen, see `DESIGN.md` §5 and `SPEC-v3.md` §0.4).
- GPU backends under the `kernel fun` profile: Metal first; CUDA and WGSL later.
- CleverScript.
- Package system with trust-surface lockfiles.

No fixed date. Order chosen by what the second real port needs.

---

## Risks

| Risk | Why it matters | Mitigation |
|---|---|---|
| Soundness of extensions (acceleration, fragments, permissions) | One unsound rule invalidates every proof | Gate 0; metatheory in Lean; small kernel recheck |
| Proven passes are the long pole | Until proven, printers and passes are trusted | Trust report states it; prove legalization first (each rewrite is a `bv_decide` lemma) |
| Scope | The design is large | Gates; Clever Zero is deliberately narrow; ports drive features |
| Consensus wasm goes through clang/LLVM (direct emitter frozen) | LLVM is in the consensus trusted base | Trust report lists it; translation validation behind a feasibility gate (`SPEC-v3.md` §6.8) |
| `bv_decide` puts the Lean compiler in the TCB | Weakens "proven" | Report it; move to kernel-checked certificates where feasible |
