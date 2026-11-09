# Clever — Pitch

> **Clever lets AI rewrite large, critical systems in days: matching the original exactly,
> proven where it matters, and faster than what it replaces.**

---

## The claim, stated precisely

For **value-oriented code** — data comes in, is transformed, data goes out (state-transition
functions, codecs, hashes, cryptography, parsers, validators) — Clever aims to **match or beat
Rust's speed** while giving **guarantees Rust cannot give**: machine-checked laws about the code
that actually ships, and a trust report that says exactly what was assumed.

It is a claim about a class of code, not about all code. Today it is **partly evidenced and
partly a target** (see below).

---

## Evidence so far (measured, in Bend — Clever's predecessor)

- **zebend**: a Zcash node in Bend. ~710k lines; 343 laws rechecked in Lean; 392,806 / 392,806
  Halo 2 bundles agree with `halo2_proofs`. ~3 weeks, one person + Claude.
- **quantus**: the Quantus Substrate L1 runtime in Bend in ~2 days of agent sessions; identical to
  the real runtime on 9 harnesses (598 / 543 / 355 / 755 checks, 240 wormhole steps, 320/320
  runtime APIs, a 20-block chain).

So "AI rewrites large critical systems in days, matching the original" has been done twice. What
has **not** been done yet is "and faster":

| quantus, wasm, M5 Max | Bend | Rust |
|---|---|---|
| Empty block | 0.93 ms | 0.31 ms |
| 50 transfers | 48.3 ms | 27.0 ms |

Bend is ~1.8–3x **slower** end-to-end. The diagnosis (measured): no machine integers, bytes as
cons lists (35% of heap cells are byte-list arithmetic; term drop and span fade are 35% of native
time), giant segment switches. These are language defects Clever's design removes.

Where Bend already wins (measured):
- Poseidon2: 1.84 ms vs Rust 2.51 ms per 10 transfers — Rust's wasm spends ~45% in `__multi3`.
- Keccak: 0.272 s vs 0.40 s per 1e6 permutations (Bend asm vs Rust).
- Native pre-verified STF: 1.40 ms vs 5.5 ms (real wasm) per 10 transfers.

The bet: keep these wins, remove the walls, and the end-to-end number crosses Rust's. That is
Gate 2 in `ROADMAP.md`; it is **not yet shown**.

---

## Seven reasons it can be faster *and* safer

1. **Proofs delete checks.** Overflow and bounds checks are on by default and removed only when
   proven unnecessary — so the safe build is also the fast build.
2. **Ownership without lifetimes.** Affine values and second-class borrows give Rust's in-place
   updates without lifetime annotations; RC appears only for genuinely shared values.
3. **Verified hand-tuned code.** Assembly and unsafe fast paths are allowed when proven to refine
   a safe model, so the fastest implementation need not be the trusted one.
4. **Target-specialised lowering.** Each target gets the best instruction sequence (e.g. `mul.hi`
   per target), each rewrite a proven lemma — this is where Rust's wasm loses ~45% of Poseidon2 time.
5. **One source for CPU, wasm, GPU and web.** Including WebGPU in the browser, with no silent fallbacks.
6. **Dependencies can't act.** No ambient authority, no install scripts, trust surface pinned in
   the lockfile.
7. **AI writes and checks it fast.** A checker that is ~100x faster than Lean's on the same
   material (measured in Bend: 0.3 s vs 36 s) keeps the AI loop tight.

---

## Where Rust stays better

Said plainly, so the claim is not overread:

- **Raw-memory systems code**: OS kernels, drivers, embedded MMIO, allocators, intrusive data
  structures. Clever's model (no stored references) fits these poorly; permission tokens help but
  are heavier than `unsafe` Rust.
- **Reference-heavy designs**: graphs of mutually pointing objects, long-lived borrows.
- **Ecosystem and maturity**: crates, tooling, hiring, a decade of production use. Clever has none yet.
- **Laws cost effort.** Writing good laws is work; unproven code is no better than Rust's, just
  better labelled. AI reduces the cost; it does not remove it.

---

## Competitors

| | Strength | Why Clever differs |
|---|---|---|
| **Lean 4** | Mature prover, Clever's own host | Slow elaboration; not a systems language |
| **Dafny** | Good ergonomics, SMT automation | SMT brittleness; garbage-collected runtime |
| **Verus** | Rust + verification; **strongest competitor** | SMT brittleness; no GPU story |
| **F\* / Low\*** | Proven-fast crypto (HACL\*) | Expert-heavy; hard for wide use |

Clever's distinct bets: a small dependent kernel instead of SMT as the trust root, Kotlin-level
ergonomics, GPU and web as first-class targets, and AI-speed checking.

---

## What would prove this wrong

- Gate 2 fails: the Clever STF in wasm stays slower than Rust even with proofs removing checks.
- The fast checker cannot get near Bend's speed (Gate 1), making the AI loop slow.
- A soundness hole in the extensions (Gate 0).

Each is a published gate; results will be reported whichever way they go.
