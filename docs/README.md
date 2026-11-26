# Clever Documentation

Start with the **[Clever v0.1 Book](book/README.md)** — a unified, doc-tested guide covering
installation, the language, second-class borrows, proofs and trust reports, capabilities,
concurrency, GPU kernels, constant-time cryptography, and a single-page v0.1 reference.

| Section | What's inside |
|---|---|
| **[book/](book/README.md)** | **Start here.** The unified v0.1 book (8 chapters, every code snippet verified by `tools/check_docs.py`). |
| **[guides/](guides/)** | Operational guides: [DEBUGGING](guides/DEBUGGING.md) (`-g`, source maps, lldb/gdb), [OPTIMIZER](guides/OPTIMIZER.md) (passes, `clever checks`, `--opt-off`), [GATE](guides/GATE.md) (`clever gate`, `clever mutate`), and [PROOF_STATUS](guides/PROOF_STATUS.md) (every repository law and how it is discharged). |
| **[perf/](perf/)** | Measured comparisons against Rust, C, OpenSSL, AWS-LC, Valkey, and Plonky3: [SCOREBOARD](perf/SCOREBOARD.md), [TEXT](perf/TEXT.md), [MAP](perf/MAP.md), and [PERF](perf/PERF.md). |
| **[internals/](internals/)** | Compiler design notes: [lower](internals/lower.md) (Core → Flow), [leanmodel](internals/leanmodel.md) (Lean 4 model generation), and [programs](internals/programs.md) (program structure & driver). |
| **[spec/](spec/)** | Formal engineering contracts in chronological order: [SPEC-v0](spec/SPEC-v0.md), [SPEC-v1](spec/SPEC-v1.md), [SPEC-v2](spec/SPEC-v2.md), [SPEC-v3](spec/SPEC-v3.md), and [GATE0](spec/GATE0.md) (kernel metatheory). Each section records what was built. |
| **[vision/](vision/)** | Why Clever exists and design rationale: [THESIS](vision/THESIS.md), [PITCH](vision/PITCH.md), [DESIGN](vision/DESIGN.md), and [ROADMAP](vision/ROADMAP.md). |

Also at the repository root:
- **[README.md](../README.md)** — Overview, headline benchmarks, 5-minute quickstart, and v0.1 support matrix.
- **[SECURITY.md](../SECURITY.md)** — Explicit Trusted Computing Base (TCB), guarantees, and vulnerability reporting.
- **[CONTRIBUTING.md](../CONTRIBUTING.md)** — Build instructions, compiler architecture map, test tiers, and proof/mutant workflow.
- **[CHANGELOG.md](../CHANGELOG.md)** — v0.1.0 release notes.
