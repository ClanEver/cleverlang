# CleverLang Website — Optical Clarity + Raw Velocity

Zero-dependency static website for **CleverLang**, choreographed as a **6-Act Optical Journey** whose live browser engine and WebGPU optical compute shader are **genuinely compiled from Clever** (`clever js` + `clever wgsl`)!

## Clever-Compiled Core Engine
- `clever/site_engine.clvr` &rarr; `generated/site_engine.mjs` (compiled via `clever js`):
  - Live 1-token-bug `CleverTrap` execution in Act II (`glCanonSafe` vs `glCanonBuggy` throwing a real `CleverTrap("overflow")` inside the browser; plus `checkedReadBuggy` throwing `CleverTrap("index out of bounds")`)
  - Spring-damped optical prism physics (`stepSpring`, `fresnelSchlick`) running every animation frame
  - Side-channel oscilloscope waveform generator (`oscSample`) and live 100k-round `U64` SplitMix64 runner (`hashMix64`, `hashBench`)
- `clever/glass_field.clvr` &rarr; `generated/glass_field.wgsl` (compiled via `clever wgsl`):
  - Core WebGPU WGSL 1.0 compute kernel (`@compute @workgroup_size(64)`) driving the live hero refractive glass field (with WebGL2 and static optical SVG fallbacks)
- `build.sh` — Reproducible script to recompile `website/generated/*` from `website/clever/*.clvr`.

## Design System
- **Canvas & Surfaces:** `#FAFAFA` canvas, `#FFFFFF` cards (`1px solid #E4E4E7`), `#0F1115` Obsidian Graphite code & CLI frames
- **Strict Semantic Split:**
  - **Vermilion (`#FF4D00` / `#FFF1EB`)** — Speed, energy, logo mark, CTAs, benchmark wins (never errors)
  - **Emerald (`#059669` / `#10B981`)** — Formal verification, `Proven` badges, `@noabort`, `Secret<T>`, proof keywords inside `#0F1115` code frames
  - **Amber (`#D97706`)** — `Assumed` rows & tie bands
  - **Crimson (`#DC2626`)** — Traps, refutations, timing leaks, and trailing gaps

## Pages
- `index.html` — 6-Act Optical Journey (`01 Optics` &rarr; `02 Proof` &rarr; `03 Velocity` &rarr; `04 Secrecy` &rarr; `05 Targets` &rarr; `06 Trust`)
- `tour.html` — 10-chapter interactive Language Tour with scroll-spy sidebar and copyable code frames
- `benchmarks.html` — Full 37-row interactive SOTA scoreboard with filters, search, sort, methodology, and "Where we still trail"
- `verification.html` — Interactive clickable compiler/verification pipeline SVG, 5-bucket TCB explorer, Mutation-Tested Proofs lab, and proof ledger

## Rebuild & Preview Locally

```sh
# Optional: regenerate generated/{site_engine.mjs,glass_field.wgsl} from clever/*.clvr
bash website/build.sh

# Serve locally over HTTP (required for ES modules & WGSL fetch)
python3 -m http.server -d website 8080
```

Open <http://localhost:8080>.

## Deploy

Publish `website/` directly to GitHub Pages, Cloudflare Pages (empty build command, output `website`), or Vercel (root directory `website`, framework `Other`).
