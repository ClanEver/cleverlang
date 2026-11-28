# WEBSITE_READY: CleverLang launch site (Dec 3, 2026)

Branch `feat/launch-website` (from `main` @ `6b947ff9`). Not pushed. All outputs below are
verbatim from runs on 2026-11-28 on this machine (Apple M5 Max, macOS 27.3, Node v24.14.1,
Google Chrome 158.0.8127.37 headless).

## What was built

| Page | Interactive pieces |
|---|---|
| `index.html` | WebGPU glass hero with a "drop the length check" bug injection (real `clever` verdicts, glass fractures); 6 KPI receipts; **in-browser cleverc.wasm playground** (5 examples, 7 "break it" mutations, emitted C, diagnostics with line markers, checks view, shareable links); "How traps disappear" 5-stage machine with a guard toggle; 4-level verification dial; security lab (Fs/Net toggles → real Seatbelt/Landlock policy + measured EPERM matrix, 0/64 vs 64/64 stack scan, DIT asm, verify-bin); filterable showcase (9 cards, each with a caveat); honest comparison vs C/C++, Rust, SPARK, Wuffs, F*/Low* plus a limitations list |
| `tour.html` | 9 chapters, 7 "Try in browser" links into the playground, a live `CleverTrap` from Clever-compiled JS, scroll-spy |
| `verification.html` | Clickable trust stack (12 nodes, each labelled proven/checked/tested/trusted, with a receipt); interactive Farkas-certificate checker; 615-theorem ledger, verbatim `check.sh` / `#print axioms` receipts, every stated boundary; TCB |
| `benchmarks.html` | Explorer: redis (3 views), sqlite, llm (2 views), zkVM, cleverc (2 views), build system; wins **and** losses, hover tooltips, table view, methodology + caveat + source per chart; scoreboard |
| `zkair.html` | `zkair-explainer.html` ported by `tools/port_zkair.py`: shared nav and dial (`college` → `dev`, bridged to the `clever:level` event), live glass canvas, two claims corrected (below) |

Every page has the sticky 3-level audience dial (keys `1`/`2`/`3`, persisted). Design: white /
ink `#111114` / electric orange `#ff4d00`. The website-poc.html glass shader was extended with a
pulse ripple, runs WebGPU → WebGL2/WebGL → CSS, pauses on hidden tabs, and draws a still frame
under `prefers-reduced-motion`. No framework, no web fonts, no trackers.

## Test receipts

### 1. `node --check` on all JS: 0 errors

```
assets/benchmarks.js  assets/glass.js  assets/home.js  assets/playground.js  assets/site.js
assets/verification.js  assets/examples.js  assets/cleverc.mjs  tests/*.mjs  generated/site_engine.mjs: ok
```

Inline scripts (tour.html, zkair.html) are covered by the browser run: 0 exceptions.

### 2. Links: `node website/tests/links.test.mjs`

```
5 pages, 97 internal links/assets checked
external links (not fetched): none
links: all internal links resolve
```

### 3. Playground in Node: `node website/tests/playground.test.mjs`

The same `assets/cleverc.mjs` host the page uses, loading the bundled `assets/cleverc.wasm`:

```
node v24.14.1, cleverc.wasm 843832 bytes, compiled in 0.8 ms
ok   imports are exactly host_write + host_exit (env.host_exit, env.host_write)
ok   ownership: c hello.clvr -> 4657 bytes of C in 10.7 ms, functions [main, deposit, total], 3 checked ops {"overflow":2,"div/rem":0,"shift":0,"bounds":1,"contract":0}
ok   ownership/Use after move: rejected -> 23:12: `acc` was moved at 22:15; write `acc.share()` before the move to keep a second reference
ok   noabort: lib frame.clvr -> 1743 bytes of C in 0.4 ms, functions [frameLen], 7 checked ops {"overflow":4,"div/rem":0,"shift":1,"bounds":2,"contract":0}
ok   noabort/Remove the guard: cleverc accepts (audit is the full compiler's: clever c frame.clvr --require-noabort)
ok   noabort/Type error: rejected -> 11:5: type mismatch: expected U64, found U32
ok   secret: lib ct.clvr -> 1368 bytes of C in 0.3 ms, functions [pick, ctEq], 1 checked ops
ok   secret/Branch on a secret: rejected -> 7:7: no secret control flow: secret condition of `if` / `when` / `while` (or a `requires` mentioning a secret); use `select(c, a, b)`
ok   secret/Leak a secret: rejected -> 16:40: no leak by typing: secret value returned from a function whose result is public; declare the result Secret<..> or use `declassify`
ok   simd: lib simd.clvr -> 3488 bytes of C in 0.6 ms, functions [mix, quarter], 0 checked ops
ok   simd/Mix lane types: rejected -> 12:14: type mismatch: expected Vec<U32, 4>, found Vec<U64, 2>
ok   caps: c caps.clvr -> 3332 bytes of C in 0.3 ms, functions [main, checksum, save], 2 checked ops
ok   caps/Write a file from pure code: rejected -> 7:8: unknown name `fs` | 7:8: `&mut` argument must be a variable, a parameter or a place inside one
ok   tour: 7 snippets with Try links
ok   tour/average.clvr: lib -> 1172 bytes of C   … tour/simd.clvr: lib -> 3488 bytes of C   (7/7)
ok   syntax error rejected -> bad.clvr:1:7: expected a parameter name
ok   next compile after a failure succeeds (fresh instance per run)
timing: 20 compiles of hello.clvr, median 0.3 ms, min 0.2 ms, max 0.6 ms
playground: all checks passed
```

(Each example also passes `check`, and each mutation's diagnostic carries a line number. The
full output has 43 `ok` lines.) The first compile is about 11 ms while the engine tiers up; after
that, compiles take well under 1 ms.

Cross-check with the full Lean-hosted `clever` (`.lake/build/bin/clever`) on the same sources:
every example and tour snippet passes `clever check`, and every mutation is rejected with the
same kind of error. `clever prove clamp.clvr` → `proven (clever kernel) clamp_in_bounds`.
`clever c frame.clvr --require-noabort` passes; with the guard removed it fails
`noabort frameLen: FAILED (sites frameLen: index out of bounds at 9:34)`, the text the
playground shows as a recorded result.

### 4. Real browser: `node website/tests/browser.test.mjs` (headless Chrome via CDP, 82 checks)

Pages are served over HTTP with `application/wasm`:

```
ok   {index,tour,verification,benchmarks,zkair}.html @1440px and @390px: no horizontal overflow (0px)
ok   {each page} @{both widths}: no JS errors / failed requests
ok   {each page}: glass shader running (webgpu)
ok   {each page}: keys 1/3/2 drive the audience dial
ok   hero: inject bug -> audit fails at 5:34
ok   hero: restore -> proven, 0 sites
ok   level 1 shows only ELI5 hero copy (eli5)
ok   playground: cleverc.wasm loads in Chrome and compiles the first example
     ✓ compiled hello.clvr in 13.0 ms · 106 lines of C · cleverc c (wasm32, local)
     cleverc.wasm · 843,832 bytes · fetched + compiled in 5 ms · imports: env.host_write, env.host_exit · runs locally, nothing is uploaded
ok   playground: example {ownership,noabort,secret,simd,caps} compiles in the browser
ok   playground: every "break it" button -> rejected with file:line:col, error line marked in the gutter (recorded audit for "Remove the guard")
ok   trap machine: guard on, played to step 5 -> 0 sites
ok   trap machine: guard off -> 1 site kept, fails at 5:34
ok   verification dial: level 4 shows the Lean receipts
ok   security lab: Net toggles the Seatbelt network rules
ok   showcase: ZK filter leaves 1 card
ok   tour: glCanonBuggy(P) throws a real CleverTrap("overflow")
ok   tour: glCanonSafe(P) = 0
ok   tour: 7 "Try in browser" links; each compiles in the browser playground
ok   verification: solver certificate accepted; pipeline node opens detail
ok   benchmarks: all 6 explorers render; table view
ok   zkair: site dial drives the explainer depth (body data-level=expert); only expert hero copy visible
browser: all checks passed
```

The local "fetched + compiled in 5 ms" is a warm, local, streaming compile. Over a network
it is dominated by the 253 KB gzipped download.

## Sizes (bytes, raw / gzip -9)

```
   52770    15883  index.html            843832   253291  assets/cleverc.wasm
   24999     9054  tour.html              27555     9031  assets/home.js
   22141     7322  verification.html      15952     4326  assets/site.css
    8871     3529  benchmarks.html        12869     5181  assets/benchmarks.js
  108833    30748  zkair.html             11805     5307  assets/verification.js
                                          10802     3917  assets/playground.js
                                           9962     3793  assets/glass.js
                                           8465     3526  assets/examples.js
                                           6111     2565  assets/cleverc.mjs
                                           6103     2537  assets/site.js
```

Homepage first visit: about 1.0 MB raw, about 290 KB gzipped. The wasm is fetched only as the
playground nears the viewport. `assets/cleverc.wasm` sha256
`83415a62929e38d8420a597afe896bd1f24cc07cab5adf5950f5e9d980769511`, copied from
`cleverc/out/wasm/cleverc.wasm` (cleverc @ `72f1d31`; `receipts/wasm.txt`: wasm C == native C, 8/8
test programs identical).

## Receipts behind the interactive demos (recorded for this site)

- Hero / trap machine (`wire.clvr`): `clever flow --no-opt` gives 4 trap sites with the guard
  and 3 without; `clever checks` gives `total: 0 sites` and 1 kept site
  (`wire.clvr:5:34 bounds buf[off + 1] … kept: missing (holds under: requires off + 2 <= buf_len)`).
  `CLEVER_TV=strict clever c --require-noabort` exits 0. The C has 0 `__builtin_trap()` calls
  (1 with the bug); clang -O2 arm64 has 0 `brk` (1 with the bug). `clever wasm --direct` has 0 trap
  branches (1 with the bug); the one `unreachable` in both is the dead epilogue after `return`.
- Sandbox lab: verbatim `clever c tests/sandbox/{pure,fs,net,fsnet}.clvr --exe --print-sandbox`.
  The matrix is from `SECURITY_HARDENING_READY.md` (`tests/sandbox/run.sh`).
- The trap machine says outright that the per-pass attribution of sites A–D is illustrative.
  Only the before/after counts and the verdicts are measured.

## Fact-check: corrections to the launch brief

A separate pass checked every number in the brief against the READY/receipt files. These
claims were changed:

| Brief | Site says | Why |
|---|---|---|
| clever-redis 1.0–1.56× pipelined | **0.94–1.56×** | RPUSH is 0.94× (CLEVER_REDIS_READY.md) |
| cleverc 44×–127× faster | **13–127×** | clever-json measured 13× (receipts/bench.txt) |
| cleverc 611 KB Wasm | **843,832 B** | receipts/wasm.txt; 611,277 B is the registry's older build |
| 63.7× SP1 (unqualified) | 63.7× **+ "different workloads; like-for-like RV32IM 1.71×"** | field-native chip vs RISC-V guest |
| 3.26 ms browser Wasm verify | **11.19 ms (WHIR v5), measured in Node**; 3.26 ms named as the conjectured-security v4 profile | v4 is rejected by the default verifiers |
| pkg.cleverlang.org $0/mo, edge-verified | **"not deployed"**, target $0/month, 76/76 local e2e | REGISTRY_READY.md |
| clever-server 133 `@noabort` | **omitted** | sources disagree (133 / 134 / 68) |
| clever-llm 0 `.cu` files | **"no hand-written CUDA kernels"** | the repo has a `tools/colab/bw.cu` bandwidth probe |
| zeclever 3.6M headers, QUIC P2P v2 | kept, **with caveat**: snapshot import, feature branches | not P2P sync from genesis; not on main |
| semantic Merkle `clever.lock` (registry) | **omitted** | not found in the registry |
| 2.19× PK lookups | **2.2×** | 78.6 / 35.8 = 2.1955 |
| "Built in 19 days" | kept: first commit Nov 9, 2026; 2,572 commits by Nov 28 | git history |
| comparison vs `tempolang` | **omitted** | no source to check claims about it |

Also found while building: cleverc (the browser compiler) accepts moving a field out of a
borrowed record, which the Lean `clever` rejects. The site lists this under limitations, and
the ownership example uses `.share()`, so both compilers accept it.

## Preview and deploy

```sh
python3 -m http.server -d website 8080          # http://localhost:8080 (not file://: wasm + modules)
npx wrangler pages deploy website --project-name cleverlang   # or Pages UI: no build command, output dir `website`
```

`website/_headers` sets `application/wasm` and caching for Cloudflare Pages. The custom domain
`cleverlang.org` is attached in the Pages dashboard. Nothing was deployed or pushed.

## Files

Replaced: `index.html`, `tour.html`, `verification.html`, `benchmarks.html`, `assets/glass.js`, `README.md`.
Removed (superseded): `assets/app.js`, `assets/data.js`, `assets/style.css`, `assets/glass.wgsl`.
Kept: `clever/`, `generated/`, `build.sh`. `generated/site_engine.mjs` powers the tour's live trap;
`generated/glass_field.wgsl` is kept as a `clever wgsl` output and is not loaded by the pages.
New: `zkair.html`, `assets/{site.css,site.js,cleverc.wasm,cleverc.mjs,examples.js,playground.js,home.js,verification.js,benchmarks.js}`,
`tools/port_zkair.py`, `tests/{playground,links,browser}.test.mjs`, `_headers`, this file.

## Not done / known limits

- Not tested in Safari or Firefox (Chrome only). WebGPU falls back to WebGL; the playground needs
  only WebAssembly + ES modules.
- The glass shader runs at device pixel ratio ≤ 1.5. It wasn't profiled on low-end phones.
- The playground runs on the main thread. Compiles take under 15 ms, but a pathological input
  could stall the UI; a Worker would remove that.
- No analytics, so there is no way to measure the dial's usage.
