# cleverlang.org: the CleverLang website

A static site: plain HTML, CSS and JS, no framework and no build step. It deploys as-is to Cloudflare Pages.
It includes the real self-hosted compiler (`assets/cleverc.wasm`), which runs in the visitor's
browser, and a live WebGPU refractive-glass shader, with WebGL2/WebGL and CSS fallbacks.

## Pages

| Page | What's on it |
|---|---|
| `index.html` | Hero with the "inject a bug" card; KPI receipts; the **cleverc.wasm playground**; the "How traps disappear" machine; the 4-level verification dial; the security lab (`--sandbox` policies, secret erasure, DIT, `--verify-bin`); the showcase with caveats; an honest comparison |
| `tour.html` | 9-chapter language tour. Each snippet has a "Try in browser" link, plus a live `CleverTrap` from Clever-compiled JS (`generated/site_engine.mjs`) |
| `verification.html` | Clickable trust stack (proven / checked / tested / trusted); an interactive Farkas-certificate checker; the 615-theorem proof ledger with verbatim receipts and boundaries; the TCB |
| `benchmarks.html` | Explorer for every receipt (redis, sqlite, llm, zkVM, cleverc, build system), with wins, losses, methodology and caveats; table view |
| `zkair.html` | The zkAIR explainer, **generated** by `tools/port_zkair.py` from `../zkair-explainer.html`. Edit the source and re-run, don't edit the output |

Every page has the sticky **audience dial**: `1` ELI5 · `2` Systems Dev · `3` PL/Crypto/ZK Expert.
The choice persists in `localStorage`. Content for each level is marked `data-l="eli5|dev|expert"`
(space-separated), and JS widgets listen for the `clever:level` event.

## Layout

```
assets/site.css        design system (white / ink / #ff4d00, glass, dial, code, tables)
assets/site.js         dial + keys 1/2/3, nav, reveal, copy, .clvr highlighter (window.Clever)
assets/glass.js        WebGPU WGSL glass field -> WebGL2/WebGL -> CSS (window.CleverGlass.stress/pulse)
assets/cleverc.wasm    cleverc built to wasm32 (843,832 B) — copied from cleverc/out/wasm/
assets/cleverc.mjs     host for it (browser + Node): in-memory FS, fresh instance per compile
assets/examples.js     the 5 playground examples + "break it" mutations (each tested)
assets/playground.js   playground UI (editor, diagnostics, emitted C, checks)
assets/home.js         homepage widgets; verification.js, benchmarks.js for their pages
generated/             Clever-compiled assets (site_engine.mjs is used by the tour)
clever/                their .clvr sources; build.sh regenerates generated/ with `clever js|wgsl`
tools/port_zkair.py    regenerates zkair.html from the explainer
tests/                 playground (Node), links, browser (headless Chrome) tests
_headers               Cloudflare Pages headers (application/wasm, caching)
```

## Run locally

```sh
python3 -m http.server -d website 8080      # or any static server; wasm needs http(s), not file://
open http://localhost:8080
```

## Test

```sh
node website/tests/playground.test.mjs      # cleverc.wasm compiles every example, break and tour snippet
node website/tests/links.test.mjs           # every internal href/src/#fragment resolves
node website/tests/browser.test.mjs         # headless Chrome: 0 JS errors, no overflow at 390/1440 px,
                                            # every widget, playground compiles in the real browser
for f in website/assets/*.js website/assets/*.mjs; do node --check "$f"; done
```

## Refresh the inputs

```sh
cp ../cleverc/out/wasm/cleverc.wasm website/assets/cleverc.wasm   # after rebuilding cleverc (wasm/build.sh)
python3 website/tools/port_zkair.py                                # after editing zkair-explainer.html
bash website/build.sh                                              # regenerate generated/ from clever/
```

When cleverc changes, re-run `tests/playground.test.mjs`. Its `expect` patterns pin the
diagnostics the examples rely on.

## Deploy (Cloudflare Pages, cleverlang.org)

- Pages project → build command: *(none)* → output directory: `website`.
- Or from the CLI: `npx wrangler pages deploy website --project-name cleverlang`.
- `_headers` serves `cleverc.wasm` as `application/wasm` (streaming compile) and caches it for one day.
- First visit to the homepage: about 1.0 MB uncompressed, about 290 KB gzipped. Most of it is cleverc.wasm (844 KB, 253 KB gzipped), which is fetched only as the playground nears the viewport.

## Numbers policy

Every number on the site comes from a receipt file (`*_READY.md`, `BENCHMARKS*.md`, `receipts/`)
in the compiler or project repositories, and each card names its source. Every comparison carries
its caveat on the same card. `WEBSITE_READY.md` lists the corrections made against the launch
brief during fact-checking.
