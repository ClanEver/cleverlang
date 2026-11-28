#!/usr/bin/env python3
"""Port ../zkair-explainer.html (cleverlang repo root) into website/zkair.html.

Re-run after the explainer changes:  python3 website/tools/port_zkair.py [SRC]
- swaps its header for the site's shared nav + 3-level audience dial (college -> dev)
- bridges its depth switcher to the site-wide `clever:level` event (keys 1/2/3 handled by site.js)
- replaces its static mesh with the live WebGPU/WebGL2 glass canvas
- applies honesty fixes from the fact check (63.7x is field-native vs RISC-V; 3.26 ms is the
  conjectured-security v4 profile, measured in Node)
Fails loudly if an anchor it edits is missing."""
import pathlib, re, sys

here = pathlib.Path(__file__).resolve().parent
site = here.parent
src = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else site.parent / 'zkair-explainer.html'
if not src.exists():
    src = pathlib.Path('/Users/betterclever/projects/cleverlang/zkair-explainer.html')
s = src.read_text()

def sub(old, new, count=1):
    global s
    n = s.count(old)
    if n < count or (count == 1 and n != 1):
        sys.exit(f'port_zkair: anchor found {n}x (want {count}): {old[:80]!r}')
    s = s.replace(old, new)

# 1. levels: college -> dev (the site's dial values are eli5 / dev / expert)
s = re.sub(r'\bcollege\b', 'dev', s)
sub('<body data-level="eli5">', '<body data-level="dev">')

# 2. head: shared stylesheet first (the explainer's own styles keep priority), title, meta
sub('<title>CleverLang zkAIR — Direct Code to Verified ZK Circuits (ELI5 → College → Expert)</title>',
    '<title>CleverLang zkAIR — compile code straight to verified ZK circuits</title>\n'
    '<meta name="description" content="How CleverLang\'s @zk_chip backend compiles pure @noabort(strict) functions to degree-3 AIR with an auto-emitted Lean 4 soundness proof, KoalaBear31 FRI/WHIR and a zero-import Wasm verifier.">\n'
    '<meta name="theme-color" content="#ff4d00">\n'
    '<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns=\'http://www.w3.org/2000/svg\' viewBox=\'0 0 32 32\'%3E%3Crect x=\'8\' y=\'8\' width=\'16\' height=\'16\' rx=\'4\' transform=\'rotate(45 16 16)\' fill=\'%23ff4d00\'/%3E%3C/svg%3E">\n'
    '<link rel="stylesheet" href="assets/site.css">')
# restore the shared nav's look over the explainer's generic `header` / `.brand` rules
sub('</style>', '''
  /* --- site shell (added by tools/port_zkair.py) --- */
  .site-head { position: sticky; top: 14px; z-index: 50; padding: 0 16px; }
  .site-head .brand { gap: 9px; font-weight: 750; }
  #gpu-canvas { position: fixed; inset: 0; width: 100vw; height: 100vh; z-index: 0; pointer-events: none; }
  .bg-mesh { display: none; }
  .zk-banner { max-width: 1120px; margin: 14px auto 0; padding: 0 24px; }
</style>''')

# 3. header -> shared nav (kept as a div so the explainer's `header {}` rule does not apply)
start = s.index('  <header>')
end = s.index('</header>', start) + len('</header>')
nav = '''  <div class="site-head">
  <nav class="nav pill" aria-label="Main">
    <a class="brand" href="index.html"><span class="brand-mark"></span> CleverLang</a>
    <div class="nav-links">
      <a href="index.html#playground">Playground</a>
      <a href="tour.html">Tour</a>
      <a href="verification.html">Verification</a>
      <a href="benchmarks.html">Benchmarks</a>
      <a href="zkair.html" aria-current="page">zkAIR</a>
      <a href="index.html#security">Security</a>
    </div>
    <span class="nav-spacer"></span>
    <div class="dial" role="group" aria-label="Explain it for">
      <button type="button" data-set-level="eli5" aria-pressed="false" title="Plain-language explanations (key 1)">ELI5<span class="dl-long">&nbsp;· Curious</span> <kbd>1</kbd></button>
      <button type="button" data-set-level="dev" aria-pressed="true" title="Systems developer depth (key 2)"><span class="dl-long">Systems&nbsp;</span>Dev <kbd>2</kbd></button>
      <button type="button" data-set-level="expert" aria-pressed="false" title="PL / crypto / ZK depth (key 3)">Expert <kbd>3</kbd></button>
    </div>
    <button class="nav-toggle" type="button" aria-label="Menu" aria-expanded="false"><span></span><span></span></button>
  </nav>
  </div>
  <div class="zk-banner"><nav class="nav-anchors" aria-label="On this page" style="display:flex;gap:18px;flex-wrap:wrap;justify-content:center;font-size:13px">
    <a href="#why-fast">Why fast</a><a href="#pipeline">Compiler</a><a href="#cheat-lab">Try cheating</a><a href="#tricks">Efficiency</a><a href="#benchmarks">Benchmarks</a>
  </nav></div>'''
s = s[:start] + nav + s[end:]

# 4. live glass canvas instead of the static mesh
sub('<div class="bg-mesh"></div>', '<canvas id="gpu-canvas" aria-hidden="true"></canvas>')

# 5. depth switcher -> site-wide dial
sub("""levelBtns.forEach(b => b.addEventListener('click', () => setLevel(b.dataset.setLevel)));
document.addEventListener('keydown', e => {
  if (e.target.tagName === 'INPUT') return;
  if (e.key === '1') setLevel('eli5');
  if (e.key === '2') setLevel('dev');
  if (e.key === '3') setLevel('expert');
});""", """// site.js owns the dial (buttons, keys 1/2/3, persistence) and announces changes
document.addEventListener('clever:level', e => setLevel(e.detail.level));""")
# initial sync once every render function exists
sub('</script>\n</body>', "setLevel((window.Clever && window.Clever.level) || 'dev');\n</script>\n</body>")
sub('<script>\n// ==================== 1. DEPTH SWITCHER',
    '<script src="assets/glass.js"></script>\n<script src="assets/site.js"></script>\n<script>\n// ==================== 1. DEPTH SWITCHER')

# 6. honesty fixes (fact check against clever-zkvm-v3/BENCHMARKS_V3_KB31.md)
sub('— up to <strong>63× faster</strong>,', '— <strong>63.7× faster</strong> than SP1 on a Fibonacci workload that skips the fake computer entirely (1.71× when both run real RISC-V),')
sub('<div class="kpi-note">KB31 FRI v5 (257.2 ms vs 16.38 s, 100b UDR)</div>',
    '<div class="kpi-note">KB31 FRI v5, 257.2 ms vs 16.38 s, 100b UDR. Field-native chip vs SP1\'s RISC-V fib: different workloads; like-for-like RV32IM 1.71×</div>')
sub('''          <div class="kpi-num">3.26 ms</div>
          <div class="kpi-label">0-Import Browser Wasm Verify</div>
          <div class="kpi-note">KB31 WHIR v4 (11.19 ms for 100b UDR v5)</div>''',
    '''          <div class="kpi-num">11.19 ms</div>
          <div class="kpi-label">0-Import Wasm Verify</div>
          <div class="kpi-note">KB31 WHIR v5, 100b proven UDR, measured in Node v24 (3.26 ms with the conjectured-security v4 profile, which default verifiers reject)</div>''')
sub('<span class="tag good">94 KiB · 3.26 ms</span>', '<span class="tag good">318 KiB · 11.19 ms (v5)</span>')
sub('runs straight inside any web browser in <strong>3 to 11 milliseconds</strong>', 'runs as WebAssembly with no imports in <strong>3 to 14 milliseconds</strong> (measured in Node)')

banner = '<!-- Generated by website/tools/port_zkair.py from zkair-explainer.html. Edit the source and re-run. -->\n'
out = site / 'zkair.html'
out.write_text(s.replace('<!DOCTYPE html>', '<!DOCTYPE html>\n' + banner, 1))
print(f'wrote {out} ({len(s):,} bytes) from {src}')
