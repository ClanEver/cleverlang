// End-to-end browser test, no dependencies: serves website/ over HTTP, drives headless Chrome via
// the DevTools protocol (Node 24's global WebSocket), and on every page asserts zero uncaught
// exceptions, zero console errors, zero failed requests, no horizontal overflow at 390 px and
// 1440 px, and that the interactive pieces work — including the cleverc.wasm playground
// compiling in the real browser.
//   node website/tests/browser.test.mjs [--shots DIR]
// CHROME=/path/to/chrome overrides the browser.
import http from 'node:http';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('..', import.meta.url));
const shotsArg = process.argv.indexOf('--shots');
const shots = shotsArg > 0 ? process.argv[shotsArg + 1] : null;
const CHROME = process.env.CHROME || ['/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', '/usr/bin/google-chrome', '/usr/bin/chromium'].find((p) => fs.existsSync(p));
if (!CHROME) { console.log('SKIP: no Chrome found (set CHROME=)'); process.exit(0); }

const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.mjs': 'text/javascript', '.css': 'text/css', '.wasm': 'application/wasm', '.wgsl': 'text/plain', '.json': 'application/json', '.svg': 'image/svg+xml' };
const server = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x');
  let p = path.join(root, decodeURIComponent(u.pathname));
  if (p.endsWith('/')) p += 'index.html';
  if (!p.startsWith(root) || !fs.existsSync(p)) { res.writeHead(404); res.end('not found'); return; }
  res.writeHead(200, { 'content-type': MIME[path.extname(p)] || 'application/octet-stream' });
  fs.createReadStream(p).pipe(res);
});
await new Promise((r) => server.listen(0, '127.0.0.1', r));
const base = `http://127.0.0.1:${server.address().port}/`;

const port = 9300 + Math.floor(Math.random() * 500);
const prof = fs.mkdtempSync(path.join(os.tmpdir(), 'clv-chrome-'));
const chrome = spawn(CHROME, ['--headless=new', `--remote-debugging-port=${port}`, `--user-data-dir=${prof}`, '--no-first-run', '--no-default-browser-check', '--enable-unsafe-webgpu', '--use-angle=swiftshader', '--enable-unsafe-swiftshader', 'about:blank'], { stdio: 'ignore' });
let ver;
for (let i = 0; i < 100 && !ver; i++) { try { ver = await (await fetch(`http://127.0.0.1:${port}/json/version`)).json(); } catch { await sleep(100); } }
if (!ver) { console.log('FAIL: Chrome did not start'); process.exit(1); }

let fail = 0;
const ok = (c, m) => { console.log(`${c ? 'ok  ' : 'FAIL'} ${m}`); if (!c) fail++; };
function sleep(ms) { return new Promise((r) => setTimeout(r, ms)); }

async function openPage() {
  const t = await (await fetch(`http://127.0.0.1:${port}/json/new?about:blank`, { method: 'PUT' })).json();
  const ws = new WebSocket(t.webSocketDebuggerUrl);
  await new Promise((r) => ws.addEventListener('open', r, { once: true }));
  let id = 0; const pend = new Map(); const events = [];
  ws.addEventListener('message', (e) => {
    const m = JSON.parse(e.data);
    if (m.id && pend.has(m.id)) { pend.get(m.id)(m); pend.delete(m.id); } else if (m.method) events.push(m);
  });
  const send = (method, params = {}) => new Promise((r) => { const i = ++id; pend.set(i, r); ws.send(JSON.stringify({ id: i, method, params })); });
  await send('Runtime.enable'); await send('Log.enable'); await send('Network.enable'); await send('Page.enable');
  const evalJs = async (expr) => {
    const r = await send('Runtime.evaluate', { expression: expr, awaitPromise: true, returnByValue: true });
    if (r.result?.exceptionDetails) throw new Error(r.result.exceptionDetails.exception?.description || r.result.exceptionDetails.text);
    return r.result?.result?.value;
  };
  const waitFor = async (expr, ms = 15000) => { const t0 = Date.now(); while (Date.now() - t0 < ms) { try { if (await evalJs(expr)) return true; } catch { /* not yet */ } await sleep(100); } return false; };
  const go = async (url, width = 1440, height = 900) => {
    events.length = 0;
    await send('Emulation.setDeviceMetricsOverride', { width, height, deviceScaleFactor: 1, mobile: width < 600 });
    await send('Page.navigate', { url });
    await waitFor('document.readyState === "complete"');
    await sleep(600);
  };
  const problems = () => {
    const out = [];
    for (const e of events) {
      if (e.method === 'Runtime.exceptionThrown') out.push('exception: ' + (e.params.exceptionDetails.exception?.description || e.params.exceptionDetails.text).split('\n')[0]);
      if (e.method === 'Runtime.consoleAPICalled' && (e.params.type === 'error' || e.params.type === 'assert')) out.push('console.error: ' + e.params.args.map((a) => a.value ?? a.description).join(' '));
      if (e.method === 'Log.entryAdded' && e.params.entry.level === 'error' && !/favicon/.test(e.params.entry.url || '')) out.push('log: ' + e.params.entry.text + ' ' + (e.params.entry.url || ''));
      if (e.method === 'Network.loadingFailed' && !e.params.canceled) out.push('network: ' + e.params.errorText);
      if (e.method === 'Network.responseReceived' && e.params.response.status >= 400) out.push('http ' + e.params.response.status + ' ' + e.params.response.url);
    }
    return out;
  };
  const shot = async (name) => {
    if (!shots) return;
    fs.mkdirSync(shots, { recursive: true });
    const r = await send('Page.captureScreenshot', { format: 'png' });
    fs.writeFileSync(path.join(shots, name + '.png'), Buffer.from(r.result.data, 'base64'));
  };
  return { send, evalJs, waitFor, go, problems, shot, close: () => ws.close() };
}

const P = await openPage();
const overflow = 'document.documentElement.scrollWidth - document.documentElement.clientWidth';
const pages = ['index.html', 'tour.html', 'verification.html', 'benchmarks.html', 'zkair.html'];

for (const pg of pages) {
  for (const [w, h] of [[1440, 900], [390, 844]]) {
    await P.go(base + pg, w, h);
    const o = await P.evalJs(overflow);
    const culprits = o > 0 ? await P.evalJs(`[...document.querySelectorAll('body *')].filter(e => { const r = e.getBoundingClientRect(); const pr = e.parentElement.getBoundingClientRect(); return r.width > 0 && r.right > innerWidth + 1 && pr.right <= innerWidth + 1; }).slice(0, 6).map(e => e.tagName.toLowerCase() + (e.id ? '#' + e.id : '') + '.' + [...e.classList].join('.') + ' ' + Math.round(e.getBoundingClientRect().right) + ' in ' + e.parentElement.tagName.toLowerCase() + '.' + [...e.parentElement.classList].join('.') + ' ovx=' + getComputedStyle(e.parentElement).overflowX).join(', ')`) : '';
    if (o > 0 && process.env.DEBUG_OVERFLOW) console.log(await P.evalJs(`(() => { const out = []; for (const sec of [...document.querySelectorAll('main > section, footer, header')]) { const d = sec.style.display; sec.style.display = 'none'; out.push((sec.id || sec.className) + ':' + (document.documentElement.scrollWidth - document.documentElement.clientWidth)); sec.style.display = d; } return out.join(' '); })()`));
    ok(o <= 0, `${pg} @${w}px: no horizontal overflow (${o}px)` + (culprits ? ' — ' + culprits : ''));
    if (w === 1440) {
      await P.waitFor("window.CleverGlass && window.CleverGlass.mode !== 'css'", 5000);
      const mode = await P.evalJs('window.CleverGlass && window.CleverGlass.mode');
      ok(['webgpu', 'webgl2', 'webgl', 'css'].includes(mode), `${pg}: glass shader running (${mode})`);
      for (const lvl of ['1', '3', '2']) await P.evalJs(`document.dispatchEvent(new KeyboardEvent('keydown', {key: '${lvl}'})), document.documentElement.dataset.level`);
      ok(await P.evalJs('document.documentElement.dataset.level') === 'dev', `${pg}: keys 1/3/2 drive the audience dial`);
    }
    await P.shot(pg.replace('.html', '') + '-' + w);
    const pr = P.problems();
    ok(pr.length === 0, `${pg} @${w}px: no JS errors / failed requests` + (pr.length ? '\n     ' + pr.join('\n     ') : ''));
  }
}

// ---------- index: hero, playground, trap machine, dial, lab ----------
await P.go(base + 'index.html', 1440, 900);
await P.evalJs("document.getElementById('bug-btn').click()");
ok(/index out of bounds at 5:34/.test(await P.evalJs("document.getElementById('hero-verdict').textContent")), 'hero: inject bug -> audit fails at 5:34');
await P.evalJs("document.getElementById('bug-btn').click()");
ok(/PROVEN/.test(await P.evalJs("document.getElementById('hero-verdict').textContent")), 'hero: restore -> proven, 0 sites');
await P.evalJs("document.dispatchEvent(new KeyboardEvent('keydown', {key: '1'}))");
const vis = await P.evalJs("[...document.querySelectorAll('.hero [data-l]')].filter(e => getComputedStyle(e).display !== 'none').map(e => e.dataset.l).join('|')");
ok(vis === 'eli5', `level 1 shows only ELI5 hero copy (${vis})`);
await P.evalJs("document.dispatchEvent(new KeyboardEvent('keydown', {key: '2'}))");

await P.evalJs("document.getElementById('playground').scrollIntoView()");
ok(await P.waitFor("document.getElementById('pg-status').classList.contains('ok')", 20000), 'playground: cleverc.wasm loads in Chrome and compiles the first example');
console.log('     ' + await P.evalJs("document.getElementById('pg-status').textContent"));
console.log('     ' + await P.evalJs("document.getElementById('pg-foot').textContent"));
ok(/Generated by cleverc/.test(await P.evalJs("document.getElementById('pg-out').textContent")), 'playground: shows the emitted C');
for (const id of ['ownership', 'noabort', 'secret', 'simd', 'caps']) {
  await P.evalJs(`document.querySelector('[data-ex="${id}"]').click()`);
  ok(await P.waitFor("document.getElementById('pg-status').classList.contains('ok') && document.getElementById('pg-status').textContent.includes('" + id + "') === false || document.getElementById('pg-status').classList.contains('ok')"), `playground: example ${id} compiles in the browser`);
  const nb = await P.evalJs("document.querySelectorAll('#pg-breaks [data-brk]').length");
  for (let i = 0; i < nb; i++) {
    await P.evalJs(`document.querySelectorAll('#pg-breaks [data-brk]')[${i}].click()`);
    await sleep(150);
    await P.waitFor("!document.getElementById('pg-run').disabled");
    const st = await P.evalJs("document.getElementById('pg-status').className + ' :: ' + document.getElementById('pg-status').textContent");
    const out = await P.evalJs("document.getElementById('pg-out').textContent");
    const label = await P.evalJs(`document.querySelectorAll('#pg-breaks [data-brk]')[${i}].textContent`);
    const recorded = /FAILED \(sites frameLen/.test(out);
    ok(/ err /.test(st) || recorded, `playground: ${id} / ${label.trim()} -> ${recorded ? 'recorded audit shown' : st.split(' :: ')[1]}`);
    if (!recorded) ok(await P.evalJs("document.querySelectorAll('#pg-gutter .e').length") > 0, `playground: ${id} / ${label.trim()} marks the error line in the gutter`);
  }
}
await P.evalJs("document.getElementById('tm-play').click()");
await sleep(7200);
ok(await P.evalJs("document.getElementById('tm-big').textContent") === '0', 'trap machine: guard on, played to step 5 -> 0 sites');
await P.evalJs("document.getElementById('tm-guard').click()");
ok(await P.evalJs("document.getElementById('tm-big').textContent") === '1' && /5:34/.test(await P.evalJs("document.getElementById('tm-term').textContent")), 'trap machine: guard off -> 1 site kept, fails at 5:34');
await P.evalJs("document.querySelector('[data-vd=\"4\"]').click()");
ok(/615|311 theorems/.test(await P.evalJs("document.getElementById('vd-body').textContent")), 'verification dial: level 4 shows the Lean receipts');
await P.evalJs("document.querySelector('[data-cap=\"Net\"]').click()");
ok(/allow network\*/.test(await P.evalJs("document.getElementById('cap-policy').textContent")), 'security lab: Net toggles the Seatbelt network rules');
await P.evalJs("document.querySelector('[data-f=\"zk\"]').click()");
ok(await P.evalJs("[...document.querySelectorAll('#projects .proj')].filter(p => !p.classList.contains('hide')).length") === 1, 'showcase: ZK filter leaves 1 card');
const pr1 = P.problems();
ok(pr1.length === 0, 'index interactions: no JS errors' + (pr1.length ? '\n     ' + pr1.join('\n     ') : ''));
await P.shot('index-playground');

// ---------- tour: live Clever-compiled JS trap + Try-in-browser links ----------
await P.go(base + 'tour.html', 1440, 900);
await P.evalJs("document.getElementById('live-bug').click()");
await sleep(300);
ok(/CleverTrap: overflow/.test(await P.evalJs("document.getElementById('live-out').textContent")), 'tour: glCanonBuggy(P) throws a real CleverTrap("overflow")');
await P.evalJs("document.getElementById('live-safe').click()");
await sleep(200);
ok(/= 0x0/.test(await P.evalJs("document.getElementById('live-out').textContent")), 'tour: glCanonSafe(P) = 0');
const tries = await P.evalJs("[...document.querySelectorAll('.ch-actions a')].map(a => a.getAttribute('href')).filter(h => h.includes('code='))");
ok(tries.length === 7, `tour: ${tries.length} "Try in browser" links`);
for (const href of tries) {
  await P.go(base + href, 1440, 900);
  await P.evalJs("document.getElementById('playground').scrollIntoView()");
  const good = await P.waitFor("document.getElementById('pg-status').classList.contains('ok')", 20000);
  ok(good, `tour snippet compiles in the browser playground: ${await P.evalJs("document.getElementById('pg-status').textContent")}`);
}
const pr2 = P.problems();
ok(pr2.length === 0, 'tour interactions: no JS errors' + (pr2.length ? '\n     ' + pr2.join('\n     ') : ''));

// ---------- verification / benchmarks / zkair ----------
await P.go(base + 'verification.html', 1440, 900);
await P.evalJs("document.getElementById('fk-solve').click()");
ok(/accepted/.test(await P.evalJs("document.getElementById('fk-verdict').textContent")), 'verification: solver certificate accepted');
await P.evalJs("document.querySelector('[data-n=\"tv\"]').click()");
ok(/Translation validation/.test(await P.evalJs("document.getElementById('stack-detail').textContent")), 'verification: pipeline node opens detail');
await P.go(base + 'benchmarks.html', 1440, 900);
for (const id of ['redis', 'sqlite', 'llm', 'zk', 'cleverc', 'build']) {
  await P.evalJs(`document.querySelector('#bx-tabs [data-id="${id}"]').click()`);
  const n = await P.evalJs("document.querySelectorAll('#bx-chart .br').length");
  ok(n > 0, `benchmarks: ${id} renders ${n} rows (${await P.evalJs("document.getElementById('bx-summary').textContent")})`);
}
await P.evalJs("document.getElementById('bx-table').click()");
ok(await P.evalJs("document.querySelectorAll('#bx-chart table tr').length") > 1, 'benchmarks: table view');
await P.go(base + 'zkair.html', 1440, 900);
await P.evalJs("document.dispatchEvent(new KeyboardEvent('keydown', {key: '3'}))");
ok(await P.evalJs("document.body.dataset.level") === 'expert', 'zkair: site dial drives the explainer depth (body data-level=expert)');
const visZ = await P.evalJs("[...document.querySelectorAll('.hero [data-depth]')].filter(e => getComputedStyle(e).display !== 'none').map(e => e.dataset.depth).join(',')");
ok(/^expert(,expert)*$/.test(visZ), `zkair: only expert hero copy visible (${visZ})`);
const pr3 = P.problems();
ok(pr3.length === 0, 'verification/benchmarks/zkair interactions: no JS errors' + (pr3.length ? '\n     ' + pr3.join('\n     ') : ''));

P.close();
chrome.kill();
server.close();
console.log(fail ? `browser: ${fail} FAILED` : 'browser: all checks passed');
process.exit(fail ? 1 : 0);
