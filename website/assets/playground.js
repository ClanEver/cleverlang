// Playground UI: edits .clvr, compiles it with the real cleverc.wasm (assets/cleverc.mjs),
// shows the emitted C, diagnostics with line markers, and the runtime checks in the C.
import { CleverC } from './cleverc.mjs';
import { EXAMPLES } from './examples.js';

const $ = (s) => document.querySelector(s);
const root = $('#pg');
if (root) init();

function init() {
  const C = window.Clever;
  const esc = C.esc;
  const ta = $('#pg-src'), hl = $('#pg-hl'), gutter = $('#pg-gutter');
  const status = $('#pg-status'), out = $('#pg-out');
  let ex = EXAMPLES[0];
  let compiler = null, loading = null, last = null, outTab = 'c', errLines = new Set();

  // ---------- examples ----------
  $('#pg-tabs').innerHTML = EXAMPLES.map((e) => `<button type="button" role="tab" data-ex="${e.id}" aria-selected="false">${esc(e.title)}</button>`).join('');
  $('#pg-tabs').addEventListener('click', (e) => { const b = e.target.closest('[data-ex]'); if (b) select(b.dataset.ex, true); });

  function select(id, compile, source) {
    ex = EXAMPLES.find((e) => e.id === id) || EXAMPLES[0];
    document.querySelectorAll('#pg-tabs [data-ex]').forEach((b) => b.setAttribute('aria-selected', String(b.dataset.ex === ex.id)));
    ta.value = source != null ? source : ex.source;
    errLines = new Set();
    paint();
    blurb();
    $('#pg-breaks').innerHTML = ex.breaks.map((b, i) => `<button type="button" class="brk" data-brk="${i}" title="Apply a real mutation and compile">⚡ ${esc(b.label)}</button>`).join('');
    if (compile) run();
  }
  function blurb() { $('#pg-blurb').textContent = ex.blurb[C.level] || ex.blurb.dev; }
  document.addEventListener('clever:level', blurb);

  $('#pg-breaks').addEventListener('click', (e) => {
    const b = e.target.closest('[data-brk]');
    if (!b) return;
    const br = ex.breaks[+b.dataset.brk];
    const src = ex.source.replace(br.find, br.replace);
    ta.value = src;
    paint();
    run(br);
  });
  $('#pg-reset').addEventListener('click', () => select(ex.id, true));
  $('#pg-share').addEventListener('click', (e) => {
    const url = new URL(location.href);
    url.search = '';
    url.searchParams.set('code', b64e(ta.value));
    url.hash = 'playground';
    const btn = e.currentTarget;
    const done = () => { btn.textContent = 'Link copied ✓'; setTimeout(() => { btn.textContent = 'Copy link'; }, 1400); };
    if (navigator.clipboard) navigator.clipboard.writeText(url.toString()).then(done, () => {}); else history.replaceState(null, '', url);
  });

  // ---------- editor ----------
  function paint() {
    const src = ta.value;
    const lines = src.split('\n');
    const h = C.highlight(src).split('\n').map((l, i) => errLines.has(i + 1) ? `<span class="eline">${l || ' '}</span>` : l).join('\n');
    hl.innerHTML = h + '\n';
    gutter.innerHTML = lines.map((_, i) => errLines.has(i + 1) ? `<span class="e">${i + 1}</span>` : String(i + 1)).join('\n');
    sync();
  }
  function sync() { hl.scrollTop = ta.scrollTop; hl.scrollLeft = ta.scrollLeft; gutter.scrollTop = ta.scrollTop; }
  ta.addEventListener('input', () => { errLines = new Set(); paint(); });
  ta.addEventListener('scroll', sync);
  ta.addEventListener('keydown', (e) => {
    if (e.key === 'Tab' && !e.shiftKey) {
      e.preventDefault();
      const s = ta.selectionStart, en = ta.selectionEnd;
      ta.setRangeText('  ', s, en, 'end');
      paint();
    } else if (e.key === 'Enter' && (e.metaKey || e.ctrlKey)) { e.preventDefault(); run(); }
  });

  // ---------- compiler ----------
  function load() {
    if (loading) return loading;
    setStatus('busy', 'Downloading cleverc.wasm (844 KB, cached after the first visit)…');
    const t0 = performance.now();
    loading = CleverC.load(new URL('cleverc.wasm', import.meta.url).href).then((c) => {
      compiler = c;
      const ms = performance.now() - t0;
      $('#pg-foot').textContent = `cleverc.wasm · 843,832 bytes · fetched + compiled in ${ms.toFixed(0)} ms · imports: env.host_write, env.host_exit · runs locally, nothing is uploaded`;
      setStatus('', `cleverc.wasm ready (${ms.toFixed(0)} ms). Press Compile, or ⌘/Ctrl+Enter.`);
      return c;
    }).catch((err) => {
      loading = null;
      setStatus('err', `Could not load cleverc.wasm: ${err.message}. Serve the site over http(s), not file://.`);
      throw err;
    });
    return loading;
  }
  if ('IntersectionObserver' in window) {
    const io = new IntersectionObserver((en) => { if (en.some((x) => x.isIntersecting)) { io.disconnect(); load().then(() => run(), () => {}); } }, { rootMargin: '400px' });
    io.observe(root);
  } else load().then(() => run(), () => {});

  $('#pg-run').addEventListener('click', () => run());

  async function run(brk) {
    const btn = $('#pg-run');
    btn.disabled = true;
    try {
      const c = await load();
      setStatus('busy', 'Compiling in your browser…');
      const mode = $('#pg-mode').value;
      const r = await c.compile(ta.value, { mode, name: ex.file });
      last = r;
      errLines = new Set(r.diagnostics.filter((d) => d.line > 0).map((d) => d.line));
      paint();
      const g = window.CleverGlass;
      if (r.code === 0) {
        const what = r.mode === 'check' ? r.stdout.trim() : `${r.stats.lines} lines of C`;
        setStatus('ok', `✓ ${r.mode === 'check' ? 'checked' : 'compiled'} ${ex.file} in ${r.ms.toFixed(1)} ms · ${what} · cleverc ${r.mode} (wasm32, local)`);
        if (g) { g.stress(0); g.pulse(); }
        showTab(brk && brk.recorded ? 'checks' : r.mode === 'check' ? 'diag' : 'c');
      } else {
        const d = r.diagnostics[0];
        setStatus('err', r.crashed ? `✗ compiler trapped: ${r.crashed}` : `✗ rejected · ${d && d.line ? `${ex.file}:${d.line}:${d.col}` : ''} ${d ? d.message : r.stderr.trim()}`);
        if (g) g.stress(0.75), setTimeout(() => g.stress(0), 1600);
        showTab('diag');
      }
      fillStats(r);
      if (brk && brk.recorded) renderOut(brk);
    } catch (err) {
      setStatus('err', `✗ ${err.message}`);
    } finally {
      btn.disabled = false;
    }
  }
  function fillStats(r) {
    const s = r.stats;
    $('#st-ms').textContent = r.ms < 10 ? r.ms.toFixed(1) + ' ms' : Math.round(r.ms) + ' ms';
    $('#st-lines').textContent = s ? s.lines.toLocaleString() : '–';
    $('#st-fns').textContent = s ? String(s.functions.length) : (r.code === 0 ? r.stdout.replace(/\D+/g, ' ').trim().split(' ')[0] || '–' : '–');
    $('#st-chk').textContent = s ? String(s.totalChecks) : '–';
  }

  // ---------- output ----------
  $('#pg-outtabs').addEventListener('click', (e) => { const b = e.target.closest('[data-out]'); if (b) showTab(b.dataset.out); });
  function showTab(t) {
    outTab = t;
    document.querySelectorAll('#pg-outtabs [data-out]').forEach((b) => b.setAttribute('aria-selected', String(b.dataset.out === t)));
    renderOut();
  }
  function renderOut(brk) {
    const r = last;
    if (!r) return;
    if (outTab === 'c') {
      out.innerHTML = r.c ? cHighlight(r.c) : `<span class="dim">// no C: ${r.mode === 'check' ? 'check-only mode' : 'the program was rejected (see Diagnostics)'}</span>`;
    } else if (outTab === 'h') {
      out.innerHTML = r.header ? cHighlight(r.header) : '<span class="dim">// no header: a header is emitted for libraries (exports, no main)</span>';
    } else if (outTab === 'diag') {
      const lines = [];
      lines.push(`<span class="p">$</span> cleverc ${r.mode === 'check' ? 'check' : r.mode} ${esc(ex.file)}${r.mode === 'check' ? '' : ' -o ' + esc(ex.file.replace(/\.clvr$/, '.c'))}`);
      if (r.stdout.trim()) lines.push(esc(r.stdout.trim()));
      if (r.stderr.trim()) lines.push(`<span class="diag">${esc(r.stderr.trim())}</span>`);
      lines.push(r.code === 0 ? '<span class="ok">exit 0</span>' : `<span class="bad">exit ${r.code}</span>`);
      out.innerHTML = lines.join('\n');
    } else {
      const s = r.stats;
      const lines = [];
      if (s) {
        lines.push('<span class="dim">// Runtime checks cleverc emitted into the C (before clang and before the full</span>');
        lines.push('<span class="dim">// compiler\'s facts / linear passes, which delete the ones they can prove dead).</span>');
        for (const [k, n] of Object.entries(s.checks)) lines.push(`${k.padEnd(10)} ${String(n).padStart(3)}`);
        lines.push(`${'total'.padEnd(10)} ${String(s.totalChecks).padStart(3)}`);
        lines.push('');
        lines.push(`functions: ${s.functions.join(', ') || '(none)'}`);
      } else lines.push('<span class="dim">// compile to C to see the checks</span>');
      const rec = (brk && brk.recorded) || (ex.breaks.find((b) => b.recorded && ta.value === ex.source.replace(b.find, b.replace)) || {}).recorded;
      if (rec) {
        lines.push('');
        lines.push('<span class="dim">// cleverc accepts this; the 0-trap audit belongs to the full Lean-hosted compiler.</span>');
        lines.push('<span class="dim">// Its real output on this exact source (recorded, not run in your browser):</span>');
        lines.push(`<span class="p">$</span> ${esc(rec.cmd)}`);
        lines.push(`<span class="bad">${esc(rec.out)}</span>`);
      }
      out.innerHTML = lines.join('\n');
    }
    out.scrollTop = 0;
  }
  function setStatus(kind, text) { status.className = 'pg-status ' + kind; status.textContent = text; }

  // ---------- C highlighting (light) ----------
  function cHighlight(src) {
    const max = 120000;
    const s = src.length > max ? src.slice(0, max) + '\n/* … truncated for display … */' : src;
    return esc(s)
      .replace(/(\/\*[\s\S]*?\*\/)/g, '<span class="dim">$1</span>')
      .replace(/^(#\w+.*)$/gm, '<span class="dim">$1</span>')
      .replace(/\b(clv_trap|clv_(?:add|sub|mul|div|rem|shl|shr|neg)_\w+|CLV_AT|clv_chk|clv_achk)\b/g, '<span class="hl">$1</span>')
      .replace(/\b(return|if|else|while|for|static|inline|const|struct|typedef|void)\b/g, '<span class="p">$1</span>');
  }

  // ---------- start ----------
  const qs = new URLSearchParams(location.search);
  const shared = qs.get('code');
  const want = qs.get('ex');
  if (shared) {
    let src = null;
    try { src = b64d(shared); } catch (e) { src = null; }
    select(want || 'ownership', false, src);
    if (src != null) document.querySelectorAll('#pg-tabs [data-ex]').forEach((b) => b.setAttribute('aria-selected', 'false'));
  } else select(want || EXAMPLES[0].id, false);
}

function b64e(s) {
  const bytes = new TextEncoder().encode(s);
  let bin = '';
  for (const b of bytes) bin += String.fromCharCode(b);
  return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}
function b64d(s) {
  const bin = atob(s.replace(/-/g, '+').replace(/_/g, '/'));
  return new TextDecoder().decode(Uint8Array.from(bin, (c) => c.charCodeAt(0)));
}
