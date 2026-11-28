/* CleverLang site runtime: audience dial (1/2/3), nav, reveal, copy, .clvr highlighting.
   Exposes window.Clever = { level, setLevel, highlight, esc }. */
(function () {
  'use strict';
  const root = document.documentElement;
  root.classList.remove('no-js');
  const LEVELS = ['eli5', 'dev', 'expert'];
  const NAMES = { eli5: 'ELI5 · Curious', dev: 'Systems Dev', expert: 'PL / Crypto / ZK Expert' };
  const store = {
    get() { try { return localStorage.getItem('clever.level'); } catch (e) { return null; } },
    set(v) { try { localStorage.setItem('clever.level', v); } catch (e) { /* private mode */ } },
  };

  const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

  let toastTimer = 0;
  function toast(text) {
    let t = document.querySelector('.level-toast');
    if (!t) { t = document.createElement('div'); t.className = 'level-toast pill'; t.setAttribute('role', 'status'); document.body.appendChild(t); }
    t.textContent = text;
    t.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => t.classList.remove('show'), 1300);
  }

  function setLevel(lvl, opts) {
    if (!LEVELS.includes(lvl)) lvl = 'dev';
    const changed = root.dataset.level !== lvl;
    root.dataset.level = lvl;
    document.querySelectorAll('[data-set-level]').forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.setLevel === lvl)));
    if (!opts || !opts.silent) { store.set(lvl); if (changed) toast('Explaining for: ' + NAMES[lvl]); }
    if (changed) document.dispatchEvent(new CustomEvent('clever:level', { detail: { level: lvl } }));
  }

  const qs = new URLSearchParams(location.search);
  setLevel(qs.get('level') || store.get() || 'dev', { silent: true });

  document.addEventListener('click', (e) => {
    const b = e.target.closest('[data-set-level]');
    if (b) { if (b.tagName === 'A') e.preventDefault(); setLevel(b.dataset.setLevel); }
    const t = e.target.closest('.nav-toggle');
    if (t) { const nav = t.closest('.nav'); const open = nav.classList.toggle('open'); t.setAttribute('aria-expanded', String(open)); }
    const c = e.target.closest('[data-copy]');
    if (c) {
      const sel = c.dataset.copy;
      const node = sel && sel.startsWith('#') ? document.querySelector(sel) : null;
      const text = node ? (node.value != null && node.tagName === 'TEXTAREA' ? node.value : node.textContent) : sel;
      const done = () => { const old = c.textContent; c.textContent = 'Copied ✓'; setTimeout(() => { c.textContent = old; }, 1300); };
      if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(text).then(done, () => {});
    }
  });

  document.addEventListener('keydown', (e) => {
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    const el = e.target;
    if (el && (el.tagName === 'INPUT' || el.tagName === 'TEXTAREA' || el.tagName === 'SELECT' || el.isContentEditable)) return;
    const i = ['1', '2', '3'].indexOf(e.key);
    if (i >= 0) setLevel(LEVELS[i]);
  });

  // ---------- .clvr syntax highlighting ----------
  const KW = new Set(['fun', 'val', 'var', 'if', 'else', 'while', 'for', 'in', 'until', 'return', 'when', 'is', 'data', 'enum', 'class', 'cap', 'models', 'export', 'private', 'public', 'internal', 'partial', 'inline', 'const', 'law', 'proof', 'by', 'requires', 'ensures', 'invariant', 'decreases', 'import', 'package', 'module', 'instance', 'extern', 'kernel', 'suspend', 'scope', 'spawn', 'await', 'par', 'true', 'false', 'this', 'declassify', 'break', 'continue', 'result', 'bv', 'lean', 'impl', 'trait', 'type', 'match', 'gpu']);
  const RE = /(\/\/[^\n]*)|(b?"(?:[^"\\\n]|\\.)*")|(@[A-Za-z_]+(?:\([a-z_, =0-9 ]*\))?)|(\b0x[0-9A-Fa-f_]+(?:[ui](?:8|16|32|64|128))?\b|\b\d[\d_]*(?:\.\d+)?(?:[ui](?:8|16|32|64|128)|f32|f64)?\b)|([A-Za-z_][A-Za-z0-9_]*)/g;
  function highlight(src) {
    let out = '', last = 0, m;
    RE.lastIndex = 0;
    while ((m = RE.exec(src))) {
      out += esc(src.slice(last, m.index));
      const t = m[0];
      if (m[1]) out += '<span class="tok-cm">' + esc(t) + '</span>';
      else if (m[2]) out += '<span class="tok-st">' + esc(t) + '</span>';
      else if (m[3]) out += '<span class="tok-at">' + esc(t) + '</span>';
      else if (m[4]) out += '<span class="tok-nu">' + esc(t) + '</span>';
      else if (KW.has(t)) out += '<span class="tok-kw">' + t + '</span>';
      else if (/^[A-Z]/.test(t)) out += '<span class="tok-ty">' + t + '</span>';
      else out += t;
      last = RE.lastIndex;
    }
    return out + esc(src.slice(last));
  }
  function withLines(html) {
    return html.split('\n').map((l, i) => '<span class="ln">' + (i + 1) + '</span>' + l).join('\n');
  }
  function paint(scope) {
    (scope || document).querySelectorAll('pre[data-clvr]').forEach((p) => {
      if (p.dataset.painted) return;
      const src = p.textContent.replace(/^\n/, '').replace(/\s+$/, '');
      p.dataset.raw = src;
      const h = highlight(src);
      p.innerHTML = p.hasAttribute('data-ln') ? withLines(h) : h;
      p.dataset.painted = '1';
    });
  }

  // ---------- reveal on scroll ----------
  function reveal() {
    const els = document.querySelectorAll('.reveal:not(.in)');
    if (!('IntersectionObserver' in window)) { els.forEach((e) => e.classList.add('in')); return; }
    const io = new IntersectionObserver((ents) => {
      ents.forEach((en) => { if (en.isIntersecting) { en.target.classList.add('in'); io.unobserve(en.target); } });
    }, { rootMargin: '0px 0px -8% 0px', threshold: 0.05 });
    els.forEach((e) => io.observe(e));
  }

  function ready() {
    paint();
    reveal();
    setLevel(root.dataset.level, { silent: true });
  }
  // scripts are loaded at the end of <body>: paint now (module scripts that read data-raw run
  // before DOMContentLoaded), and again on DOMContentLoaded for anything parsed later
  paint();
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', ready); else ready();

  window.Clever = { get level() { return root.dataset.level; }, setLevel, highlight, withLines, paint, esc };
})();
