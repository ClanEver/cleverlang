/* Homepage interactions: hero bug injection, trap machine, verification dial, security lab,
   showcase filters. All verdict text below is verbatim compiler output recorded on 2026-11-28
   (see WEBSITE_READY.md for the commands); nothing here is simulated beyond animation. */
(function () {
  'use strict';
  const $ = (s, r) => (r || document).querySelector(s);
  const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));
  const C = window.Clever;
  const glass = () => window.CleverGlass || { stress() {}, pulse() {} };
  const esc = C.esc;

  // =============== HERO: inject a bug, watch the audit catch it ===============
  const HERO_SRC = [
    '// Read a big-endian u16 length prefix from untrusted bytes.',
    '@noabort(strict)',
    'export fun frameLen(buf: &Bytes, off: U64): U64 =',
    '  if (off < buf.len@@GUARD@@) {',
    '    (buf[off].toU64() << 8u64) | @@HOT@@buf[off + 1u64]@@/HOT@@.toU64()',
    '  } else {',
    '    0u64',
    '  }',
  ].join('\n');
  const GUARD = ' && buf.len - off >= 2u64';
  let broken = false;

  function renderHero() {
    const code = $('#hero-code');
    if (!code) return;
    let h = C.highlight(HERO_SRC.replace('@@GUARD@@', '\u0001').replace('@@HOT@@', '\u0002').replace('@@/HOT@@', '\u0003'));
    h = h.replace('\u0001', broken ? '<span class="gone">' + esc(GUARD) + '</span>' : '<span class="guard">' + esc(GUARD) + '</span>');
    h = h.replace('\u0002', broken ? '<span class="hot">' : '<span>').replace('\u0003', '</span>');
    code.innerHTML = C.withLines(h);
    const btn = $('#bug-btn');
    btn.classList.toggle('broken', broken);
    btn.setAttribute('aria-pressed', String(broken));
    btn.textContent = broken ? 'Restore the length check' : 'Inject bug: drop the length check';
    $('#hero-verdict').innerHTML = broken
      ? '<span class="bad">✗ BUILD FAILED</span> · noabort frameLen: index out of bounds at 5:34'
      : '<span class="ok">✓ PROVEN</span> · noabort frameLen: 0 trap sites survive';
    $('#hero-counters').innerHTML = broken
      ? '<span class="nz">trap sites <b>1</b></span><span class="nz"><code>__builtin_trap()</code> <b>1</b></span><span class="nz">arm64 <code>brk</code> <b>1</b></span><span class="nz">wasm trap <b>1</b></span>'
      : '<span class="z">trap sites <b>0</b></span><span class="z"><code>__builtin_trap()</code> <b>0</b></span><span class="z">arm64 <code>brk</code> <b>0</b></span><span class="z">wasm trap <b>0</b></span>';
    const term = $('#hero-term');
    term.innerHTML = broken
      ? '<span class="p">$</span> clever c wire.clvr --require-noabort\n' +
        'wire.clvr: --require-noabort: an `@noabort` obligation failed:\n' +
        '<span class="bad">noabort     frameLen: FAILED (sites frameLen: index out of bounds at 5:34)</span>\n' +
        '<span class="p">$</span> clever checks wire.clvr\n' +
        'wire.clvr:5:34  bounds  buf[off + 1]   in frameLen\n' +
        '    cost 2   kept: missing <span class="hl">(holds under: requires off + 2 &lt;= buf_len)</span>\n' +
        'total: 1 sites, static cost 2 Flow instructions'
      : '<span class="p">$</span> CLEVER_TV=strict clever c wire.clvr --require-noabort -o wire.c\n' +
        '<span class="ok">exit 0</span>   <span class="dim"># translation validated, every @noabort obligation met</span>\n' +
        '<span class="p">$</span> clever checks wire.clvr\n' +
        'total: <span class="ok">0 sites</span>, static cost 0 Flow instructions\n' +
        '<span class="p">$</span> clang -O2 -c wire.c &amp;&amp; objdump -d wire.o | grep -c brk\n' +
        '<span class="ok">0</span>';
    term.classList.add('open');
  }
  if ($('#hero-card')) {
    $('#bug-btn').addEventListener('click', () => {
      broken = !broken;
      glass().stress(broken ? 1 : 0);
      if (!broken) glass().pulse();
      renderHero();
    });
    renderHero();
    $('#hero-term').classList.remove('open');
    setTimeout(() => $('#hero-term').classList.add('open'), 900);
  }

  // =============== TRAP MACHINE ===============
  // \u0011..\u0014 open trap-site markers A..D, \u0002 closes one (control chars survive highlighting)
  const TM_SRC_ON = [
    '// Read a big-endian u16 length prefix from untrusted bytes.',
    '@noabort(strict)',
    'export fun frameLen(buf: &Bytes, off: U64): U64 =',
    '  if (off < buf.len && \u0011buf.len - off\u0002 >= 2u64) {',
    '    (\u0013buf[off]\u0002.toU64() << 8u64) | \u0014buf[\u0012off + 1u64\u0002]\u0002.toU64()',
    '  } else {',
    '    0u64',
    '  }',
  ].join('\n');
  const TM_SRC_OFF = TM_SRC_ON.replace(' && \u0011buf.len - off\u0002 >= 2u64', '');
  const SITES = {
    A: { code: 'buf.len - off', kind: 'overflow (underflow)', why: { fact: 'dominated by off < buf.len, so it cannot underflow' }, by: 2 },
    B: { code: 'off + 1u64', kind: 'overflow', why: { fact: 'off < buf.len ≤ 2⁶⁴−1, so off + 1 fits' }, by: 3 },
    C: { code: 'buf[off]', kind: 'bounds', why: { fact: 'branch fact off < buf.len' }, by: 2 },
    D: { code: 'buf[off + 1u64]', kind: 'bounds', why: { fact: 'off + 1 < buf.len follows linearly from buf.len − off ≥ 2', missing: 'kept: missing (holds under: requires off + 2 <= buf_len)' }, by: 3 },
  };
  const STAGES = [
    { n: '1', short: 'Paranoid traps', title: 'Every risky operation starts checked',
      eli5: 'Clever starts out paranoid: every addition and every list lookup gets a safety net.',
      dev: 'Lowering to Flow IR inserts a trap site for every operation that can fail: overflow on + and −, bounds on every index. Nothing is unchecked by default.',
      expert: 'Unoptimized Flow IR (clever flow --no-opt): each partial operation lowers to a guarded trap with its reason (overflow, outOfBounds). This is the reference semantics the validator compares against.' },
    { n: '2', short: 'Facts & intervals', title: 'Branch conditions become facts',
      eli5: 'Inside the "if", Clever remembers what the "if" just checked, so some nets are clearly unnecessary.',
      dev: 'Forward unsigned intervals and dominating branch facts: inside `if (off < buf.len)`, a load at `buf[off]` is provably in bounds, so its check is dead.',
      expert: 'Interval / constant propagation with branch facts on immutable scalar operands, scoped to the dominated region. Facts never come from memory or source laws; six interval transfer rules are kernel-checked (OptimizeProofs).' },
    { n: '3', short: 'Linear + Farkas', title: 'Relational facts, certified',
      eli5: 'Some nets need a bit of algebra to remove. A solver does the algebra and writes down its working so a proven checker can mark it.',
      dev: '`off + 1 < buf.len` is not an interval fact, it relates two variables. The linear engine proves it from `buf.len - off >= 2` and emits a certificate.',
      expert: 'The untrusted search (Clever.Flow.Linear.Search) refutes the negated obligation and returns a Farkas certificate: a non-negative combination of hypotheses yielding 0 < 0. Clever.Flow.Linear.Cert checks it, and that checker is proven sound in Lean.' },
    { n: '4', short: '--tv=strict', title: 'The optimizer is checked, every function',
      eli5: 'A second, independent inspector compares the program before and after the clean-up and refuses it if anything changed meaning.',
      dev: 'Translation validation re-checks each optimized function against its input. With CLEVER_TV=strict (CI, clever-llm builds) a rejection fails the build.',
      expert: 'Per-function refinement check over Optimize (inlining, folding, promote/shadow certificates, the linear engine\'s removals); value rules proven in ValidateProofs, the walker proven on scalar code with branches and joins (checkFunc_sound).' },
    { n: '5', short: '0-trap audit', title: '@noabort(strict): nothing may survive',
      eli5: 'Last step: count the safety nets left. For this function the answer must be zero, or the program does not build.',
      dev: '--require-noabort (or any @noabort(strict) function) fails the build if a single trap site survives, and points at the line and column with the missing precondition.',
      expert: 'The audit runs on the final Flow after optimization for every target (C and wasm). A kept site is reported with the weakest precondition that would discharge it, here `requires off + 2 <= buf_len`.' },
  ];
  let tmStep = 0, tmGuard = true, tmTimer = 0;

  function siteState(id) {
    if (!tmGuard && id === 'A') return 'absent';
    if (tmStep === 0) return 'live';
    const s = SITES[id];
    if (!tmGuard && id === 'D') return tmStep >= 2 ? 'kept' : 'live';
    return tmStep + 1 >= s.by ? 'done' : 'live';
  }
  function renderTM() {
    if (!$('#tm-steps')) return;
    const src = tmGuard ? TM_SRC_ON : TM_SRC_OFF;
    let h = C.highlight(src);
    h = h.replace(/[\u0011-\u0014]/g, (m) => { const id = 'ABCD'[m.charCodeAt(0) - 0x11]; return '<span class="site-tag ' + siteState(id) + '" title="trap site ' + id + '">' + id + '</span>'; }).replace(/\u0002/g, '');
    $('#tm-code').innerHTML = C.withLines(h);
    $('#tm-note').innerHTML = tmGuard
      ? 'Guard <b>on</b>: 4 trap sites before optimization, <b>0</b> after. The build passes.'
      : 'Guard <b>off</b>: 3 trap sites before optimization (site A disappears with the subtraction), <b>1</b> after. The build fails at line 5, column 34.';
    $('#tm-steps').innerHTML = STAGES.map((s, i) => '<button type="button" role="tab" class="step' + (i === tmStep ? ' on' : i < tmStep ? ' past' : '') + '" data-step="' + i + '" aria-selected="' + (i === tmStep) + '"><b>' + s.n + '</b><span>' + s.short + '</span></button>').join('');
    const st = STAGES[tmStep];
    $('#tm-title').textContent = st.title;
    $('#tm-desc').textContent = st[C.level] || st.dev;
    const ids = Object.keys(SITES).filter((id) => siteState(id) !== 'absent');
    const live = ids.filter((id) => siteState(id) === 'live' || siteState(id) === 'kept').length;
    const big = $('#tm-big');
    big.textContent = String(live);
    big.style.color = live === 0 ? 'var(--green)' : (tmStep === 4 ? 'var(--red)' : 'var(--ink)');
    $('#tm-biglabel').textContent = live === 1 ? 'trap site left' : 'trap sites left';
    $('#tm-sites').innerHTML = ids.map((id) => {
      const s = SITES[id], state = siteState(id);
      const why = state === 'done' ? '✓ ' + s.why.fact : state === 'kept' ? '✗ ' + s.why.missing : 'checked at run time';
      return '<div class="tm-site ' + state + '"><span class="id">' + id + '</span><span><code>' + esc(s.code) + '</code> <span class="why">· ' + s.kind + '</span><br><span class="why">' + esc(why) + '</span></span><span class="chip ' + (state === 'done' ? 'g' : state === 'kept' ? 'r' : 'o') + '">' + (state === 'done' ? 'deleted' : state === 'kept' ? 'kept' : 'live') + '</span></div>';
    }).join('');
    const term = $('#tm-term');
    if (tmStep === 0) term.innerHTML = '<span class="p">$</span> clever flow wire.clvr --no-opt | grep -c trap\n' + (tmGuard ? '4' : '3');
    else if (tmStep < 3) term.innerHTML = '<span class="dim"># optimizer: facts → linear engine → certificate check</span>\n' + (tmGuard ? 'sites removed so far: ' + (4 - live) + ' of 4' : 'sites removed so far: ' + (3 - live) + ' of 3');
    else if (tmStep === 3) term.innerHTML = '<span class="p">$</span> CLEVER_TV=strict clever c wire.clvr -o wire.c\n<span class="ok">exit 0</span>  <span class="dim"># every optimized function refines its input</span>';
    else term.innerHTML = tmGuard
      ? '<span class="p">$</span> clever c wire.clvr --require-noabort\n<span class="ok">exit 0</span>\n<span class="p">$</span> clever checks wire.clvr\ntotal: <span class="ok">0 sites</span>, static cost 0 Flow instructions'
      : '<span class="p">$</span> clever c wire.clvr --require-noabort\nwire.clvr: --require-noabort: an `@noabort` obligation failed:\n<span class="bad">noabort     frameLen: FAILED (sites frameLen: index out of bounds at 5:34)</span>\n<span class="p">$</span> clever checks wire.clvr\nwire.clvr:5:34  bounds  buf[off + 1]   in frameLen\n    cost 2   kept: missing <span class="hl">(holds under: requires off + 2 &lt;= buf_len)</span>';
    glass().stress(tmStep === 4 && !tmGuard ? 0.85 : (broken ? 1 : 0));
  }
  function tmGo(i) { tmStep = Math.max(0, Math.min(4, i)); renderTM(); }
  if ($('#tm-steps')) {
    $('#tm-steps').addEventListener('click', (e) => { const b = e.target.closest('[data-step]'); if (b) { stopPlay(); tmGo(+b.dataset.step); } });
    $('#tm-prev').addEventListener('click', () => { stopPlay(); tmGo(tmStep - 1); });
    $('#tm-next').addEventListener('click', () => { stopPlay(); tmGo(tmStep + 1); });
    $('#tm-guard').addEventListener('change', (e) => { tmGuard = e.target.checked; renderTM(); if (tmStep === 4 && tmGuard) glass().pulse(); });
    const stopPlay = () => { clearInterval(tmTimer); tmTimer = 0; $('#tm-play').textContent = '▶ Play'; };
    $('#tm-play').addEventListener('click', () => {
      if (tmTimer) { stopPlay(); return; }
      tmGo(0);
      $('#tm-play').textContent = '❚❚ Pause';
      tmTimer = setInterval(() => { if (tmStep >= 4) { stopPlay(); return; } tmGo(tmStep + 1); }, 1600);
    });
    renderTM();
  }

  // =============== VERIFICATION DIAL ===============
  const LEVELS = [
    { n: 1, name: 'Automatic safety', sub: 'no annotations', effort: 8,
      what: {
        eli5: 'You write normal code. Clever stops crashes caused by bad memory, catches number overflows, and keeps secrets secret, all without being asked.',
        dev: 'Memory safety via ownership and second-class borrows, checked arithmetic and bounds, Secret<T> information-flow typing, capability-passing I/O. Translation validation is on by default, and --sandbox turns reachable capabilities into a kernel policy.',
        expert: 'Checked semantics (traps, not UB) with total reference semantics; borrows are non-escaping so &mut is state passing; translation validation of Optimize by default (strict in CI); Seatbelt/Landlock+seccomp from capsOf(main).' },
      code: 'fun total(xs: &Buf<U64>): U64 {\n  var s = 0u64\n  for (i in 0u64 until xs.len) { s = s + xs[i] }\n  s\n}',
      users: [['clever-redis', '5,033 lines · 0 unsafe'], ['clever-sqlite', '10,909 lines · 0 unsafe'], ['cleverc', '17,115 lines · 0 unsafe · 0 extern'], ['clever-llm', 'engine src · 0 unsafe']] },
    { n: 2, name: '@noabort(strict)', sub: 'one attribute', effort: 30,
      what: {
        eli5: 'You add one word on top of a function: it must never crash. If Clever can\'t prove that, it tells you exactly which line could.',
        dev: 'Every trap site must be eliminated by the optimizer (facts, linear engine, certificates) or the build fails with line, column and the missing precondition. Ideal for parsers and anything touching untrusted input.',
        expert: 'Obligation: after Optimize, no trap site remains in the function (C and wasm). Discharged by interval facts and Farkas-certified linear reasoning; contracts (requires) move the obligation to callers.' },
      code: '@noabort(strict)\nexport fun frameLen(buf: &Bytes, off: U64): U64 =\n  if (off < buf.len && buf.len - off >= 2u64) {\n    (buf[off].toU64() << 8u64) | buf[off + 1u64].toU64()\n  } else { 0u64 }',
      users: [['clever-sqlite', '30 / 30 exports'], ['clever-redis', '22 / 22 exports'], ['clever-db', '22 exports'], ['cleverc', '16 functions']] },
    { n: 3, name: 'In-file laws', sub: 'proof by bv', effort: 55,
      what: {
        eli5: 'You write a rule next to your code, like "the answer is always between lo and hi". Clever checks it for every possible input, not just a few tests.',
        dev: 'A `law` is a property over all inputs, proven by bit-blasting to SAT; the solver\'s LRAT proof is checked by Clever\'s kernel. Laws live next to the code and run on every build.',
        expert: 'proof by bv: the law is bit-blasted, the SAT solver\'s UNSAT proof is LRAT-checked by Clever\'s kernel (FromCoreSound proven against CoreSem). Laws can also be discharged by scripts or `proof by lean:`.' },
      code: 'law clamp_in_bounds(x: U64, lo: U64, hi: U64):\n  lo > hi || (clamp(x, lo, hi) >= lo && clamp(x, lo, hi) <= hi)\n  proof by bv',
      users: [['clever-sqlite', '74 / 74 laws'], ['clever-redis', '59 / 59 laws'], ['clever-db', '47 laws'], ['cleverc', '16 / 16 laws']] },
    { n: 4, name: 'Full Lean 4 proofs', sub: 'clever lean', effort: 100,
      what: {
        eli5: 'For the most important code, like the maths that protects your messages, Clever hands the exact program to a proof assistant. It checks the code computes exactly what the official standard says, for every input.',
        dev: '`clever lean` emits a Lean 4 model of the unmodified source. Theorems then show the exported function equals the RFC/FIPS specification for all inputs, and that it never traps.',
        expert: 'Core Lean 4.34.0, no Mathlib, no sorry / native_decide / bv_decide; #print axioms ⊆ {propext, Classical.choice, Quot.sound}. E.g. seal_spec: chacha20poly1305_seal … = .ok (Rfc8439.aeadEncrypt key nonce aad pt).' },
      code: 'theorem sha256_eq_fips (out : Vector UInt8 32) (msg : Array UInt8)\n    (hs : msg.size < 2 ^ 61) :\n    sha256 out msg = .ok (FIPS.fipsSha256 msg.toList)',
      users: [['X25519 · Ed25519 field & group law', '304 theorems'], ['ChaCha20-Poly1305 · SHA-256', '311 theorems'], ['total', '615 · 0 sorry'], ['@zk_chip', 'auto-emitted AIR soundness proof']] },
  ];
  let vdLevel = 1;
  function renderVD() {
    if (!$('#vd-body')) return;
    $('#vd-ticks').innerHTML = LEVELS.map((l) => '<button type="button" data-vd="' + l.n + '" class="' + (l.n === vdLevel ? 'on' : l.n < vdLevel ? 'lit' : '') + '"><b>LEVEL ' + l.n + '</b><span>' + l.name + '</span><small>' + l.sub + '</small></button>').join('');
    const l = LEVELS[vdLevel - 1];
    $('#vd-range').value = String(vdLevel);
    const isLean = l.n === 4;
    $('#vd-body').innerHTML =
      '<div><h3>' + esc(l.name) + '</h3><p class="muted">' + esc(l.what[C.level] || l.what.dev) + '</p>' +
      '<div class="mt-m small"><b>Assurance</b></div><div class="meter"><i style="width:' + (25 * l.n) + '%"></i></div>' +
      '<div class="small mt-s"><b>Annotation effort</b></div><div class="meter"><i style="width:' + l.effort + '%;background:linear-gradient(90deg,#bbb,#555)"></i></div>' +
      '<div class="users">' + l.users.map((u) => '<div class="user"><span>' + esc(u[0]) + '</span><b>' + esc(u[1]) + '</b></div>').join('') + '</div></div>' +
      '<div><pre class="code glass" style="padding:16px;font-size:12.5px;border-radius:14px">' + (isLean ? esc(l.code).replace(/\b(theorem)\b/g, '<span class="tok-kw">$1</span>') : C.highlight(l.code)) + '</pre>' +
      (isLean ? '<pre class="term mt-s" style="font-size:11.5px"><span class="p">$</span> proofs/aead_sha256/check.sh\n== 4. axiom audit\n  311 theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}\n== 5. source grep\n  no sorry / axiom / native_decide / bv_decide\n<span class="ok">OK</span> (386 s)</pre><p class="tiny muted mt-s">Boundaries: X25519 assumes safegcd inversion = z^(p−2); Ed25519 verify path unproven; theorems are about the Lean model. <a href="verification.html#ledger">Full ledger →</a></p>'
        : l.n === 3 ? '<pre class="term mt-s" style="font-size:11.5px"><span class="p">$</span> clever prove clamp.clvr\nproven (clever kernel)  clamp_in_bounds\nproven (clever kernel)  clamp_idempotent\nproven (clever kernel)  midpoint_in_range</pre><p class="tiny muted mt-s">Laws from docs/book/01-quickstart.md.</p>'
        : l.n === 2 ? '<pre class="term mt-s" style="font-size:11.5px"><span class="p">$</span> clever checks wire.clvr\ntotal: <span class="ok">0 sites</span>, static cost 0 Flow instructions</pre>'
        : '<pre class="term mt-s" style="font-size:11.5px"><span class="p">$</span> clever c tests/sandbox/fs.clvr --exe --sandbox -o fs\n<span class="dim"># kernel policy: Fs, Out — fork/exec/net denied</span></pre>') +
      '</div>';
  }
  if ($('#vd-body')) {
    $('#vd-range').addEventListener('input', (e) => { vdLevel = +e.target.value; renderVD(); });
    $('#vd-ticks').addEventListener('click', (e) => { const b = e.target.closest('[data-vd]'); if (b) { vdLevel = +b.dataset.vd; renderVD(); } });
    renderVD();
  }

  // =============== SECURITY LAB ===============
  const SB = {
    pure: {
      caps: 'Out',
      seatbelt: '(version 1)\n(deny default)\n(allow sysctl-read (sysctl-name "hw.optional.arm.FEAT_DIT"))',
      linux: 'Landlock handles every file right of the running ABI, allows none; TCP bind/connect denied (ABI >= 4); no_new_privs; seccomp: execve, execveat, fork, vfork, clone without CLONE_THREAD -> EPERM, clone3 -> ENOSYS, socket(non-AF_UNIX) -> EPERM',
      mac: { open_outside: 'EPERM', create_root: 'EPERM', bind: 'EPERM', connect: 'EPERM', fork: 'EPERM', exec: 'EPERM' },
      lin: { open_outside: 'EACCES', create_root: 'EACCES', bind: 'no-socket', connect: 'EPERM', fork: 'EPERM', exec: 'EPERM' },
      src: 'fun main(io: Io): U8 {\n  io.out.println(b"fib(90) = …")   // Out only\n  0u8\n}' },
    fs: {
      caps: 'Fs, Out',
      seatbelt: '(version 1)\n(deny default)\n(allow sysctl-read (sysctl-name "hw.optional.arm.FEAT_DIT"))\n(allow file-read* file-write* (subpath "ROOT"))',
      linux: 'Landlock handles every file right of the running ABI, allows them (but EXECUTE) beneath $CLEVER_ROOT; TCP bind/connect denied (ABI >= 4); no_new_privs; seccomp: execve, execveat, fork, vfork, clone without CLONE_THREAD -> EPERM, clone3 -> ENOSYS, socket(non-AF_UNIX) -> EPERM',
      mac: { open_outside: 'EPERM', create_root: 'ok', bind: 'EPERM', connect: 'EPERM', fork: 'EPERM', exec: 'EPERM' },
      lin: { open_outside: 'EACCES', create_root: 'ok', bind: 'no-socket', connect: 'EPERM', fork: 'EPERM', exec: 'EPERM' },
      src: 'fun main(io: Io): U8 {\n  val (out, err, inp, fs, clock, rng, net, args) = io\n  val h = fs.open(b"note.txt", 1)        // Fs\n  …\n}' },
    net: {
      caps: 'Net, Out',
      seatbelt: '(version 1)\n(deny default)\n(allow sysctl-read (sysctl-name "hw.optional.arm.FEAT_DIT"))\n(allow network*)\n(allow system-socket)\n(allow mach-lookup (global-name "com.apple.dnssd.service"))\n(allow network-outbound (literal "/private/var/run/mDNSResponder"))\n(allow file-read* (literal "/private/etc/hosts") (literal "/private/etc/services") (literal "/private/etc/resolv.conf") (literal "/private/var/run/resolv.conf"))',
      linux: 'Landlock handles every file right of the running ABI, allows none; resolver files readable; TCP not restricted; no_new_privs; seccomp: execve, execveat, fork, vfork, clone without CLONE_THREAD -> EPERM, clone3 -> ENOSYS',
      mac: { open_outside: 'EPERM', create_root: 'EPERM', bind: 'ok', connect: 'ok', fork: 'EPERM', exec: 'EPERM' },
      lin: { open_outside: 'EACCES', create_root: 'EACCES', bind: 'ok', connect: 'ok', fork: 'EPERM', exec: 'EPERM' },
      src: 'fun main(io: Io): U8 {\n  val (out, err, inp, fs, clock, rng, net, args) = io\n  // net.listen / net.connect over loopback   // Net\n  …\n}' },
    fsnet: {
      caps: 'Fs, Net, Out',
      seatbelt: '(version 1)\n(deny default)\n(allow sysctl-read (sysctl-name "hw.optional.arm.FEAT_DIT"))\n(allow file-read* file-write* (subpath "ROOT"))\n(allow network*)\n(allow system-socket)\n(allow mach-lookup (global-name "com.apple.dnssd.service"))\n(allow network-outbound (literal "/private/var/run/mDNSResponder"))\n(allow file-read* (literal "/private/etc/hosts") (literal "/private/etc/services") (literal "/private/etc/resolv.conf") (literal "/private/var/run/resolv.conf"))',
      linux: 'Landlock handles every file right of the running ABI, allows them (but EXECUTE) beneath $CLEVER_ROOT; resolver files readable; TCP not restricted; no_new_privs; seccomp: execve, execveat, fork, vfork, clone without CLONE_THREAD -> EPERM, clone3 -> ENOSYS',
      mac: { open_outside: 'EPERM', create_root: 'ok', bind: 'ok', connect: 'ok', fork: 'EPERM', exec: 'EPERM' },
      lin: { open_outside: 'EACCES', create_root: 'ok', bind: 'ok', connect: 'ok', fork: 'EPERM', exec: 'EPERM' },
      src: 'fun main(io: Io): U8 {\n  val (out, err, inp, fs, clock, rng, net, args) = io\n  // stores to a file and serves it   // Fs + Net\n  …\n}' },
  };
  const caps = { Fs: false, Net: false };
  function renderCaps() {
    if (!$('#cap-policy')) return;
    const key = caps.Fs && caps.Net ? 'fsnet' : caps.Fs ? 'fs' : caps.Net ? 'net' : 'pure';
    const v = SB[key];
    $$('#caps [data-cap]').forEach((b) => b.setAttribute('aria-pressed', String(caps[b.dataset.cap])));
    $('#cap-label').textContent = key + ' · ' + v.caps;
    $('#cap-src').innerHTML = C.highlight(v.src);
    $('#cap-policy').innerHTML = '<span class="p">$</span> clever c tests/sandbox/' + key + '.clvr --exe --print-sandbox\n' +
      'capabilities this build can exercise (host calls reachable from main): <span class="hl">' + v.caps + '</span>\n' +
      'macOS Seatbelt profile (ROOT = realpath($CLEVER_ROOT), default `.`):\n' +
      esc(v.seatbelt).replace(/\(allow ([^\n]*)/g, '(<span class="ok">allow</span> $1').replace(/\(deny default\)/, '(<span class="bad">deny default</span>)') +
      '\n<span class="dim">Linux: ' + esc(v.linux) + '</span>';
    const cols = ['open_outside', 'create_root', 'bind', 'connect', 'fork', 'exec'];
    const cell = (x) => '<td class="' + (x === 'ok' ? 'allow' : 'deny') + '">' + x + '</td>';
    $('#cap-mx').innerHTML = '<tr><th></th>' + ['open outside', 'create in root', 'bind', 'connect', 'fork', 'exec'].map((c) => '<th>' + c + '</th>').join('') + '</tr>' +
      '<tr><td>macOS</td>' + cols.map((c) => cell(v.mac[c])).join('') + '</tr>' +
      '<tr><td>Linux</td>' + cols.map((c) => cell(v.lin[c])).join('') + '</tr>';
    glass().pulse();
  }
  if ($('#caps')) {
    $('#caps').addEventListener('click', (e) => { const b = e.target.closest('[data-cap]'); if (b) { caps[b.dataset.cap] = !caps[b.dataset.cap]; renderCaps(); } });
    renderCaps();
  }

  // stack scan replay
  function scan() {
    const a = $('#scan-a'), b = $('#scan-b');
    if (!a) return;
    a.innerHTML = b.innerHTML = '<i></i>'.repeat(64);
    const ai = $$('i', a), bi = $$('i', b);
    let k = 0;
    const tick = () => {
      if (k >= 64) { $('#scan-a-n').textContent = '0 / 64'; $('#scan-b-n').textContent = '64 / 64'; return; }
      ai[k].className = 'zero'; bi[k].className = 'key';
      $('#scan-a-n').textContent = '0 / 64'; $('#scan-b-n').textContent = (k + 1) + ' / 64';
      k++;
      setTimeout(tick, 18);
    };
    tick();
  }
  if ($('#scan-run')) {
    $('#scan-run').addEventListener('click', scan);
    const target = $('#scan-a');
    if ('IntersectionObserver' in window) {
      const io = new IntersectionObserver((en) => { if (en[0].isIntersecting) { scan(); io.disconnect(); } }, { threshold: 0.4 });
      io.observe(target);
    } else scan();
  }

  // =============== SHOWCASE ===============
  if ($('#days')) $('#days').innerHTML = Array.from({ length: 19 }, (_, i) => '<i class="d" title="Nov ' + (9 + i) + '"></i>').join('');
  if ($('#filters')) {
    $('#filters').addEventListener('click', (e) => {
      const b = e.target.closest('[data-f]');
      if (!b) return;
      $$('#filters [data-f]').forEach((x) => x.classList.toggle('on', x === b));
      const f = b.dataset.f;
      $$('#projects .proj').forEach((p) => p.classList.toggle('hide', f !== 'all' && !p.dataset.tags.split(' ').includes(f)));
    });
  }

  document.addEventListener('clever:level', () => { renderTM(); renderVD(); });
})();
