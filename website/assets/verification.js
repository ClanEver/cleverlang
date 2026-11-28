/* verification.html: clickable pipeline + interactive Farkas certificate checker. */
(function () {
  'use strict';
  const $ = (s) => document.querySelector(s);
  const C = window.Clever;
  const esc = C.esc;

  const N = {
    src: { t: 'Source and static checks', l: 'checked',
      eli5: 'Before anything runs, Clever reads your program and refuses mistakes: wrong types, using something after giving it away, or letting a secret steer the program.',
      dev: 'Type checking, ownership (moves, second-class borrows), exhaustiveness, Secret<T> information flow and capability affinity. Errors carry file:line:col.',
      expert: 'Static semantics over the surface language: affine capabilities, non-escaping borrows (state-passing), IFC labels without implicit declassification; recursion needs a decreases measure except among partial funs.',
      r: '$ clever check own_bad.clvr\nown_bad.clvr:23:3: `acc` was moved at 22:3; write `acc.share()` before the move to keep a second reference' },
    flow: { t: 'Paranoid Flow IR', l: 'proven',
      eli5: 'The program is rewritten into a simpler form where every risky step has a safety net attached.',
      dev: 'Lowering makes every partial operation explicit: overflow, division by zero, shift range, bounds, unwrap, contract. This IR defines what "correct" means for every backend.',
      expert: 'Flow IR has a reference interpreter and is the input to Optimize, the validator, and (via Core) the Lean model. Trap reasons are part of the observable semantics.',
      r: '$ clever flow wire.clvr --no-opt | grep -c trap\n4' },
    facts: { t: 'Facts: intervals and branch conditions', l: 'proven',
      eli5: 'Inside "if x is small", the compiler remembers that x is small and removes nets that can\'t be needed.',
      dev: 'Forward unsigned intervals and known constants, plus dominating branch facts on immutable scalars. Facts never come from memory or from source laws.',
      expert: 'Clever/Tests/OptimizeProofs.lean kernel-checks six interval transfer rules (add, mul, …); 32,135 interval samples are differentially tested. The linear engine is bounded per query (2,000 queries, 8 paths, slices of 96 facts).',
      r: 'docs/guides/OPTIMIZER.md: "Facts never come from memory or from source laws."' },
    linear: { t: 'Linear engine with Farkas certificates', l: 'proven',
      eli5: 'For harder cases a solver does some algebra and writes down its working, and a small checker proven correct marks it.',
      dev: 'Relational obligations like off + 1 < buf.len go to a linear-arithmetic search. It returns a certificate; only a certificate the checker accepts can delete a check.',
      expert: 'Untrusted producer (Clever.Flow.Linear.Search / proveLinear?) emits a Farkas refutation per negated branch; Clever.Flow.Linear.Cert checks it, with a soundness theorem in Clever/Kernel/Linear.lean. Try it in the section below.',
      r: '-- Clever/Kernel/Linear.lean\n/-! ## The verified certificate checker and soundness theorem -/\n/-- A linear arithmetic proof certificate: one `Clever.Flow.Linear.Cert` per negated branch. -/' },
    tv: { t: 'Translation validation (--tv=strict)', l: 'checked',
      eli5: 'A second inspector compares the program before and after clean-up and stops the build if the meaning changed.',
      dev: 'Each optimized function is checked to refine its input. On by default; CLEVER_TV=strict turns any rejection into a build failure (the test suite and clever-llm\'s CUDA builds use it).',
      expert: 'Covers inlining, folding, pruning, promote and field-shadow certificates, zero fills, ghost code and linear removals. Value rules proven (ValidateProofs.lean); the walker proven on scalar code with branches and joins (checkFunc_sound), not yet beyond. Loop expansion and wasm-only steps are differential-tested.',
      r: '$ CLEVER_TV=strict clever c wire.clvr --require-noabort -o wire.c\nexit 0' },
    noabort: { t: '@noabort(strict) audit', l: 'checked',
      eli5: 'The final count of safety nets must be zero for functions that promise never to crash.',
      dev: 'After optimization, any surviving trap site in an @noabort(strict) function fails the build, with the line, column and the precondition that would discharge it.',
      expert: 'Runs on the final Flow for each target. clever checks lists kept sites with why = missing and a weakest-precondition hint; --require-noabort makes the whole build an obligation.',
      r: 'noabort     frameLen: FAILED (sites frameLen: index out of bounds at 5:34)\n    cost 2   kept: missing (holds under: requires off + 2 <= buf_len)' },
    backends: { t: 'Backends', l: 'tested',
      eli5: 'Finally the program is turned into something a computer, a browser or a graphics card can run.',
      dev: 'C (clang/gcc), Wasm via clang or Clever\'s own direct emitter, JS, CUDA, Metal and WGSL. Differential tests run every test program on interp, C, Wasm and JS.',
      expert: 'The direct Wasm emitter has a soundness proof (emitWasm_sound); the C path trusts clang. 947/947 programs pass on interp/C/wasm/JS; the torture fuzzer found and fixed 5 compiler bugs over 1,705 programs.',
      r: '$ tests/run.sh\n947/947 programs passed on all targets (interp, c, wasm, js) in 257.9s' },
    laws: { t: 'proof by bv: in-file laws', l: 'proven',
      eli5: 'A rule written next to the code is checked for every possible input, not just a few examples.',
      dev: 'Laws bit-blast to SAT; the UNSAT proof (LRAT) is checked by Clever\'s own kernel. clever-sqlite has 74, clever-redis 59, clever-db 47.',
      expert: 'Word kernel FromCoreSound is proven against CoreSem; the data kernel (enums, &mut, loops, Bytes, arrays) is tested via rec-diff. Laws may also be discharged by scripts or proof by lean:.',
      r: '$ clever prove clamp.clvr\nproven (clever kernel)  clamp_in_bounds  [sha256:8c8b82c82166…; bv]' },
    lean: { t: 'clever lean: full functional proofs', l: 'proven',
      eli5: 'The most important code is handed to a proof assistant, which checks it matches the official standard for every possible input.',
      dev: 'clever lean emits a Lean 4 model of the source. Theorems state that each exported function equals an RFC/FIPS spec and never traps. 615 such theorems cover X25519, Ed25519, ChaCha20-Poly1305 and SHA-256.',
      expert: 'Core Lean 4.34.0, no Mathlib. Models are regenerated by check.sh on every run; the sources are unmodified, so generated code is byte-identical to what was proven about. See the ledger below.',
      r: '311 theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}\nno sorry / axiom / native_decide / bv_decide' },
    secrets: { t: 'clever secrets --verify-bin', l: 'checked',
      eli5: 'The final machine code is inspected for anything that could leak a secret through timing.',
      dev: 'Reads clang\'s AArch64 output at -O1…-Os: no division, no forward branch where every input is secret, barriers and erasure present. PASS on x25519, chacha20poly1305, aes.',
      expert: 'It checks one build and is not a proof about clang. It cannot tell which register a branch tests, so forward branches in functions with public inputs are listed, not judged. Back edges rely on public loop bounds.',
      r: 'x25519   -Os  3402  3 (2/0/1)  0  77/0  120  scrub  PASS' },
    sandbox: { t: '--sandbox', l: 'checked',
      eli5: 'The operating system itself locks every door the program wasn\'t given a key to.',
      dev: 'Seatbelt (macOS) or Landlock+seccomp (Linux) policy from the capabilities reachable from main. fork/exec are always denied. Fails closed (exit 70).',
      expert: 'Computed by Backend/Sandbox.lean (capsOf) over reachable host symbols, finer than main\'s Io signature. Linux was run in a container, not on bare metal.',
      r: 'fs (Fs, Out): open_outside=EPERM create_root=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM' },
    trust: { t: 'clever trust', l: 'trusted',
      eli5: 'A plain report lists what was proven, what was checked, and what you are simply trusting.',
      dev: 'One command prints the trust report for a build: proven laws, assumed declassifications, erasure, DIT, sandbox, toolchain identities. Golden reports are part of the test suite.',
      expert: 'tests/trust/check.sh compares 61 golden trust reports, checks environment rows (size, compiler and clang identities), resolves legalization lemma names and enforces budgets on c and wasm.',
      r: '$ tests/trust/check.sh\ngolden trust reports: 61 compared' },
  };
  let cur = 'linear';
  function render() {
    const d = $('#stack-detail');
    if (!d) return;
    document.querySelectorAll('#pipe [data-n]').forEach((b) => b.classList.toggle('on', b.dataset.n === cur));
    const n = N[cur];
    d.innerHTML = '<span class="lbl ' + n.l + '">' + n.l + '</span><h3 class="h-m" style="margin:10px 0 8px">' + esc(n.t) + '</h3><p class="muted">' + esc(n[C.level] || n.dev) + '</p><pre class="term mt-m" style="font-size:11.5px;white-space:pre-wrap">' + esc(n.r) + '</pre>';
  }
  const pipe = $('#pipe');
  if (pipe) {
    pipe.addEventListener('click', (e) => { const b = e.target.closest('[data-n]'); if (b) { cur = b.dataset.n; render(); } });
    render();
  }

  // ---------- Farkas ----------
  // rows: coefficients over [len, off] and constant c, meaning  a·len + b·off + c >= 0
  const H = [
    { len: 1, off: -1, c: -2 }, // buf.len - off - 2 >= 0
    { len: 0, off: 1, c: 0 },   // off >= 0
    { len: -1, off: 1, c: 1 },  // off + 1 - buf.len >= 0  (negated goal)
  ];
  function term(k, name) { if (k === 0) return ''; const s = k > 0 ? ' + ' : ' − '; const a = Math.abs(k); return s + (a === 1 ? '' : a + '·') + name; }
  function fmt(r) {
    let s = (term(r.len, 'len') + term(r.off, 'off')).replace(/^ \+ /, '').replace(/^ − /, '−');
    if (r.c !== 0 || !s) s += (s ? (r.c > 0 ? ' + ' : ' − ') + Math.abs(r.c) : String(r.c));
    return s + ' ≥ 0';
  }
  function farkas() {
    if (!$('#fk-sum')) return;
    const lam = [1, 2, 3].map((i) => +$('#l' + i).value);
    lam.forEach((v, i) => { $('#l' + (i + 1) + 'v').textContent = v; });
    const tot = { len: 0, off: 0, c: 0 };
    H.forEach((h, i) => { tot.len += lam[i] * h.len; tot.off += lam[i] * h.off; tot.c += lam[i] * h.c; });
    const lines = H.map((h, i) => lam[i] ? '<span style="color:var(--orange-ink);font-weight:700">' + lam[i] + '×</span> (' + esc(fmt(h)) + ')' : '<span style="opacity:.35">0× (' + esc(fmt(h)) + ')</span>');
    $('#fk-sum').innerHTML = lines.join('<br>') + '<hr class="soft" style="margin:8px 0">Σ = <b>' + esc(fmt(tot)) + '</b>';
    const v = $('#fk-verdict');
    const any = lam.some((x) => x > 0);
    if (any && tot.len === 0 && tot.off === 0 && tot.c < 0) {
      v.className = 'verdict ok';
      v.innerHTML = '✓ Certificate accepted: Σ is "' + tot.c + ' ≥ 0", which is false. The negated goal is infeasible, so <code>off + 1 &lt; buf.len</code> holds and the bounds check on <code>buf[off + 1]</code> is deleted.';
      window.CleverGlass && window.CleverGlass.pulse();
    } else {
      v.className = 'verdict no';
      v.textContent = !any ? 'Pick multipliers. The checker needs every variable to cancel and a negative constant to remain.'
        : (tot.len !== 0 || tot.off !== 0) ? '✗ Rejected: variables do not cancel (len ×' + tot.len + ', off ×' + tot.off + '). The check stays.'
        : '✗ Rejected: Σ is "' + tot.c + ' ≥ 0", which is not a contradiction. The check stays.';
    }
  }
  if ($('#fk-sum')) {
    ['l1', 'l2', 'l3'].forEach((id) => $('#' + id).addEventListener('input', farkas));
    $('#fk-solve').addEventListener('click', () => { $('#l1').value = 1; $('#l2').value = 0; $('#l3').value = 1; farkas(); });
    farkas();
  }
  document.addEventListener('clever:level', render);
})();
