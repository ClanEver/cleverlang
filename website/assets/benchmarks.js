/* benchmarks.html: data (verbatim from the receipt files named in each `src`) + explorer.
   Every row is a median the receipt reports; `better` says which direction wins. */
(function () {
  'use strict';
  const D = [
    {
      id: 'redis', name: 'clever-redis vs Redis', unit: 'requests/s', better: 'higher', base: 'Redis 7.4.2',
      views: {
        'Pipelined (-c 50 -P 16)': [
          ['PING_INLINE', 2339181, 2298850], ['PING_MBULK', 2136752, 2134472], ['SET', 2079002, 1790510], ['GET', 2212390, 2089864],
          ['INCR', 2004008, 2002002], ['LPUSH', 1945525, 1743679], ['RPUSH', 1829826, 1949318], ['LPOP', 2125398, 1703578],
          ['RPOP', 2051282, 1902950], ['SADD', 2040816, 1899335], ['HSET', 2047083, 1700680], ['MSET (10 keys)', 1244555, 798722],
        ],
        'Unpipelined (-c 50)': [
          ['SET', 145985, 138792], ['GET', 150038, 167504], ['INCR', 154083, 163265], ['LPUSH', 163800, 167785], ['RPUSH', 163399, 157853],
          ['LPOP', 171527, 135685], ['RPOP', 171380, 150376], ['SADD', 165700, 142450], ['HSET', 158730, 139373], ['MSET (10 keys)', 154679, 158604],
        ],
        'Pipelined vs Valkey 9.1.3': [
          ['PING_INLINE', 2339181, 2010050], ['PING_MBULK', 2136752, 2197802], ['SET', 2079002, 1620746], ['GET', 2212390, 1863933],
          ['INCR', 2004008, 2042901], ['LPUSH', 1945525, 1765225], ['RPUSH', 1829826, 1705030], ['LPOP', 2125398, 1472754],
          ['RPOP', 2051282, 1320132], ['SADD', 2040816, 1495886], ['HSET', 2047083, 1557632], ['MSET (10 keys)', 1244555, 519481],
        ],
      },
      baseFor: { 'Pipelined vs Valkey 9.1.3': 'Valkey 9.1.3' },
      method: 'Apple M5 Max (18 cores, 48 GiB, macOS 27.3). Redis 7.4.2 built from the tarball (MALLOC=libc); valkey-benchmark 9.1.3 as the client; -n 200000 -c 50 and -n 2000000 -c 50 -P 16; 3 interleaved rounds, medians; loopback, no persistence; load average 11.85 at start.',
      caveat: 'Peak RSS is about 12× Redis (310.6 vs 25.5 MiB): list elements are separate heap blocks. An earlier run at load 24 measured 0.48–0.84× pipelined (disclosed in the receipt). Single-threaded; no replication, cluster, Lua, streams, WATCH or blocking commands.',
      src: 'clever-redis/CLEVER_REDIS_READY.md',
    },
    {
      id: 'sqlite', name: 'clever-sqlite vs sqlite3', unit: 'ms (wall, process included)', better: 'lower', base: 'sqlite3 3.54.0',
      views: {
        'All workloads': [
          ['10,000 PK lookups (50k rows)', 35.8, 78.6], ['10,000 secondary-index lookups', 53.1, 83.8], ['bulk INSERT 10k rows, 2 indexes', 105.1, 28.6],
          ['bulk INSERT 50k rows, 2 indexes', 383.0, 92.3], ['5 × scan + aggregates + GROUP BY', 158.2, 63.5], ['20 × INNER JOIN + ORDER BY + LIMIT', 923.0, 120.0],
          ['cold open + integrity_check', 104.8, 24.6],
        ],
      },
      method: 'Apple M5 Max, macOS; bench/shootout.sh 5: 5 interleaved rounds, median wall time, CLI vs CLI (clever-sqlite binary vs /usr/bin/sqlite3 3.54.0), process start-up included in both.',
      caveat: 'Faster only on point and index lookups, partly because the sqlite3 shell does more per statement. 2.5–7.7× slower on inserts, scans, GROUP BY, joins and integrity checks. Binary 944,600 B vs 6,534,432 B (universal shell).',
      src: 'clever-sqlite/CLEVER_SQLITE_READY.md (M5)',
    },
    {
      id: 'llm', name: 'clever-llm vs llama.cpp (CUDA)', unit: 'tokens/s decode', better: 'higher', base: 'llama.cpp 8d60873',
      views: {
        'Plain decode (tg128)': [['Qwen3.5-4B Q4_K_M', 323.2, 284.32], ['Qwen3.8-27B Q4_K_M', 67.68, 64.99], ['Qwen3.8-27B Q4_0 (unsloth)', 79.12, 77.56]],
        'Speculative, best K vs best K': [['code', 173.5, 177.3], ['prose', 117.5, 126.6], ['chat', 138.7, 136.4]],
      },
      method: 'NVIDIA RTX PRO 6000 Blackwell Server Edition (sm_120), driver 580.82.07, CUDA 13.0, Google Colab. llama.cpp 8d60873: llama-bench -ngl 99 -fa on -p 0 -n 128 -r 5. Engine compiled by clever cuda with CLEVER_TV=strict: 127 decode steps replayed as one CUDA graph, mean of 3 runs. One session.',
      caveat: 'Decode only, batch 1, greedy, 512-position context, no flash attention. Prefill is not compared (the engine has none). Speculative decoding loses best-vs-best on code (97.9%) and prose (92.8%); with 5 drafts llama.cpp reaches 191.7 tok/s on code.',
      src: 'clever-llm/BENCHMARKS.md · README.md',
    },
    {
      id: 'zk', name: 'clever-zkvm-v3 / @zk_chip vs SP1', unit: 'prove ms', better: 'lower', base: 'SP1 v6.10.0', log: true,
      views: {
        'fib, 100-bit proven UDR': [
          ['@zk_chip KB31 FRI v5 · field-native fib(524,287)', 257.2, 16377.5], ['@zk_chip KB31 WHIR v5 · field-native fib(524,287)', 266.5, 16377.5],
          ['@zk_chip Goldilocks v5 · field-native fib(524,287)', 702.3, 16377.5], ['RV32IM CLCH-KB31 FRI v5 · fib(500,000)', 9604.2, 16377.5],
          ['RV32IM CLCH-KB31 WHIR v5 · fib(500,000)', 9580.6, 16377.5],
        ],
      },
      method: 'Apple M5 Max (6P+12E, 48 GiB), CPU only, clang -O3 -mcpu=native; serialized under clever-benchd --max-load 5.0; median of 3 rotated rounds. SP1 v6.10.0 core (100b UDR) proving RV32IM fib(500,000), 2,504,722 cycles. Generated mechanically from bench/results JSONL.',
      caveat: 'The first three rows are a different workload from SP1: Fibonacci mod KoalaBear as a field-native chip (0 RISC-V cycles). The like-for-like RISC-V rows are 1.71×. No recursion, CPU only, SP1 GPU/compressed provers not compared; proofs are unblinded (not zero-knowledge).',
      src: 'clever-zkvm-v3/BENCHMARKS_V3_KB31.md',
    },
    {
      id: 'cleverc', name: 'cleverc vs the Lean-hosted clever', unit: 'seconds, .clvr → C', better: 'lower', base: 'Lean clever', log: true,
      views: {
        '.clvr → C': [['cleverc itself (17,115 lines)', 0.0691, 8.8097], ['clever-sqlite', 0.167, 13.948], ['clever-sat (4,084 lines)', 0.0312, 1.5925], ['clever-redis (5,033 lines)', 0.141, 6.222], ['clever-json (4,299 lines)', 0.0685, 0.8754]],
        'Native executable (incl. clang)': [['cleverc, cold', 0.8516, 19.2824], ['cleverc, 1-line edit', 0.4068, 22.1495], ['clever-sat, cold', 0.7867, 3.5929], ['clever-sqlite, cold', 2.367, 6.059], ['clever-redis, cold', 1.662, 3.463], ['clever-redis, 1-line edit', 0.950, 1.818]],
      },
      method: 'Apple M5 Max, 18 cores, best of 3 wall clock (scripts/bench.sh, bench_apps.sh). Load average 15/19/21 for cleverc itself; the application rows ran at load 67–120.',
      caveat: 'Native-executable speedups are small (1.9–22.6×) because clang dominates. cleverc is a front end + C emitter with partial checking (318 of 644 negative cases rejected), so this is not a like-for-like compiler comparison.',
      src: 'cleverc/receipts/bench.txt · app_redis.txt · app_sqlite.txt',
    },
    {
      id: 'build', name: 'buildsys-v2 vs the pre-build-system compiler', unit: 'seconds', better: 'lower', base: 'before', log: true,
      views: {
        'clever-browser & zeclever': [['clever-browser 1-line edit --dev', 2.45, 62.77], ['clever-browser cold --dev (load ~50)', 20.1, 82.07], ['clever-browser no-op --dev', 0.21, 69.19], ['zeclever cold --dev (vs v1)', 43.6, 140.9]],
      },
      baseFor: {},
      method: 'v1 and v2 measured side by side, interleaved, on temporary copies of the projects; Apple M5 Max shared machine (load 12–51). Emitted C is byte-identical to v1 on both projects.',
      caveat: 'Plan targets (< 1.5 s browser edit, < 2.0 s zeclever edit) were not met: zeclever 1-line edits take 8.8–19.7 s (v1: 93–148 s). The zeclever cold row compares against v1, not the original compiler.',
      src: 'cleverlang/BUILD_SYSTEM_READY.md',
    },
  ];

  const $ = (s) => document.querySelector(s);
  const esc = window.Clever.esc;
  let cur = D[0], view = Object.keys(D[0].views)[0], asTable = false;
  const fmt = (v) => v >= 100000 ? (v / 1e6).toFixed(2) + 'M' : v >= 1000 ? v.toLocaleString('en-US', { maximumFractionDigits: 1 }) : v >= 10 ? v.toFixed(1) : v >= 1 ? v.toFixed(2) : v.toFixed(3);

  function ratio(c, b) { return cur.better === 'higher' ? c / b : b / c; }
  function render() {
    $('#bx-tabs').innerHTML = D.map((d) => '<button type="button" role="tab" aria-selected="' + (d === cur) + '" data-id="' + d.id + '">' + esc(d.name.split(' vs ')[0]) + '</button>').join('');
    const views = Object.keys(cur.views);
    $('#bx-views').innerHTML = views.length > 1 ? views.map((v) => '<button type="button" class="' + (v === view ? 'on' : '') + '" data-v="' + esc(v) + '">' + esc(v) + '</button>').join('') : '';
    $('#bx-views').style.display = views.length > 1 ? '' : 'none';
    const base = (cur.baseFor && cur.baseFor[view]) || cur.base;
    $('#bx-title').textContent = cur.name.replace(cur.base, base);
    $('#bx-unit').textContent = cur.unit + ' · ' + (cur.better === 'higher' ? 'higher is better' : 'lower is better') + (cur.log ? ' · log scale' : '');
    $('#bx-legend').innerHTML = '<span class="lg"><i style="background:var(--orange)"></i>Clever</span><span class="lg"><i style="background:#55555f"></i>' + esc(base) + '</span>';
    const rows = cur.views[view];
    const max = Math.max(...rows.flatMap((r) => [r[1], r[2]]));
    const min = Math.min(...rows.flatMap((r) => [r[1], r[2]]));
    const lo = Math.log10(min) - 0.3, hi = Math.log10(max);
    const w = (v) => cur.log ? Math.max(2, ((Math.log10(v) - lo) / (hi - lo)) * 100) : Math.max(1.5, (v / max) * 100);
    const ratios = rows.map((r) => ratio(r[1], r[2]));
    $('#bx-summary').innerHTML = '<b>' + Math.min(...ratios).toFixed(2) + '–' + Math.max(...ratios).toFixed(2) + '×</b> Clever relative to ' + esc(base) + ' · wins ' + ratios.filter((x) => x > 1.005).length + ', losses ' + ratios.filter((x) => x < 0.995).length + ', ties ' + ratios.filter((x) => x >= 0.995 && x <= 1.005).length;
    if (asTable) {
      $('#bx-chart').innerHTML = '<div class="tbl-wrap"><table class="tbl"><thead><tr><th>workload</th><th>Clever</th><th>' + esc(base) + '</th><th>Clever advantage</th></tr></thead><tbody>' +
        rows.map((r, i) => '<tr><td>' + esc(r[0]) + '</td><td class="num">' + r[1].toLocaleString('en-US') + '</td><td class="num">' + r[2].toLocaleString('en-US') + '</td><td class="num ' + (ratios[i] >= 1 ? 'y' : 'n') + '">' + ratios[i].toFixed(2) + '×</td></tr>').join('') + '</tbody></table></div>';
    } else {
      $('#bx-chart').innerHTML = rows.map((r, i) => {
        const x = ratios[i];
        const cls = x > 1.005 ? 'win' : x < 0.995 ? 'loss' : 'tie';
        return '<div class="br" tabindex="0" data-tip="' + esc(r[0] + ': Clever ' + r[1].toLocaleString('en-US') + ', ' + base + ' ' + r[2].toLocaleString('en-US') + ' ' + cur.unit + ' → ' + x.toFixed(2) + '×') + '">' +
          '<div class="br-l">' + esc(r[0]) + '</div>' +
          '<div class="br-bars"><div class="bar c" style="width:' + w(r[1]).toFixed(1) + '%"></div><span class="bv">' + fmt(r[1]) + '</span><div class="bar b" style="width:' + w(r[2]).toFixed(1) + '%"></div><span class="bv m">' + fmt(r[2]) + '</span></div>' +
          '<div class="br-r ' + cls + '">' + (cls === 'win' ? '▲ ' : cls === 'loss' ? '▼ ' : '= ') + x.toFixed(2) + '×</div></div>';
      }).join('');
    }
    $('#bx-method').textContent = cur.method;
    $('#bx-caveat').textContent = cur.caveat;
    $('#bx-src').textContent = cur.src;
  }
  if (!$('#bx-chart')) return;
  $('#bx-tabs').addEventListener('click', (e) => { const b = e.target.closest('[data-id]'); if (!b) return; cur = D.find((d) => d.id === b.dataset.id); view = Object.keys(cur.views)[0]; render(); history.replaceState(null, '', '#' + cur.id); });
  $('#bx-views').addEventListener('click', (e) => { const b = e.target.closest('[data-v]'); if (b) { view = b.dataset.v; render(); } });
  $('#bx-table').addEventListener('click', (e) => { asTable = !asTable; e.currentTarget.textContent = asTable ? 'Chart view' : 'Table view'; render(); });
  // tooltip
  const tip = $('#bx-tip');
  const showTip = (el, x, y) => { tip.textContent = el.dataset.tip; tip.style.opacity = '1'; tip.style.left = Math.min(x + 14, window.innerWidth - tip.offsetWidth - 12) + 'px'; tip.style.top = (y + 14) + 'px'; };
  $('#bx-chart').addEventListener('pointermove', (e) => { const el = e.target.closest('[data-tip]'); if (el) showTip(el, e.clientX, e.clientY); else tip.style.opacity = '0'; });
  $('#bx-chart').addEventListener('pointerleave', () => { tip.style.opacity = '0'; });
  $('#bx-chart').addEventListener('focusin', (e) => { const el = e.target.closest('[data-tip]'); if (el) { const r = el.getBoundingClientRect(); showTip(el, r.left + 40, r.top + 10); } });
  $('#bx-chart').addEventListener('focusout', () => { tip.style.opacity = '0'; });
  const h = location.hash.slice(1);
  if (D.some((d) => d.id === h)) { cur = D.find((d) => d.id === h); view = Object.keys(cur.views)[0]; }
  render();
})();
