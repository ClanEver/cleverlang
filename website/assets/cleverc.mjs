// cleverc.wasm host: the self-hosted CleverLang compiler running as WebAssembly, no server.
// Works in browsers and in Node (tests/playground.test.mjs). The module imports exactly two
// functions (env.host_write, env.host_exit) and exports an in-memory file system:
// w_alloc, w_arg, w_fs_put, w_fs_get, w_fs_len, w_main, memory.
// Every compile gets a fresh instance (fresh heap, fresh argv), from one compiled Module.

class Exit extends Error { constructor(code) { super('exit ' + code); this.code = code; } }

const enc = new TextEncoder();
const dec = new TextDecoder();

export class CleverC {
  constructor(module, bytes) { this.module = module; this.bytes = bytes; }

  /** source: a URL (fetched, streaming-compiled when served as application/wasm),
   *  an ArrayBuffer, or a Uint8Array. */
  static async load(source) {
    const t0 = now();
    let module, bytes = 0;
    if (typeof source === 'string' || source instanceof URL) {
      const res = await fetch(source);
      if (!res.ok) throw new Error(`cannot fetch ${source}: HTTP ${res.status}`);
      const len = +res.headers.get('content-length') || 0;
      const ct = res.headers.get('content-type') || '';
      if (WebAssembly.compileStreaming && ct.includes('application/wasm')) {
        module = await WebAssembly.compileStreaming(res);
        bytes = len;
      } else {
        const buf = await res.arrayBuffer();
        bytes = buf.byteLength;
        module = await WebAssembly.compile(buf);
      }
    } else {
      bytes = source.byteLength;
      module = await WebAssembly.compile(source);
    }
    const c = new CleverC(module, bytes);
    c.loadMs = now() - t0;
    return c;
  }

  /** Run cleverc once.
   *  files: { "path": "text" | Uint8Array }, args: e.g. ["c", "main.clvr", "-o", "main.c"],
   *  outputs: paths to read back after a successful run. */
  async run(files, args, outputs = []) {
    let mem = null;
    const out = { 1: [], 2: [] };
    const imports = {
      env: {
        host_write: (fd, p, n) => { out[fd === 2 ? 2 : 1].push(new Uint8Array(mem.buffer, p, n).slice()); },
        host_exit: (code) => { throw new Exit(code); },
      },
    };
    const inst = await WebAssembly.instantiate(this.module, imports);
    const x = inst.exports;
    mem = x.memory;
    const put = (b) => { const p = x.w_alloc(b.length); new Uint8Array(mem.buffer, p, b.length).set(b); return p; };
    for (const [path, content] of Object.entries(files)) {
      const pb = enc.encode(path);
      const db = typeof content === 'string' ? enc.encode(content) : content;
      x.w_fs_put(put(pb), pb.length, put(db), db.length);
    }
    for (const a of args) { const ab = enc.encode(a); x.w_arg(put(ab), ab.length); }
    let code = 0, crashed = null;
    const t0 = now();
    try { code = x.w_main(); }
    catch (e) {
      if (e instanceof Exit) code = e.code;
      else { crashed = e; code = 101; }
    }
    const ms = now() - t0;
    const result = { code, ms, stdout: join(out[1]), stderr: join(out[2]), files: {}, crashed: crashed ? String(crashed.message || crashed) : null };
    if (code === 0) {
      for (const f of outputs) {
        const pb = enc.encode(f);
        const n = x.w_fs_len(put(pb), pb.length);
        if (n > 0) {
          const p = x.w_fs_get(put(pb), pb.length);
          result.files[f] = dec.decode(new Uint8Array(mem.buffer, p, n));
        }
      }
    }
    result.heapBytes = mem.buffer.byteLength;
    return result;
  }

  /** Compile one .clvr source. mode: "auto" | "c" | "lib" | "check". */
  async compile(source, { mode = 'auto', name = 'main.clvr' } = {}) {
    const m = mode === 'auto' ? (/\bfun\s+main\s*\(/.test(source) ? 'c' : 'lib') : mode;
    const base = name.replace(/\.clvr$/, '');
    const args = m === 'check' ? ['check', name] : [m, name, '-o', base + '.c'];
    const outs = m === 'check' ? [] : [base + '.c', base + '.h', 'clv_prelude.h', 'clv_rt.c'];
    const r = await this.run({ [name]: source }, args, outs);
    r.mode = m;
    r.c = r.files[base + '.c'] || '';
    r.header = r.files[base + '.h'] || '';
    r.diagnostics = parseDiagnostics(r.stderr + (r.code !== 0 ? r.stdout : ''), name);
    r.stats = r.c ? cStats(r.c) : null;
    return r;
  }
}

/** "file:line:col: message" lines -> [{line, col, message}] */
export function parseDiagnostics(text, name) {
  const out = [];
  for (const line of text.split('\n')) {
    const m = /^([^:\s]+):(\d+):(\d+):\s*(.*)$/.exec(line.trim());
    if (m && (!name || m[1] === name)) out.push({ line: +m[2], col: +m[3], message: m[4] });
    else if (line.trim()) out.push({ line: 0, col: 0, message: line.trim() });
  }
  return out;
}

/** Facts about the emitted C: functions, and the runtime-checked operations cleverc emitted
 *  (checked add/sub/mul/div/shift helpers, bounds-checked loads, contract checks). These are
 *  the paranoid check sites before clang and before the full compiler's facts/linear passes. */
export function cStats(c) {
  const a = c.indexOf('/* ---- function bodies ---- */');
  const b = c.indexOf('/* ---- exports ---- */');
  const body = a >= 0 ? c.slice(a, b > a ? b : undefined) : c;
  const kinds = {
    overflow: /\bclv_(?:add|sub|mul|neg|cv[us])_\w+\(/g,
    'div/rem': /\bclv_(?:div|rem)_\w+\(/g,
    shift: /\bclv_(?:shl|shr)_\w+\(|\bclv_shamt_s\(/g,
    bounds: /\bCLV_AT\(|\bclv_chk\(|\bclv_achk\(|\bclv_at\(/g,
    contract: /clv_trap\(CLV_T_CONTRACT\)/g,
  };
  const checks = {};
  let total = 0;
  for (const [k, re] of Object.entries(kinds)) { const n = (body.match(re) || []).length; checks[k] = n; total += n; }
  const fns = [...body.matchAll(/^[A-Za-z_][\w \*]*?\bclv_f\d+_([A-Za-z_]\w*)\([^;]*\)\s*\{/gm)].map((m) => m[1]);
  return { lines: c.split('\n').length, bytes: c.length, functions: fns, checks, totalChecks: total };
}

function join(chunks) {
  let n = 0; for (const c of chunks) n += c.length;
  const all = new Uint8Array(n); let o = 0;
  for (const c of chunks) { all.set(c, o); o += c.length; }
  return dec.decode(all);
}
function now() { return (typeof performance !== 'undefined' ? performance : Date).now(); }
