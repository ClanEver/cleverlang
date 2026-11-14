#!/usr/bin/env python3
"""Build, validate, time and size equivalent two-export Clever/Rust Poseidon2 kernels.

Needs the built Lean compiler, cached qp-poseidon-core 3.1.0, Rust native/wasm targets,
Clang with a Wasm linker, Node, wasm-strip, and macOS size/strip. No network is used.
"""
import argparse
import json
import os
from pathlib import Path
import re
import statistics
import subprocess

import os
import sys
from pathlib import Path

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.toml").exists())
sys.path.insert(0, str(ROOT / "tools"))

import c_harness
import clvsig



def run(args, env=None):
    return subprocess.check_output([str(a) for a in args], cwd=ROOT, text=True, env=env)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--n', type=int, default=100000)
    ap.add_argument('--samples', type=int, default=9)
    ap.add_argument('--out', type=Path, default=ROOT / 'out/lazy-field-final')
    ap.add_argument('--wasm-cc', default='/opt/homebrew/opt/llvm/bin/clang')
    opts = ap.parse_args()
    if opts.n < 1 or opts.samples < 1:
        ap.error("n and samples must be positive")
    out = opts.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    compiler = ROOT / '.lake/build/bin/clever'
    source = ROOT / 'examples/poseidon2_lazy.clv'
    manifest = ROOT / 'bench/poseidon2/rust-fixture/Cargo.toml'
    sysroot = Path(run(['rustc', '--print', 'target-libdir', '--target', 'wasm32-unknown-unknown']).strip())
    builtins = next(sysroot.glob('libcompiler_builtins-*.rlib'))
    proof = (ROOT / 'Clever/Tests/LazyFieldConstants.lean').read_text()
    def round_constants(text):
        values = []
        for name in ['INITIAL_RC', 'INTERNAL_RC', 'TERMINAL_RC']:
            start = text.index('const ' + name)
            end = text.index(']', text.index('= [', start))
            values.extend(int(n.replace('_', ''), 16)
                          for n in re.findall(r'0x[0-9A-Fa-f_]+', text[start:end]))
        return values
    expected = round_constants(source.read_text())
    proved = [int(n.replace('_', ''), 16) for n in re.findall(r'0x[0-9A-Fa-f_]+', proof)]
    if len(expected) != 118 or expected != proved:
        raise RuntimeError('Lean proof table does not match source round constants')
    if expected != round_constants((ROOT / 'examples/poseidon2.clv').read_text()):
        raise RuntimeError('Round constants differ from the canonical reference')
    run([Path.home() / '.elan/bin/lake', 'build', 'Clever.Tests.LazyFieldConstants'])
    sig = clvsig.signatures(source.read_text())['perm_chain_xor_fast']
    harness = out / 'harness.c'
    harness.write_text(c_harness.generate([sig], [], bench=True))
    # Match the source shape and export set in the canonical control.
    old = (ROOT / 'examples/poseidon2.clv').read_text()
    lazy = source.read_text()
    field = old[old.index('const P:'):old.index('// END FIELD')]
    consts = old[old.index('// BEGIN CONSTANTS'):old.index('// END CONSTANTS') + len('// END CONSTANTS')]
    # the round constants are computed by the comptime functions of poseidon2_rc.clv, a
    # file of the `examples` package (SPEC-v3 §7.3, §8.1): bring them along without the header
    rc = (ROOT / 'examples/poseidon2_rc.clv').read_text().replace('package examples\n', '', 1)
    consts = consts + '\n' + rc
    tail = lazy[lazy.index('fun reduceW('):].replace('reduceRaw(', 'reduce128(')
    tail = tail.replace('exp7Raw(addRoundConstant(', 'exp7(add(')
    canonical = out / 'canonical.clv'
    canonical.write_text(field + '\n' + consts + '\n' + tail)
    cases = []
    for name, src, flags in [
        ('clever-canonical', canonical, ['-O3', '-mllvm', '-inline-threshold=100']),
        ('clever-speed', source, ['-O3']),
        ('clever-balanced', source, ['-O3', '-mllvm', '-inline-threshold=100']),
    ]:
        dest = out / name
        dest.mkdir(exist_ok=True)
        cfile, obj = dest / 'program.c', dest / 'program.o'
        native, wasm = dest / 'native', dest / 'program.wasm'
        run([compiler, 'c', src, '-o', cfile])
        run(['clang', '-std=c11', *flags, '-c', cfile, '-o', obj])
        run(['clang', '-std=c11', '-O2', '-w', '-Wl,-dead_strip', harness, obj, '-o', native])
        run([opts.wasm_cc, '--target=wasm32', *flags, '-ffreestanding', '-nostdlib',
             '-Wl,--no-entry', '-Wl,--export=perm_chain_xor_fast', '-Wl,--export=perm_chain_out_fast',
             cfile, builtins, '-o', wasm])
        cases.append(dict(name=name, native=str(native), wasm=str(wasm), flags=flags))
    # Test general word arithmetic separately; these extra exports are not shipped/sized.
    fields_src = out / 'field-tests.clv'
    fields_src.write_text(lazy + '''
export fun field_add(a: U64, b: U64): U64 = canon(addRaw(a,b))
export fun field_round(a: U64, b: U64): U64 = canon(addRoundConstant(a,b))
export fun field_mul(a: U64, b: U64): U64 = canon(mulRaw(a,b))
export fun field_reduce(lo: U64, hi: U64): U64 = canon(reduceRaw(lo,hi))
''')
    fields_c, fields_wasm = out / 'field-tests.c', out / 'field-tests.wasm'
    run([compiler, 'c', fields_src, '-o', fields_c])
    run([opts.wasm_cc, '--target=wasm32', '-O3', '-ffreestanding', '-nostdlib',
         '-Wl,--no-entry', *[f'-Wl,--export={name}' for name in
                            ['field_add', 'field_round', 'field_mul', 'field_reduce']],
         fields_c, builtins, '-o', fields_wasm])
    print(run(['node', ROOT / 'bench/poseidon2/check_lazy_field.mjs', fields_wasm]).strip(), flush=True)
    # rust-balanced gives Rust the same LLVM inlining threshold as clever-balanced, so a
    # per-target tuning advantage is not attributed to the language. Clever's emitted kernel
    # functions carry no inline hint, while Rust's `#[inline]` functions are governed by
    # -inlinehint-threshold (alone, -inline-threshold=100 leaves Rust's output unchanged).
    for name, features, rustflags in [
        ('rust-standard', [], None),
        ('rust-minimal', ['--features', 'minimal-runtime'], None),
        ('rust-balanced', [], '-C llvm-args=-inline-threshold=100 -C llvm-args=-inlinehint-threshold=100'),
    ]:
        dest = out / name
        dest.mkdir(exist_ok=True)
        target = dest / 'target'
        cargo = ['cargo', 'build', '--offline', '--release', '--lib', '--manifest-path', manifest,
                 '--target-dir', target, *features]
        env = dict(os.environ)
        env.pop('RUSTFLAGS', None)
        if rustflags:
            env['RUSTFLAGS'] = rustflags
        run([*cargo, '--target', 'wasm32-unknown-unknown'], env)
        run(cargo, env)
        native = dest / 'native'
        run(['clang', '-std=c11', '-O2', '-w', '-Wl,-dead_strip', harness,
             target / 'release/libposeidon_wasm_comparison.a', '-o', native])
        cases.append(dict(name=name, native=str(native), rustflags=rustflags, wasm=str(
            target / 'wasm32-unknown-unknown/release/poseidon_wasm_comparison.wasm')))
    for c in cases:
        native = Path(c['native'])
        wasm = Path(c['wasm'])
        c['native_unstripped_bytes'] = native.stat().st_size
        c['wasm_unstripped_bytes'] = wasm.stat().st_size
        stripped_native = native.with_name('native.stripped')
        stripped_wasm = native.with_name('program.stripped.wasm')
        run(['strip', '-S', '-x', '-o', stripped_native, native])
        run(['wasm-strip', wasm, '-o', stripped_wasm])
        c['native'] = str(stripped_native)
        c['wasm'] = str(stripped_wasm)
        c['native_bytes'] = stripped_native.stat().st_size
        c['wasm_bytes'] = stripped_wasm.stat().st_size
        info = run(['size', '-m', stripped_native])
        c['native_text_bytes'] = int(re.search(r'Section __text: (\d+)', info)[1])
        c['native_ms'] = []
    # Compare full lanes in the Wasm harness, then time alternating warmed cases.
    spec = out / 'wasm-spec.json'
    spec.write_text(json.dumps(dict(n=opts.n, samples=opts.samples,
        cases=[dict(name=c['name'], file=c['wasm']) for c in cases])))
    wasm_times = json.loads(run(['node', ROOT / 'bench/compiler/bench_kernel_wasm.mjs', spec]))
    for c in cases:
        timing = next(t for t in wasm_times if t['name'] == c['name'])
        c['wasm_ms'] = timing['ms']
        c['wasm_ns'] = timing['median_ns']
    want = None
    for k in range(opts.samples):
        for c in (cases if k % 2 == 0 else list(reversed(cases))):
            text = run([c['native'], '1', 'perm_chain_xor_fast', opts.n])
            value = re.search(r'^R (\d+)$', text, re.M)[1]
            if want is None:
                want = value
            if value != want:
                raise RuntimeError(f"{c['name']}: native output disagrees")
            c['native_ms'].append(float(re.search(r'^TIME ([\d.]+)$', text, re.M)[1]))
        print(f'Native sample {k + 1}/{opts.samples}: outputs agree', flush=True)
    for c in cases:
        # Record artifact paths relative to the checkout, not to this machine.
        for key in ('native', 'wasm'):
            c[key] = str(Path(c[key]).relative_to(ROOT)) if Path(c[key]).is_relative_to(ROOT) else c[key]
        c['native_ns'] = statistics.median(c['native_ms']) * 1e6 / opts.n
        print(f"{c['name']:20} native {c['native_ns']:7.1f} ns / {c['native_bytes']:7} bytes; "
              f"Wasm {c['wasm_ns']:7.1f} ns / {c['wasm_bytes']:6} bytes", flush=True)
    (out / 'results.json').write_text(json.dumps(dict(n=opts.n, samples=opts.samples,
        xor=want, compiler=run(['clang', '--version']).splitlines()[0],
        wasm_compiler=run([opts.wasm_cc, '--version']).splitlines()[0],
        node=run(['node', '--version']).strip(),
        rustc=run(['rustc', '--version']).strip(), cases=cases), indent=2) + '\n')


if __name__ == '__main__':
    main()
