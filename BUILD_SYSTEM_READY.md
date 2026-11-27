# CleverLang fast incremental build system — `feat/fast-build-system`

Status: **ready**. All deliverables implemented, the existing suites and the new
`tests/buildsys/run.sh` pass, `lake build clever` exits 0 with no proof changed, and the
before/after numbers below were measured on this machine (Apple M5 Max, 18 cores), on
temporary copies of `clever-browser` and `zeclever-node` (the originals were never edited).

__BENCH__

## What it is

```
clever build [DIR] [-o OUT] [--target c|exe|wasm|wasm-c] [--dev|--release|--asan|--freestanding]
             [--jobs N] [--package NAME] [--all] [--no-lock] [--no-cache] [--single-tu] [--tests]
clever test-pkg [DIR]                    # = clever build --tests: build every [[test]], run them in parallel
clever lock [DIR] [--accept] [--package NAME]     # workspaces: every member
clever fetch [DIR] [--package NAME]
clever c F --exe -o P [--split-units] [--cache] [--no-cache] [--jobs N] [--dev|--release|--asan]
```

Unchanged: `clever build [DIR] [-o OUT] [--target c|wasm-c]` of a package with no `[[bin]]`
and no profile flag writes `OUT/<name>.c` exactly as before (and `tests/packages/run.sh`
passes unmodified); `clever c F --exe -o P` without the new flags is the old single-unit
`-O2` build.

### Pipeline (`Clever/Pkg/Build.lean`)

```
source ──► L1 whole-build key ──hit──► copy artifact (no front end, no cc)            ~20 ms
   │ miss
   ▼
front end (parse, resolve, elab, checks)  ─►  Lower
   ▼
L2 Flow cache: per function, key = Merkle hash over call-graph SCCs of
   (function encoding with locally numbered sites, its param analyses)
   + options + compiler hash                ──hit──► replay (sites rebuilt from derivations)
   │ misses → Optimize.optimizeFunc in PARALLEL (Lean tasks, one per function, each against
   │          the module's own site table), then placed in module order by replaying entries
   ▼
Sched + Legalize + TailCall  ─►  emitCSplitWith: shared.h + data.c + rt.c + N units + io_main.c
   ▼
L3 object cache: key = (unit text, shared.h, cc identity, flags)  ──hit──► reuse .o
   │ miss → cc -c in parallel (--jobs N, default = CPU count)
   ▼
link (ThinLTO in --release)  ─►  out;  L1 entry written
```

Caches live in `$CLEVER_BUILD_CACHE`, else `$CLEVER_CACHE/build`, else `~/.clever/build`
(`~/.clever/store` stays the store of fetched packages): `out/` (L1), `flow/` (L2), `obj/` (L3),
`lockok/` (lock and capability-budget checks that passed), `tc/` (compiler / C compiler
identities, remembered per path+size+mtime), `work/` (unit sources of the last build).
Every entry is written to a temporary name and renamed into place; `--no-cache` neither
reads nor writes any of them.

### Keys and soundness

* **L1** = hash(compiler binary hash, C compiler identity, profile and flags, target/kind,
  split settings, optimizer options, proofs used, every linked C file's content, the lock
  and manifest context, the combined source of every package file of the build).
* **L2** (`Clever/Flow/Cache.lean`): `Optimize.optimizeFunc` reads the function, every
  function it can inline or ask about (its call-graph cone), the module-wide parameter
  analyses of those, the trap sites they reference, the imports and limits, the options and
  the compiler. The key hashes exactly those: each function's *self* encoding
  (`Clever/Flow/Serial.lean`, sites numbered locally, each site's reason and inlining chain,
  its `paramSets`/`paramUse` bits), combined bottom-up over the strongly connected
  components of the call graph (Tarjan), prefixed by the compiler hash, the options text
  (`tv`, `opt-off`, seed, inline caps, `sched`, ...), `wasm`, limits and imports. Positions
  are *not* in the key: an entry stores each trap site the optimizer appended as a
  *derivation* ("site k of function G with callee C appended to its inlining chain", which is
  all `cloneSites` ever does), and replay rebuilds them from the current module's sites —
  so a line-shifting edit elsewhere still hits, with the current positions.
  Before an entry is written it is decoded against the same state and compared (`BEq`) with
  what `optimizeFunc` returned; entries that do not reproduce it exactly are never written.
  Functions whose optimization logged an internal error are never cached, and a strict-TV
  rejection fails the build before anything is stored.
* **Parallel optimizer.** The same entries make cold builds parallel: every function without a
  hit is optimized concurrently against the module's original site table (the only sites its
  inputs can reference), and the results are placed in module order by replaying their
  entries, exactly like hits; a result without a reproducing entry is optimized again in
  order, as `optimizeFull` does. `CLEVER_FLOW_SEQUENTIAL=1` forces the sequential order:
  on `clever-browser` both write byte-identical C (88 files compared).
* **L3** = hash(unit text, `shared.h`, C compiler identity, flags).

Verified: a cached build and a `--no-cache` build write byte-identical C units
(`tests/buildsys/run.sh` §5, and on `clever-browser` below), also after a one-function edit
and after an edit that shifts every line below it.

### Content-stable split C (`Backend.C.emitCSplitWith`)

* non-exported functions are `clv_u_<hash8(name)>_<name>` (hidden visibility), data segments
  `clv_d_<hash8(bytes, align, name)>_<name>` in `data.c`: no positional index, so adding or
  removing a function changes no other symbol;
* functions are grouped by source package (`pkg::…` → `pkg_<pkg>`, root package → `main`,
  compiler-made `clv$…` → `rt_fns`), large groups sharded into `2^k` buckets by a hash of the
  function name (`maxFnsPerUnit` = 32), so a new function moves no other function; a function
  of more than 1500 Flow instructions (`giantInsts`: `jsExec`, `renderPage`, ...) gets a unit
  of its own, so it compiles in parallel with everything else and an edit beside it never
  recompiles it (under ASan such a unit alone took 15–26 s);
* each unit declares only what it uses (callee prototypes, data `extern`s, imports,
  multi-result structs, primitives, vector types, `@hw` includes); always-inlined functions
  (vector signatures, `@inline(always)`, small `@hw` wrappers) are copied into the units that
  call them;
* `shared.h` holds only module-wide preludes (base helpers, stack-check prelude with the
  reserve as an `extern const`, task-runtime declarations, heap entry points), so it almost
  never changes; `rt.c` holds the one heap (`clever_heap.h`, behind hidden `clv_halloc` /
  `clv_hfree` / `clv_hrealloc`); `io_main.c` the capabilities' C host and `main`;
  `clever_rt.c` is added for `par for` and the task executor.

Not split (automatic fallback to one unit): wasm32, `--trap=return`, `--heap=host`,
`--count-checks`, `-g`.

### Profiles (declarative, built in)

| profile | C flags | also |
|---|---|---|
| `dev` (default for executables) | `-O1` | parallel split units, all caches |
| `release` | `-O3 -flto=thin` (clang) | translation validator `strict`; `require-noabort` if set |
| `asan` | `-O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all` | split units: no single-TU ASan blowup |
| `freestanding` | `-O2 -ffreestanding -fno-builtin`, `ld -r -nostdlib` | 0 traps (`checkFreestandingBuild`), 0 undefined symbols (`nm -u`) |

`[profile.NAME]` may set only `opt-level`, `lto`, `debug`, `tv`, `require-noabort`: no raw
flags, no scripts. `clever c --exe --split-units` without a profile flag keeps the old `-O2`.

### Manifest (`Clever/Pkg/Manifest.lean`), all backwards compatible

```toml
[workspace]
members = ["packages/wire", "packages/crypto", "packages/node"]

[deps]
json = { path = "../clever-json", caps = [] }
http = { path = "../clever-http", caps = ["Net"] }

[override]
crypto = { path = "../crypto-v2", hash = "sha256:…" }

[[bin]]
name = "myapp"
entry = "src/main.clvr"

[[test]]
name = "unit"
entry = "tests/unit.clvr"

[profile.release]
opt-level = 2
```

### Capability budgets

`caps = [..]` on a dependency is enforced by `clever build` (also with `--no-lock`) and
`clever lock` from the checked Core (`Lock.capUses`). Capabilities cannot be constructed,
only passed down from `main`, so a package uses class `C` exactly when one of its own
functions takes `C` (or `Io`); `extern` and `unsafe` are checked over the dependency's whole
closure (except `std`). Example diagnostic:

```
capability budget: dependency `jsonish` of package `app` is declared with caps = [] in caps/app/clever.toml,
but it uses capability `Fs` (`jsonish::sneaky` takes it); add "Fs" to its caps if that is intended
```

### Deterministic dependency conflict resolution (`Pkg.Load.collect`, `Pkg.Resolve`)

1. **Content-hash identity** — two paths with the same content hash are one package.
2. **`[override]`** (root manifest) — every reference to the package, at any depth, uses the
   overriding one (its `hash` checked); the lock then records what every caller uses of it.
3. **Isolation** — a different version gets the name `name__<hash8>`: its own symbols, and
   the packages that asked for it import it under the name they wrote
   (`deps=name=name__<hash8>` in the combined source). If a requesting package exposes that
   version's types in its public API, the build fails:

```
dependency conflict: package `shape` is required at 2 different content hashes:
  sha256:be06c9c4… at conflict/public/shape1, required by `pa`
  sha256:123383be… at conflict/public/shape2, required by `pb`
`pa` exposes `shape`'s type `Point` in its public API (`makeA`), so the versions cannot be isolated.
Unify them with an override in the root clever.toml (paths relative to it):
[override]
shape = { path = "../shape1", hash = "sha256:be06c9c4…" }
```

`std`, and packages that declare an `extern` (a link symbol shared by every version), are
never isolated: their conflicts fail at once with the same `[override]` hint. No feature
flags exist, so there is no feature unification.

### Front-end speedups (semantics unchanged)

The remaining non-cacheable work is the front end. Two linear scans were made indexed:
`Elab.findDecl?` (a `List.find?` over every declaration, per lookup) now reads a first-match
`HashMap` built once, and `Pkg.Tables.lookup` filters only the declarations with the name
looked up. On `clever-browser`: elaboration 7.3 s → 3.2 s. All 40 object files of the
browser stayed cache hits across the change: the emitted C is byte-identical. (`Elab.rangeE`
keeps its `consts.map`, because `RangeProofs.needCheck_eq` is stated against it.)

## Verification receipts

__RECEIPTS__

## Files

| file | what |
|---|---|
| `Clever/Pkg/Build.lean` | the build: caches, profiles, parallel `cc` pool, linking, summary |
| `Clever/Flow/Cache.lean` | per-function Flow cache: keys, entries, replay, `optimizeCached` |
| `Clever/Flow/Serial.lean` | binary encoding of Flow functions (self-checked round trip) |
| `Clever/Hash/Fast.lean` | 128-bit fast content hash for bulk cache keys |
| `Clever/Backend/C.lean` | `emitCSplitWith`, `SplitC`; `funcDefLines` shared with `emitCWith` |
| `Clever/Driver.lean` | `lowerStage` / `finishStage` (= `buildFlow`), `exeEntryLines` |
| `Clever/Pkg/Manifest.lean` | workspace, bin/test, profiles, override, caps |
| `Clever/Pkg/Load.lean`, `Clever/Pkg/Resolve.lean` | conflict resolution, isolation |
| `Clever/Pkg/Lock.lean` | `capUses` |
| `Clever/Cli/Pkg.lean`, `Clever/Cli/Opts.lean`, `Main.lean` | CLI |
| `tests/buildsys/` | the build-system suite |
