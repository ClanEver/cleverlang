# CleverLang fast incremental build system — `feat/fast-build-system` (v1) and `feat/fast-build-system-v2`

Status: v1 **ready**. v2 is **partially delivered**: D1 and the parallel part of D2 are done;
the D2 caches, D3 and D4 are not (see "Targets: met and not met"). In both, the existing suites and the new
`tests/buildsys/run.sh` pass, `lake build clever` exits 0 with no proof changed, and the
before/after numbers below were measured on this machine (Apple M5 Max, 18 cores), on
temporary copies of `clever-browser` and `zeclever-node` (the originals were never edited).

**v2 summary** (details in [v2](#v2-feat-fast-build-system-v2-the-front-end-and-the-whole-program-passes)).
v1 and v2 were measured side by side, interleaved, on temporary copies of the projects:

| | before | v1 | **v2** |
|---|---|---|---|
| `clever-browser` 1-line edit `--dev` | 62.77 s | 10.3–10.8 s | **2.45–2.48 s** |
| `clever-browser` 1-line edit `--asan` | — | 11.8–12.2 s | **3.9–4.2 s** |
| `clever-browser` cold `--dev` (load ~50) | 82.07 s | 40.0 s | **20.1 s** |
| `zeclever` 1-line edit `--dev` (load 12–34) | — | 93–148 s | **8.8–19.7 s** |
| `zeclever` cold `--dev` | — | 140.9 s | **43.6 s** |

The plan's targets (< 1.5 s browser edit, < 2.0 s zeclever edit) are **not** met; see
"Targets: met and not met". The emitted C is byte-identical to v1's on both projects.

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
keeps its `consts.map`, because `RangeProofs.needCheck_eq` is stated against it; v2 runs a
proved-equal fast version through `@[csimp]`.)

## v2 (`feat/fast-build-system-v2`): the front end and the whole-program passes

v1 left almost all of an edit's wall time in passes that run on the whole program every
build: the single-threaded Lean front end (parse, resolve, elaborate, ~12 checks), `Lower`,
`Sched + Legalize`, and C emission. v2 makes those passes faster without changing any
output. Every change below was checked to produce **byte-identical C**: a `--no-cache`
dump of every unit of `clever-browser` (88 files) and `zeclever` (397 files), compared
with the v1 compiler's. Nothing is cached in a new way. The speed comes from removing
quadratic and exponential work, and from running independent per-function work in Lean
tasks.

### What changed (17 commits on top of `506dd3c9`)

**Front end (D1)**
* **Lex once.** Package files are parsed in parallel (`Pkg.Resolve.parseFilesToks`, first
  error in file order). The combined source's tokens are reused by `finishParse` instead of
  lexing the source a second time. The lexer's operator match only tries operators that
  start with the current character (`Lexer.opByFirst`).
* **Preludes.** One identifier `HashSet` of the program decides which preludes are needed
  (`Driver.identSet`/`mentions`), replacing one token scan per prelude trigger.
* **Elaboration**:
  * function signatures are a `HashMap` (was a list);
  * declaration duplicates are found with a map;
  * functions are an `Array` plus a name set;
  * extension methods and operators are found through a suffix index;
  * constants have an index and are prepended, not appended;
  * the "unknown method" help text is built only when the error is reported;
  * program assembly and compile-time evaluation's reached-function set use maps and sets.
* **`Elab.rangeE`, proof intact.** `RangeProofs.needCheck_eq` is stated against
  `rangeE`'s `consts.map`. v2 keeps that definition unchanged and adds a **verified**
  compiled replacement: `@[csimp] theorem rangeE_eq_fast : @rangeE = @rangeEFast`
  (`Clever/Core/Elab.lean`, via `rangeOf_eq_rangeOfL`). It uses only `propext`,
  `Classical.choice` and `Quot.sound`.
* **Quadratic scans removed**:
  * `Effects.infer`/`inferShared`: rounds over arrays, with lookups by map;
  * `Recursion.sccs`: an occurrence map replaces `names.filter`;
  * `Native` and `Recursion.check`: successor index maps;
  * `Moves.heapFuncs`: a set;
  * `sealPackages`: `Pkg.ownerIndex`, replacing a scan of every package per declaration;
  * `Lower.heapTables`: deduplicated with a set;
  * `Pkg.Resolve.renameDecl`: a root-name set;
  * `Caps`/`Actors` desugaring: arrays, not repeated list appends.
* **Layout memo.** `RecordEnv.find?`, `sizeOf`, `alignOf`, `handleOffsets`, `isHeapEnum`,
  `holdsHeap`, `dropItems` and `resetOffsets` recomputed nested record layouts from scratch
  at every use. For deep records, the recomputation was exponential.
  * Now they are memoized per record environment (`@[implemented_by]` with an unsafe
    per-thread cache in `Clever/Core/Types.lean`). The logical definitions are unchanged.
  * The cache key is the environment list's identity, and the cache holds that list, so
    an identity can never be reused for another environment.
  * Each thread has 4 environments in LRU order and builds a map index after 32 uses.
  * This removed the layout recomputation that dominated `Moves` on `zeclever`.
* **Per-function checks in parallel.** Ownership, Moves, Secrecy, and `Lower` (per
  function, then the module's own fold in order) use `Clever.Par.parMapE`.
  * It is `mapM` in `Except`, computed in chunked tasks, results in order. The error
    reported is the first in list order, exactly as `mapM`'s.
  * Package-file renaming and constant serialization (`Lower.constSeg`) also run in parallel.
* **Checks beside the back end.** The pure checks that follow `par-outline` start in tasks
  before `Lower` and `optimize`, so they run beside them:
  * ownership, moves, layout attributes, gpu+kernel, proofs+lemma graph, seal;
  * the build joins them, in their original order, after `sched+legalize`;
  * if any fails, its error (the first in check order) is reported, exactly as before, and
    nothing is written;
  * so they appear as `0 ms` in the timing below: their time is hidden behind `Lower`
    and `optimize`.

**Downstream (D2)**
* `Sched` (`schedCheckedWith`, hardware-function set computed once), `Legalize.validate`,
  `Validate.paramUseOf` and C unit emission (`mkUnit` per unit; unit assignment in one
  pass, `byGroup`/`byUnit` buckets) run per function or per unit in parallel.
* Flow cache:
  * entries are read in parallel (`readFlowHits`);
  * every hit is replayed in parallel against the module's original sites (`Cache.fast`),
    falling back to the sequential replay if any entry does not apply;
  * the per-function self hashes are computed in parallel.
* `CLEVER_BUILD_TIMING=1` now prints every check stage separately (`Driver.checkAstStaged`).

### Results

Measured with interleaved runs: v1 and v2 alternate, each with its own
cache directory, on the same temporary copy of the project. Each "1-line edit" changes one
constant in a function body:
* `clever-browser`: `util.clvr` `parseDec`;
* `zeclever`: an exit code in `main.clvr`.

**The CPU was never fully quiet.** Other sessions (a fuzzer, Lean, clang and rustc jobs) used the
18-core machine throughout, and I could not stop them. Interleaving gives v1 and v2 the
same conditions, so the **ratios** are reliable. Two rounds were measured:
* a full round at a load average of 48–51;
* a later round when the load fell to 12–30. In that round v1's edit time (10.3–10.8 s)
  matches the plan's quiet-CPU v1 figure (11.87 s), so treat it as close to quiet.

**`clever-browser`** (~2,001 Flow functions, 87 units):

| build | before | v1 (plan, quiet) | v1, load 12–30 | **v2, load 12–30** | v1, load ~50 | v2, load ~50 |
|---|---|---|---|---|---|---|
| 1-line edit `--dev` | 62.77 s | 11.87 s | 10.82, 10.52, 10.31 s | **2.45, 2.48, 2.48 s** (2.38 s timed) | 24.77 s (median of 3) | 5.11 s |
| 1-line edit `--asan` | — | 14.59 s | 11.82, 12.15 s | **4.24, 3.88 s** | 28.00 s | 8.27 s |
| cold `--dev` | 82.07 s | 31.9 s | — | — | 40.01 s | **20.11 s** |
| no-op `--dev` | 69.19 s | 0.10 s | — | — | 0.25 s | 0.21 s |

So a 1-line `--dev` edit is **4.3× faster than v1** (2.45 s vs 10.5 s) and 26× faster than
the pre-build-system compiler. `--asan` is 3× faster. A cached build and a `--no-cache`
build of the edited browser write byte-identical C (88 files compared with the final
compiler).

v2 phases of a 1-line `--dev` edit at load ~12 (wall 2.38 s):
* front end 756 ms: parse+resolve 253, elab 360, caps 61, other checks < 30 each;
* lower 140, flow keys 126, flow cache read 26;
* optimize 478 (25 misses);
* sched+legalize 278;
* emit C 196, cc 149, link 56;
* the deferred checks were already done when joined (0 ms wait).

Side-by-side phase breakdown of one 1-line `--dev` edit at load ~50 (`CLEVER_BUILD_TIMING=1`):

| phase | v1 | v2 |
|---|---|---|
| parse+resolve | 3852 ms | 508 ms |
| elab | 10752 ms | 683 ms |
| checks (v1: one stage) | 12376 ms | caps 98, effects 19, native+reduce 42, secrecy 56, par-outline 19; rest joined later (0 ms wait) |
| seal | 142 ms | (joined; 0 ms) |
| **front end** | **27134 ms** | **1429 ms** (19×) |
| lower | 698 ms | 252 ms |
| flow keys | 363 ms | 197 ms |
| flow cache read | 90 ms | 49 ms |
| optimize (25 misses) | 1353 ms | 828 ms |
| sched+legalize | 2621 ms | 646 ms |
| emit C | 1296 ms | 435 ms |
| cc (1 unit) | 262 ms | 474 ms |
| link | 143 ms | 105 ms |
| **wall** | **34.13 s** | **5.12 s** |

**`zeclever`** (42k LOC, 7,499 Flow functions, 396 units). These are interleaved v1/v2
runs at a load average of 12–34. A rustc build from another session started partway
through, and v1's single-threaded front end suffered most from that contention: its edit
times spread from 93 s to 148 s.
(An earlier fully automated run was stopped by the session's low-memory reaper and left
no results, and the scratch edit script had a bug that made some earlier "edits" no-ops.
These numbers come from the fixed script.)

| build | v1 (side by side) | **v2 (side by side)** |
|---|---|---|
| cold `--dev` (396 units compiled) | 140.9 s | **43.6 s** (3.2×) |
| 1-line edit `--dev` (3 runs; 1 unit compiled, Flow 7487/7499 hits) | 93.0, 104.4, 148.0 s | **8.8, 19.0, 19.7 s** |
| 1-line edit with `CLEVER_BUILD_TIMING=1` | 343.6 s | **12.8 s** |

| phase (timed edit) | v1 | v2 |
|---|---|---|
| parse+resolve | 2929 ms | 309 ms |
| elab | 177924 ms | 5926 ms |
| checks | 139718 ms | caps 211, effects 41, native+reduce 187, secrecy 123, par-outline 62; rest joined (0 ms wait) |
| **front end** | **320909 ms** | **6863 ms** |
| lower | 5215 ms | 1058 ms |
| flow keys | 733 ms | 905 ms |
| optimize | 3763 ms | 1208 ms |
| sched+legalize | 6995 ms | 852 ms |
| emit C | 4581 ms | 812 ms |
| cc + link | 239 ms | 212 ms |

On `zeclever`, v2's remaining edit time is dominated by elaboration (~6 s): the whole
program is still elaborated on every build (see D3 below). The final compiler's C for
`zeclever` (a `--no-cache` dump of all 397 files) is byte-identical to v1's.

### Targets: met and not met

* **Not met: `clever-browser` 1-line edit < 1.5 s** (stretch < 1.0 s): **2.45 s**, against
  10.5 s for v1. The front end is no longer the bottleneck (0.76 s). The rest is spread across:
  * `optimize`: the edited function's call-graph cone misses (25 functions);
  * `sched+legalize`, `emit C`, `cc` and link;
  * Lower and Flow keys.

  Each of these is a whole-program pass that a per-function cache (D2.1/D3) would remove.
* **Not met: `zeclever` 1-line edit < 2.0 s**: 8.8–19.7 s, against 93–148 s for v1 measured beside it.
* **Met: faster cold builds**: about 2× on `clever-browser`; 3.2× on `zeclever`.
* **Not implemented**:
  * **D2.1 / D2.2 (post-`Sched`/`Legalize` cache, skip C emission of unchanged units)**.
    `emitCSplitWith` computes module-wide facts that every unit's text depends on:
    reachability, guarded functions, prototypes, and the copies of always-inlined
    functions. Caching per unit soundly means restructuring those dependencies into
    per-unit keys. I made these passes parallel instead, which makes them 3–4× faster.
  * **D3 (per-file AST cache, `.clvi` interfaces, per-function incremental
    elab/check/lower with inferred summaries)**. The elaborator is lazily recursive and
    stateful:
    * it elaborates a callee on demand (`funBusy`), along with its signatures, instances,
      `fnArms`, lifted lambdas, and monomorphized copies;
    * it runs compile-time evaluation over the whole program.

    A sound per-function cache needs that state made explicit and keyed. That is a
    redesign of `Elab`, not an optimization, and it does not fit this change with the
    byte-identical and zero-proof-regression bar.
  * **D4 (`clever watch`)**: not implemented. It is optional and only pays off once D3
    makes a resident process worth keeping.
  * Also still open:
    * the preludes are parsed once per process;
    * compile-time evaluation still serializes every aggregate constant per evaluation,
      because dropping unreferenced constants could change unsafe-observable layout.

## Verification receipts

v2, at HEAD of `feat/fast-build-system-v2`:

* **`lake build clever`**: exits 0 (458 jobs).
* **Proofs**:
  * no existing proof was changed;
  * `proofs/range_audit.lean` passes (23 theorems, including
    `RangeProofs.needCheck_eq`, all on `propext`/`Classical.choice`/`Quot.sound`);
  * the new `@[csimp] Elab.rangeE_eq_fast` uses the same three axioms.
* **Suites**, run in a clean worktree of the final commit:
  * `tests/buildsys/run.sh` (with the new §6 invalidation scenarios): all passed;
  * `tests/packages/run.sh`: passed;
  * `tests/contracts/run.py`: CONTRACT TESTS PASSED;
  * `tools/perf_expect.py`: passed;
  * `tools/difftest.py`: 936/936.
* **Failures in the first full run, all load-related.** The machine load average was
  ~200 at the time, from other sessions.
  * The buildsys no-op threshold failed (1057 ms against a 150 ms limit). On re-run: 90 ms,
    all passed.
  * Six Lean-target difftest programs hit the 600 s timeout: `heap_map_edges`,
    `heap_map_tree`, `heap_sort_memory`, `std_json`, `bn254`, `sha512`. All six
    passed on re-run.
  * An earlier full run at `3ff9b618` passed 936/936 outright.
* **Byte-identical C, cached and parallel.**
  * Every v2 commit was checked with a `--no-cache` dump of every C unit of
    `clever-browser` (88 files) and `zeclever` (397 files), compared with the v1
    compiler's. The final compiler: identical on both.
  * v1 ran these front-end and back-end passes sequentially, so this also shows that
    parallel equals sequential.
  * `CLEVER_FLOW_SEQUENTIAL=1` still forces the sequential optimizer placement.
* **Cached equals `--no-cache`.**
  * `tests/buildsys` §5 and §6 check a signature change, an inferred-effect change, a
    generic body edit, a line shift, and that repeated `--no-cache` builds are identical.
  * On `clever-browser` with the final compiler, after a 1-line edit, all 88 files are
    identical.
* **Diagnostics unchanged.** For all 644 `tests/cases/*.err` programs, the full stderr
  of `clever c --exe --split-units` is identical between v1 and v2. This includes error
  order with the deferred, joined checks.
* **Runtime smoke.**
  * `zeclever` built by v1 and by v2 both validate 400 mainnet checkpoint blocks to the tip.
  * `clever-browser`'s unit and JS tests: 0 failures, with identical output from both builds.
* **The original `clever-browser` and `zeclever-node` repositories were never edited.**
  Every build used copies.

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
| `Clever/Par.lean` | v2: deterministic `parMapE`/`parMap` over Lean tasks |
| `tests/buildsys/` | the build-system suite |
