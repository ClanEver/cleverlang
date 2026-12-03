# Fuzz regressions

Minimised programs from `tools/fuzz` campaigns on which some target disagreed with the
reference interpreter (or the interpreter with the independent model). Each `NAME.clvr`
starts with a comment: the bug class, the expected behaviour (interpreter, checked by
hand against the base language, docs/book/08-v01-reference.md) and what each target actually did when it was found. `NAME.expect`
holds the expected `clever run` output in the `tests/cases` format.

```
python3 tools/fuzz/regress.py            # all of them, on interp / C -O0 -O2 / sanitizers / wasm / Lean
python3 tools/fuzz/regress.py NAME       # one
```

A regression passes once the bug is fixed. `OPEN` lists the ones whose bug is not fixed
yet: `regress.py` reports them as `open` instead of failing, and `tests/run.sh` (which
runs every other regression on interp / C / wasm / Lean, like `tests/cases`) leaves them
out. The commit that fixes a bug removes its name from `OPEN`, which enables the
regression in `tests/run.sh`; `regress.py` fails if a name in `OPEN` passes.

| file | component | symptom |
|---|---|---|
| `c_const_index_offset` | C backend | constant out-of-range index: byte offset printed as a C literal ≥ 2^64, clang rejects the file |
| `wasm_const_index_offset` | wasm backend | constant out-of-range U32 index: offset ≥ 2^32, `clever wasm` fails for the module |
| `elab_diverging_if_left_operand` | Elab | an all-`return` `if` as the left operand is typed `Unit`; valid program rejected |
| `wasm_ifconvert_arm_local` | wasm Flow optimizer | if-conversion `select`s the old value of a slot declared inside one arm; `clever run --target wasm` reads an uninitialized local |
| `lean_keyword_identifiers` | Lean model | `while`, `repeat`, `using`, ... not quoted; the model does not check |
