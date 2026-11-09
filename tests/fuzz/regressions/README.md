# Fuzz regressions

Minimised programs from `tools/fuzz` campaigns on which some target disagreed with the
reference interpreter (or the interpreter with the independent model). Each `NAME.clv`
starts with a comment: the bug class, the expected behaviour (interpreter, checked by
hand against BRIEF.md) and what each target actually did when it was found. `NAME.expect`
holds the expected `clever run` output in the `tests/cases` format.

```
python3 tools/fuzz/regress.py            # all of them, on interp / C -O0 -O2 / sanitizers / wasm / Lean
python3 tools/fuzz/regress.py NAME       # one
```

A regression passes once the bug is fixed. These are compiler bugs, so they are
expected to fail until the owning component fixes them.

| file | component | symptom |
|---|---|---|
| `c_const_index_offset` | C backend | constant out-of-range index: byte offset printed as a C literal ≥ 2^64, clang rejects the file |
| `wasm_const_index_offset` | wasm backend | constant out-of-range U32 index: offset ≥ 2^32, `clever wasm` fails for the module |
| `elab_diverging_if_left_operand` | Elab | an all-`return` `if` as the left operand is typed `Unit`; valid program rejected |
| `lean_keyword_identifiers` | Lean model | `while`, `repeat`, `using`, ... not quoted; the model does not check |
