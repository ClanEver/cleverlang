/-!
# Clever.Backend.LeanKeywords (generated, do not edit)

Written by `lake env lean --run tools/gen_lean_keywords.lean` with Lean 4.34.0;
`tests/run.sh` checks that it is up to date.

The 172 words of Lean's token table that are spelled like identifiers, in an
environment importing what every emitted model imports:
  `Std.Tactic.BVDecide`
Lean's tokenizer reads each of them as a keyword, never as an identifier, so
`LeanModel.quoteIdent` writes a name spelled like one as `«name»`.
-/

namespace Clever.Backend.LeanModel

def leanTokenWords : List String :=
  ["Prop", "Sort", "StateRefT", "Type", "_", "abbrev", "add_decl_doc", "assert_not_exists",
   "assert_not_imported", "at", "attribute", "axiom", "bif", "binder_predicate", "break",
   "builtin_dsimproc", "builtin_dsimproc_decl", "builtin_grind_propagator",
   "builtin_initialize", "builtin_simproc", "builtin_simproc_decl", "by", "by_elab", "calc",
   "catch", "class", "coinductive", "coinductive_fixpoint", "continue", "dbg_trace",
   "declare_bitwise_int_theorems", "declare_bitwise_uint_theorems", "declare_int_theorems",
   "declare_simp_like_tactic", "declare_syntax_cat", "declare_uint_theorems", "decreasing_by",
   "def", "deprecated_module", "deprecated_syntax", "deriving", "do", "docs_to_verso",
   "dsimproc", "dsimproc_decl", "elab", "elab_rules", "else", "end", "eval_prec", "eval_prio",
   "example", "exists", "export", "extends", "finally", "for", "forall", "from", "fun",
   "generalizing", "grind_annotated", "grind_pattern", "grind_propagator", "have", "haveI",
   "hiding", "idbg", "if", "import", "in", "include", "include_str", "inductive",
   "inductive_fixpoint", "inferInstanceAs", "infix", "infixl", "infixr", "init_grind_norm",
   "init_quot", "initialize", "instance", "leading_parser", "let", "letI", "let_delayed",
   "let_expr", "let_fun", "let_tmp", "local", "logNamedError", "logNamedErrorAt",
   "logNamedWarning", "logNamedWarningAt", "macro", "macro_rules", "match", "match_expr",
   "matches", "max_prec", "meta", "mod_cast", "mut", "mutual", "namespace", "nat_lit",
   "no_index", "nofun", "nomatch", "noncomputable", "nonrec", "norm_cast_add_elim", "notation",
   "omit", "opaque", "open", "partial", "partial_fixpoint", "postfix", "prefix", "private",
   "protected", "public", "recommended_spelling", "register_error_explanation",
   "register_tactic_tag", "renaming", "repeat", "return", "run_cmd", "run_elab", "run_meta",
   "scoped", "seal", "section", "set_library_suggestions", "set_option", "show", "show_term",
   "show_term_elab", "simproc", "simproc_decl", "sorry", "structure", "suffices", "syntax",
   "tactic_alt", "tactic_extension", "tactic_name", "tactic_tag", "termination_by", "then",
   "theorem", "throwNamedError", "throwNamedErrorAt", "trailing_parser", "try", "unif_hint",
   "universe", "unless", "unlock_limits", "unsafe", "unseal", "until", "using", "variable",
   "where", "while", "with", "with_weak_namespace", "without_expected_type"]

end Clever.Backend.LeanModel
