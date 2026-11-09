import Clever.Syntax.Parser

/-!
# Parser / lexer tests

Not part of the main build. Run with

    lake build Clever.Syntax.Parser && lake env lean Clever/Tests/Parser.lean

Every `#guard` must hold; the file fails to elaborate otherwise.
-/

namespace Clever.Tests.Parser
open Clever Clever.Syntax

/-! ## Helpers -/

def lexToks (src : String) : List Tok :=
  match Lexer.tokenize src with
  | .ok ts => ts.toList.map (·.tok)
  | .error _ => []

def lexErr (src : String) : String :=
  match Lexer.tokenize src with
  | .ok _ => "OK"
  | .error e => e

def lexPos (src : String) : List (Nat × Nat × Nat × Nat) :=
  match Lexer.tokenize src with
  | .ok ts => ts.toList.map fun t => (t.pos.line, t.pos.col, t.stop.line, t.stop.col)
  | .error _ => []

/-! ## Lexer -/

-- integer literals
#guard lexToks "0" == [.intLit 0 none "0", .eof]
#guard lexToks "1_000_000" == [.intLit 1000000 none "1_000_000", .eof]
#guard lexToks "0xFF" == [.intLit 255 none "0xFF", .eof]
#guard lexToks "0XfFu8" == [.intLit 255 (some .u8) "0XfFu8", .eof]
#guard lexToks "0b1010" == [.intLit 10 none "0b1010", .eof]
#guard lexToks "0B1111_0000u16" == [.intLit 240 (some .u16) "0B1111_0000u16", .eof]
#guard lexToks "1u8 2u16 3u32 4u64 5u128" ==
  [.intLit 1 (some .u8) "1u8", .intLit 2 (some .u16) "2u16", .intLit 3 (some .u32) "3u32",
   .intLit 4 (some .u64) "4u64", .intLit 5 (some .u128) "5u128", .eof]
#guard lexToks "0xFFFF_FFFF_0000_0001u64" ==
  [.intLit 0xFFFFFFFF00000001 (some .u64) "0xFFFF_FFFF_0000_0001u64", .eof]
-- unbounded: range checking is Elab's job
#guard lexToks "340282366920938463463374607431768211456" ==
  [.intLit (2^128) none "340282366920938463463374607431768211456", .eof]
#guard lexToks "0xb" == [.intLit 11 none "0xb", .eof]
#guard lexToks "007" == [.intLit 7 none "007", .eof]
#guard lexErr "x = 12abc" == "1:5: invalid suffix `abc` on integer literal `12abc` (expected u8, u16, u32, u64 or u128)"
#guard lexErr "1u7" == "1:1: invalid suffix `u7` on integer literal `1u7` (expected u8, u16, u32, u64 or u128)"
#guard lexErr "0x" == "1:1: expected digits after `0x` in integer literal `0x`"
#guard lexErr "0xu8" == "1:1: expected digits after `0x` in integer literal `0xu8`"
#guard lexErr "0b102" == "1:1: invalid digit `2` in binary literal `0b102`"
#guard lexErr "1_" == "1:1: `_` in integer literal `1_` must be between digits"
#guard lexErr "1_u8" == "1:1: `_` in integer literal `1_u8` must be between digits"
#guard lexErr "0x_FF" == "1:1: `_` in integer literal `0x_FF` must be between digits"
#guard (lexToks "_x1 x_2").take 2 == [.ident "_x1", .ident "x_2"]

-- keywords vs contextual words
#guard lexToks "fun val var mut by copy U64 Array proof" ==
  [.kw .fun, .kw .val, .kw .var, .kw .mut, .ident "by", .ident "copy", .ident "U64",
   .ident "Array", .ident "proof", .eof]

-- operators, maximal munch
#guard lexToks "+ +% += +%= - -% -= -%= -> * *% *= *%= / /= % %=" ==
  [.plus, .plusWrap, .plusEq, .plusWrapEq, .minus, .minusWrap, .minusEq, .minusWrapEq, .arrow,
   .star, .starWrap, .starEq, .starWrapEq, .slash, .slashEq, .percent, .percentEq, .eof]
#guard lexToks "& && &= | || |= ^ ^= ~ << <<= >> >>= < <= > >= == != ! =" ==
  [.amp, .andAnd, .ampEq, .pipe, .orOr, .pipeEq, .caret, .caretEq, .tilde, .shl, .shlEq,
   .shr, .shrEq, .lt, .le, .gt, .ge, .eqEq, .bangEq, .bang, .assign, .eof]
#guard lexToks "(){}[],:;." ==
  [.lparen, .rparen, .lbrace, .rbrace, .lbracket, .rbracket, .comma, .colon, .semi, .dot, .eof]
#guard lexToks "a+%b" == [.ident "a", .plusWrap, .ident "b", .eof]
#guard lexToks "x.toU64()" == [.ident "x", .dot, .ident "toU64", .lparen, .rparen, .eof]
#guard lexToks "1.toU64()" ==
  [.intLit 1 none "1", .dot, .ident "toU64", .lparen, .rparen, .eof]

-- comments and newlines
#guard lexToks "a // comment\nb" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a\n\n\n  \n b" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a\n// c\n\n// d\nb" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a /* x */ b" == [.ident "a", .ident "b", .eof]
#guard lexToks "a /* x\n y */ b" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a /* /* nested */ still comment */ b" == [.ident "a", .ident "b", .eof]
#guard lexToks "a\r\nb" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "" == [.eof]
#guard lexToks "a // trailing" == [.ident "a", .eof]
#guard lexErr "a /* never closed" == "1:3: unterminated block comment"
#guard lexErr "a /* /* */" == "1:3: unterminated block comment"
#guard lexErr "val s = \"str\"" == "1:9: unexpected character `\"`"
#guard lexErr "a\n  @" == "2:3: unexpected character `@`"
#guard lexErr "a\tb\x01" == "1:4: unexpected character `U+1`"

-- positions: (line, col, stopLine, stopCol)
#guard lexPos "val x = 0xFF\n  y" ==
  [(1, 1, 1, 4), (1, 5, 1, 6), (1, 7, 1, 8), (1, 9, 1, 13), (1, 13, 2, 1), (2, 3, 2, 4),
   (2, 4, 2, 4)]
#guard lexPos "a +%= b" == [(1, 1, 1, 2), (1, 3, 1, 6), (1, 7, 1, 8), (1, 8, 1, 8)]
-- columns count code points
#guard lexPos "/* é */ x" == [(1, 9, 1, 10), (1, 10, 1, 10)]

-- proof text
#guard lexToks "law l(x: U64): x == x proof by simp" ==
  [.kw .law, .ident "l", .lparen, .ident "x", .colon, .ident "U64", .rparen, .colon,
   .ident "x", .eqEq, .ident "x", .proofText "simp", .eof]
#guard lexToks "law l: true\n  proof by\n    intro x\n\n    simp [foo]  \n      <;> omega\nfun f() = 1" ==
  [.kw .law, .ident "l", .colon, .kw .true, .newline,
   .proofText "intro x\n\nsimp [foo]\n  <;> omega", .newline,
   .kw .fun, .ident "f", .lparen, .rparen, .assign, .intLit 1 none "1", .eof]
-- trailing blank lines are not part of the block; the block ends at a dedent
#guard lexToks "law l: true\n  proof by decide\n\n\nlaw m: false" ==
  [.kw .law, .ident "l", .colon, .kw .true, .newline, .proofText "decide", .newline,
   .kw .law, .ident "m", .colon, .kw .false, .eof]
-- rest of line plus an indented continuation
#guard lexToks "law l: true\n  proof by simp\n    omega" ==
  [.kw .law, .ident "l", .colon, .kw .true, .newline, .proofText "simp\nomega", .eof]
-- `proof` outside a law, or not followed by `by`, is an identifier
#guard lexToks "fun f(proof: U64) = proof" ==
  [.kw .fun, .ident "f", .lparen, .ident "proof", .colon, .ident "U64", .rparen, .assign,
   .ident "proof", .eof]
#guard (lexToks "law l(proof: Bool): proof").contains (.ident "proof")
#guard lexToks "fun f() = proof by" ==
  [.kw .fun, .ident "f", .lparen, .rparen, .assign, .ident "proof", .ident "by", .eof]
#guard (lexToks "law l: true proof byx").contains (.ident "byx")
-- proof text keeps Lean syntax verbatim (`--` comments, `//`, braces)
#guard lexToks "law l: true proof by simp -- done {x} // y" ==
  [.kw .law, .ident "l", .colon, .kw .true, .proofText "simp -- done {x} // y", .eof]
#guard lexPos "law l: true\n  proof by rfl\nx" ==
  [(1, 1, 1, 4), (1, 5, 1, 6), (1, 6, 1, 7), (1, 8, 1, 12), (1, 12, 2, 1), (2, 3, 2, 15),
   (2, 15, 3, 1), (3, 1, 3, 2), (3, 2, 3, 2)]

/-! ## Scale: long inputs must not overflow the stack -/

#guard (match Lexer.tokenize (String.join (List.replicate 20000 "a /* c */ +% 0x1u8 // x\n")) with
  | .ok ts => ts.size == 20000 * 4 + 1
  | _ => false)

end Clever.Tests.Parser
