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
#guard lexErr "a\n  @" == "2:3: unexpected character `@`"
#guard lexErr "a\tb\x01" == "1:4: unexpected character `U+1`"

-- positions: (line, col, stopLine, stopCol)
-- columns count code points
#guard lexPos "/* é */ x" == [(1, 9, 1, 10), (1, 10, 1, 10)]

end Clever.Tests.Parser
