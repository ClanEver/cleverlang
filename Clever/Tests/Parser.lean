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
