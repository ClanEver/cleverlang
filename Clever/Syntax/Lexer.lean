import Clever.Syntax.Token

/-!
# Clever.Syntax.Lexer — source text → tokens

Owner: lexer/parser component. Contract: the lexing rules documented on `Clever.Syntax.Tok`.
-/

namespace Clever.Syntax.Lexer

/-- Tokenize a whole `.clv` source file.

* Returns the tokens in source order; the last token is always `Tok.eof`.
* Every token carries its 1-based start `pos` (and `stop`, one past its last character).
* Errors (unterminated block comment, bad character, malformed literal or suffix) are reported
  as `"line:col: message"` (see `Pos.errorAt`). -/
def tokenize (_src : String) : Except String (Array Token) :=
  .error "Lexer: not implemented"

end Clever.Syntax.Lexer
