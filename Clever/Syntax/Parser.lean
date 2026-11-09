import Clever.Syntax.Token
import Clever.Syntax.AST
import Clever.Syntax.Lexer

/-!
# Clever.Syntax.Parser — tokens → surface AST

Owner: lexer/parser component. Recursive descent with precedence climbing (`BinOp.prec`);
newline handling as documented on `Clever.Syntax.Tok`.
-/

namespace Clever.Syntax.Parser

/-- Parse a token stream (as produced by `Lexer.tokenize`, ending in `eof`) into a program.

* Declarations are returned in source order; no name resolution or type checking happens here.
* Every AST node gets the `Pos` of its first token.
* Errors are `"line:col: message"`, e.g. ``"3:14: expected `)`, got `,`"``. The parser stops at
  the first error. -/
def parseTokens (_toks : Array Token) : Except String Program :=
  .error "Parser: not implemented"

/-- Lex and parse a source file: `Lexer.tokenize src >>= parseTokens`. This is what the
driver calls. -/
def parseProgram (src : String) : Except String Program := do
  let toks ← Lexer.tokenize src
  parseTokens toks

end Clever.Syntax.Parser
