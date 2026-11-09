import Clever.Syntax.Token
import Clever.Syntax.AST
import Clever.Syntax.Lexer

/-!
# Clever.Syntax.Parser — tokens → surface AST

Owner: lexer/parser component. Recursive descent with precedence climbing (`BinOp.prec`);
newline handling as documented on `Clever.Syntax.Tok`.
-/

namespace Clever.Syntax.Parser

structure PState where
  toks     : Array Token
  i        : Nat := 0
  /-- Inside `(...)` / `[...]`: newline tokens are skipped. -/
  ignoreNl : Bool := false

abbrev P := StateT PState (Except String)

def eofTok (s : PState) : Token :=
  match s.toks.back? with
  | some t => if t.tok == .eof then t else { tok := .eof, pos := t.stop }
  | none => { tok := .eof, pos := ⟨1, 1⟩ }

def tokAt (s : PState) (j : Nat) : Token :=
  match s.toks[j]? with
  | some t => t
  | none => eofTok s

/-- Index of the first non-newline token at or after `j`. -/
partial def skipNlFrom (s : PState) (j : Nat) : Nat :=
  if (tokAt s j).tok == .newline then skipNlFrom s (j + 1) else j

/-- The current token (skipping newlines when they are insignificant). -/
def peek : P Token := do
  let s ← get
  if s.ignoreNl then
    let j := skipNlFrom s s.i
    if j != s.i then set { s with i := j }
    return tokAt s j
  return tokAt s s.i

def peekTok : P Tok := return (← peek).tok

/-- Consume and return the current token (never moves past `eof`). -/
def bump : P Token := do
  let t ← peek
  modify fun s => if t.tok == .eof then s else { s with i := s.i + 1 }
  return t

def bump_ : P Unit := discard bump

def failAt {α : Type} (p : Pos) (msg : String) : P α := throw (p.errorAt msg)

/-- Fail at the current token: ``expected <what>, got <token>``. -/
def expected {α : Type} (what : String) : P α := do
  let t ← peek
  failAt t.pos s!"expected {what}, got {t.tok.describe}"

def expect (t : Tok) (what : String) : P Token := do
  let tk ← peek
  if tk.tok == t then bump else expected what

def expect_ (t : Tok) (what : String) : P Unit := discard (expect t what)

def expectIdent (what : String) : P (Pos × String) := do
  let t ← peek
  match t.tok with
  | .ident n => bump_; return (t.pos, n)
  | _ => expected what

/-- Consume newline tokens. -/
def skipNls : P Unit := modify fun s => { s with i := skipNlFrom s s.i }

/-- Consume newlines and `;`. -/
partial def skipSeps : P Unit := do
  let s ← get
  match (tokAt s s.i).tok with
  | .newline | .semi => set { s with i := s.i + 1 }; skipSeps
  | _ => pure ()

/-- The first non-newline token and its index, without consuming anything. -/
def peekPastNl : P (Token × Nat) := do
  let s ← get
  let j := skipNlFrom s s.i
  return (tokAt s j, j)

def jumpTo (j : Nat) : P Unit := modify fun s => { s with i := j }

/-- Run `x` with newlines significant (`ignore = false`) or not (`ignore = true`). -/
def withNl {α : Type} (ignore : Bool) (x : P α) : P α := do
  let old := (← get).ignoreNl
  modify fun s => { s with ignoreNl := ignore }
  let r ← x
  modify fun s => { s with ignoreNl := old }
  return r

/-! ## Declarations -/

def parseDecl : P Decl :=
  expected "a declaration (`const`, `data`, `fun`, `export fun`, `extern fun` or `law`)"

def parseProgramP : P Program := do
  let mut ds : Array Decl := #[]
  repeat
    skipSeps
    if (← peekTok) == .eof then break
    ds := ds.push (← parseDecl)
    let n ← peek
    match n.tok with
    | .newline | .semi | .eof => pure ()
    | _ => failAt n.pos s!"expected a newline after the declaration, got {n.tok.describe}"
  return ⟨ds.toList⟩

/-- Parse a token stream (as produced by `Lexer.tokenize`, ending in `eof`) into a program.

* Declarations are returned in source order; no name resolution or type checking happens here.
* Every AST node gets the `Pos` of its first token.
* Errors are `"line:col: message"`, e.g. ``"3:14: expected `)`, got `,`"``. The parser stops at
  the first error. -/
def parseTokens (toks : Array Token) : Except String Program :=
  (parseProgramP.run' { toks })

/-- Lex and parse a source file: `Lexer.tokenize src >>= parseTokens`. This is what the
driver calls. -/
def parseProgram (src : String) : Except String Program := do
  let toks ← Lexer.tokenize src
  parseTokens toks

end Clever.Syntax.Parser
