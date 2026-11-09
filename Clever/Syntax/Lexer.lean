import Clever.Syntax.Token

/-!
# Clever.Syntax.Lexer — source text → tokens

Owner: lexer/parser component. Contract: the lexing rules documented on `Clever.Syntax.Tok`.

Implementation notes (refinements of the contract):
* Columns count Unicode code points; a tab counts as one column. `\r` is ordinary whitespace,
  so CRLF files lex like LF files.
* No two `newline` tokens are ever adjacent: line breaks separated only by whitespace and
  comments collapse into one token (positioned at the first line break).
* Integer literal: the maximal run of `[0-9A-Za-z_]` starting at a digit is one literal. It is
  split into an optional base prefix (`0x`/`0X`, `0b`/`0B`), digits (with `_` only *between*
  digits) and a suffix that must be exactly `u8 u16 u32 u64 u128`. Anything else is an error
  ("invalid digit", "invalid suffix", ...). So `0xFFu8` is fine but `12abc` is rejected.
-/

namespace Clever.Syntax.Lexer

/-- Lexer state: the source as an array of code points and the current location. -/
structure LState where
  src   : Array Char
  i     : Nat := 0
  line  : Nat := 1
  col   : Nat := 1
  toks  : Array Token := #[]

namespace LState

@[inline] def peek (s : LState) (k : Nat := 0) : Option Char := s.src[s.i + k]?

@[inline] def pos (s : LState) : Pos := ⟨s.line, s.col⟩

/-- Consume one character, tracking line and column. -/
@[inline] def adv (s : LState) : LState :=
  match s.src[s.i]? with
  | some '\n' => { s with i := s.i + 1, line := s.line + 1, col := 1 }
  | some _ => { s with i := s.i + 1, col := s.col + 1 }
  | none => s

/-- Consume `n` characters. -/
def advN (s : LState) : Nat → LState
  | 0 => s
  | n + 1 => (s.adv).advN n

/-- Consume characters until index `j` (exclusive). -/
partial def advTo (s : LState) (j : Nat) : LState :=
  if s.i < j && s.i < s.src.size then (s.adv).advTo j else s

/-- Append a token that started at `p` and ends at the current position. -/
def push (s : LState) (t : Tok) (p : Pos) : LState :=
  { s with toks := s.toks.push { tok := t, pos := p, stop := s.pos } }

def lastIsNewline (s : LState) : Bool :=
  match s.toks.back? with
  | some t => t.tok == .newline
  | none => false

/-- Emit a newline token at `p` (stop = `stopP`) unless the previous token is a newline. -/
def pushNewline (s : LState) (p stopP : Pos) : LState :=
  if s.lastIsNewline then s
  else { s with toks := s.toks.push { tok := .newline, pos := p, stop := stopP } }

end LState

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'
def isHSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Index one past the end of the identifier-character run starting at `j`. -/
partial def wordEnd (src : Array Char) (j : Nat) : Nat :=
  match src[j]? with
  | some c => if isIdentChar c then wordEnd src (j + 1) else j
  | none => j

def suffixOf? : String → Option IntSuffix
  | "u8" => some .u8 | "u16" => some .u16 | "u32" => some .u32 | "u64" => some .u64
  | "u128" => some .u128 | _ => none

/-- Decode an integer literal's text (the whole `[0-9A-Za-z_]` run). -/
def decodeInt (p : Pos) (text : String) : Except String (Nat × Option IntSuffix) := do
  let cs := text.toList
  let (base, body, prefixStr) : Nat × List Char × String :=
    match cs with
    | '0' :: 'x' :: r => (16, r, "0x") | '0' :: 'X' :: r => (16, r, "0X")
    | '0' :: 'b' :: r => (2, r, "0b") | '0' :: 'B' :: r => (2, r, "0B")
    | r => (10, r, "")
  -- digit run: hex digits for base 16, decimal digits otherwise (binary is validated below
  -- so `0b102` reports a bad digit instead of a bad suffix)
  let isRunChar (c : Char) : Bool :=
    c == '_' || (if base == 16 then (hexVal? c).isSome else c.isDigit)
  let digits := body.takeWhile isRunChar
  let rest := String.ofList (body.drop digits.length)
  if digits.all (· == '_') then
    Pos.throwAt p s!"expected digits after `{prefixStr}` in integer literal `{text}`"
  if digits.head? == some '_' || digits.getLast? == some '_' then
    Pos.throwAt p s!"`_` in integer literal `{text}` must be between digits"
  let mut v := 0
  for c in digits do
    if c != '_' then
      let d := (hexVal? c).getD 0
      if d ≥ base then
        Pos.throwAt p s!"invalid digit `{c}` in binary literal `{text}`"
      v := v * base + d
  if rest.isEmpty then return (v, none)
  match suffixOf? rest with
  | some suf => return (v, some suf)
  | none =>
    Pos.throwAt p
      s!"invalid suffix `{rest}` on integer literal `{text}` (expected u8, u16, u32, u64 or u128)"

def sliceStr (src : Array Char) (a b : Nat) : String :=
  String.ofList (src.extract a b).toList

/-- Lex an integer literal starting at the current position (a digit). -/
def lexNumber (s : LState) : Except String LState := do
  let p := s.pos
  let j := wordEnd s.src s.i
  let text := sliceStr s.src s.i j
  let (v, suf) ← decodeInt p text
  let s := s.advTo j
  return s.push (.intLit v suf text) p

/-- Lex an identifier or keyword. -/
def lexWord (s : LState) : LState :=
  let p := s.pos
  let j := wordEnd s.src s.i
  let w := sliceStr s.src s.i j
  let s' := s.advTo j
  match Keyword.ofString? w with
  | some k => s'.push (.kw k) p
  | none => s'.push (.ident w) p

/-- Operators and punctuation, longest first. -/
def operators : List (String × Tok) :=
  [ ("+%=", .plusWrapEq), ("-%=", .minusWrapEq), ("*%=", .starWrapEq),
    ("<<=", .shlEq), (">>=", .shrEq),
    ("+%", .plusWrap), ("-%", .minusWrap), ("*%", .starWrap),
    ("+=", .plusEq), ("-=", .minusEq), ("*=", .starEq), ("/=", .slashEq), ("%=", .percentEq),
    ("&=", .ampEq), ("|=", .pipeEq), ("^=", .caretEq),
    ("<<", .shl), (">>", .shr), ("<=", .le), (">=", .ge), ("==", .eqEq), ("!=", .bangEq),
    ("&&", .andAnd), ("||", .orOr), ("->", .arrow),
    ("+", .plus), ("-", .minus), ("*", .star), ("/", .slash), ("%", .percent),
    ("&", .amp), ("|", .pipe), ("^", .caret), ("~", .tilde),
    ("<", .lt), (">", .gt), ("=", .assign), ("!", .bang),
    ("(", .lparen), (")", .rparen), ("{", .lbrace), ("}", .rbrace),
    ("[", .lbracket), ("]", .rbracket),
    (",", .comma), (":", .colon), (";", .semi), (".", .dot) ]

def matchesAt (src : Array Char) (i : Nat) (op : String) : Bool :=
  (op.toList.zipIdx).all fun (c, k) => src[i + k]? == some c

/-- Skip the body of a (nestable) block comment; `s` is just past an opening `/*`. -/
partial def skipBlockBody (p : Pos) (s : LState) (depth : Nat) (nl : Bool) :
    Except String (LState × Bool) :=
  match s.peek with
  | none => Pos.throwAt p "unterminated block comment"
  | some c =>
    if c == '*' && s.peek 1 == some '/' then
      if depth ≤ 1 then .ok (s.advN 2, nl) else skipBlockBody p (s.advN 2) (depth - 1) nl
    else if c == '/' && s.peek 1 == some '*' then skipBlockBody p (s.advN 2) (depth + 1) nl
    else skipBlockBody p s.adv depth (nl || c == '\n')

/-- Skip to the end of the current line (not consuming the `\n`). -/
partial def skipLineComment (s : LState) : LState :=
  match s.peek with
  | some '\n' | none => s
  | some _ => skipLineComment s.adv

/-- Main loop. Tail-recursive so long files do not grow the stack. -/
partial def go (s : LState) : Except String (Array Token) :=
  match s.peek with
  | none => .ok (s.push .eof s.pos).toks
  | some c =>
    if c == '\n' then
      let p := s.pos
      let s' := s.adv
      go (s'.pushNewline p s'.pos)
    else if isHSpace c then go s.adv
    else if c == '/' && s.peek 1 == some '/' then go (skipLineComment s)
    else if c == '/' && s.peek 1 == some '*' then
      let p := s.pos
      match skipBlockBody p (s.advN 2) 1 false with
      | .ok (s', nl) => go (if nl then s'.pushNewline p s'.pos else s')
      | .error e => .error e
    else if c.isDigit then
      match lexNumber s with
      | .ok s' => go s'
      | .error e => .error e
    else if isIdentStart c then go (lexWord s)
    else
      match operators.find? (fun (op, _) => matchesAt s.src s.i op) with
      | some (op, t) =>
        let p := s.pos
        go ((s.advN op.length).push t p)
      | none =>
        let shown := if c.toNat < 32 || c.toNat == 127 then s!"U+{c.toNat}" else c.toString
        .error (s.pos.errorAt s!"unexpected character `{shown}`")

/-- Tokenize a whole `.clv` source file.

* Returns the tokens in source order; the last token is always `Tok.eof`.
* Every token carries its 1-based start `pos` (and `stop`, one past its last character).
* Errors (unterminated block comment, bad character, malformed literal or suffix) are reported
  as `"line:col: message"` (see `Pos.errorAt`). -/
def tokenize (src : String) : Except String (Array Token) :=
  go { src := src.toList.toArray }

end Clever.Syntax.Lexer
