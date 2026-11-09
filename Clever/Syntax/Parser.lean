import Clever.Syntax.Token
import Clever.Syntax.AST
import Clever.Syntax.Lexer

/-!
# Clever.Syntax.Parser — tokens → surface AST

Owner: lexer/parser component. Recursive descent with precedence climbing (`BinOp.prec`);
newline handling as documented on `Clever.Syntax.Tok`.

## Newlines (Kotlin style)
The parser keeps a flag "newlines are insignificant". It is set inside `(...)`, `[...]` and
`Array<...>`, and cleared again inside `{...}` (blocks and `when` bodies), so a block nested in
a call argument is newline-sensitive again. Where newlines are significant they terminate a
statement / declaration, except:
* after a binary operator, `=`, compound assignment, `->`, `,` and an opening bracket;
* before a binary operator that cannot start an expression (every binary operator except
  `-`, so `a\n- b` is two statements, as in Kotlin, while `a\n+% b` and `a\n&& b` continue);
* before `.` (method / field chains), before `else` (unless it is a `when` arm `else ->`) and
  before `proof by` of a law;
* between `)` and the body of `if`/`for`/`fun`, and between `when` and `{`.
`;` may also separate statements and declarations.

## Positions
Every node gets the `Pos` of its first token: binary/postfix nodes take the position of their
left operand, `ifE` the position of `if`, a declaration the position of its first keyword
(`export`/`extern` included), `Stmt.assign` the position of its target. A parenthesised
expression is returned as the inner node (no extra node), so `(a)` itself has the position
of `a`, but `(a) + b` has the position of `(`.

## Accepted sugar beyond BRIEF.md
* `if`/`for`/`when`-arm bodies may be a single statement instead of a block (`if (c) return x`);
  non-expression statements are wrapped in a one-statement `Expr.block`.
* Trailing commas in parameter, field, argument and array lists; `[]` (empty array literal).
* `law name: claim` (no parameter list) means `law name(): claim`.
* `when` arms may be separated by newlines, `;` or just juxtaposed (`when { a -> 1  else -> 2 }`).
* `data` fields may be declared `var` (sets `FieldDecl.mutable`; Elab rejects it in v0).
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

/-- Expect the `>` closing a type-argument list, splitting `>>`, `>=` and `>>=`. -/
def expectCloseAngle (what : String) : P Unit := do
  let t ← peek
  let replace (nt : Tok) : P Unit := modify fun s =>
    let nt' : Token := { tok := nt, pos := ⟨t.pos.line, t.pos.col + 1⟩, stop := t.stop }
    { s with toks := s.toks.set! s.i nt' }
  match t.tok with
  | .gt => bump_
  | .shr => replace .gt
  | .ge => replace .assign
  | .shrEq => replace .ge
  | _ => expected what

/-- Parse `item, item, ... close` (the opener already consumed; trailing comma allowed).
Run it with newlines insignificant. -/
def commaList {α : Type} (close : Tok) (item : P α) : P (List α) := do
  let mut acc : Array α := #[]
  repeat
    if (← peekTok) == close then break
    acc := acc.push (← item)
    let t ← peek
    if t.tok == .comma then bump_
    else if t.tok == close then break
    else failAt t.pos s!"expected `,` or {close.describe}, got {t.tok.describe}"
  bump_
  return acc.toList

def binOpOf : Tok → Option BinOp
  | .plus => some .add | .minus => some .sub | .star => some .mul
  | .plusWrap => some .addWrap | .minusWrap => some .subWrap | .starWrap => some .mulWrap
  | .slash => some .div | .percent => some .rem
  | .amp => some .band | .pipe => some .bor | .caret => some .bxor
  | .shl => some .shl | .shr => some .shr
  | .eqEq => some .eq | .bangEq => some .ne
  | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | .andAnd => some .and | .orOr => some .or
  | _ => none

/-- Assignment operators: `=` gives `some none`, `op=` gives `some (some op)`. -/
def assignOpOf : Tok → Option (Option BinOp)
  | .assign => some none
  | .plusEq => some (some .add) | .minusEq => some (some .sub) | .starEq => some (some .mul)
  | .slashEq => some (some .div) | .percentEq => some (some .rem)
  | .plusWrapEq => some (some .addWrap) | .minusWrapEq => some (some .subWrap)
  | .starWrapEq => some (some .mulWrap)
  | .ampEq => some (some .band) | .pipeEq => some (some .bor) | .caretEq => some (some .bxor)
  | .shlEq => some (some .shl) | .shrEq => some (some .shr)
  | _ => none

def canStartExpr : Tok → Bool
  | .ident _ | .intLit .. | .kw .true | .kw .false | .kw .if | .kw .when
  | .lparen | .lbracket | .lbrace | .minus | .bang | .tilde => true
  | _ => false

/-- The next binary operator and its token index, looking past newlines when the operator
cannot start an expression (all but `-`). -/
def peekBinOp : P (Option (BinOp × Nat)) := do
  let t ← peek
  let s ← get
  match binOpOf t.tok with
  | some op => return some (op, s.i)
  | none =>
    if t.tok == .newline then
      let j := skipNlFrom s s.i
      match binOpOf (tokAt s j).tok with
      | some op => return (if op == .sub then none else some (op, j))
      | none => return none
    else return none

/-- Convert a parsed expression to an assignment target. -/
def toLValue : Expr → Option LValue
  | .ident p n => some (.var p n)
  | .index p a i => (toLValue a).map (.index p · i)
  | .field p r n => (toLValue r).map (.field p · n)
  | _ => none

/-! ## Types and parameters -/

def parseArrayLen : P ArrayLen := do
  let t ← peek
  match t.tok with
  | .intLit v _ _ => bump_; return .lit v
  | .ident n => bump_; return .name t.pos n
  | _ => expected "an array length (an integer literal or a constant name)"

partial def parseType : P TypeExpr := do
  let t ← peek
  match t.tok with
  | .ident "Array" =>
    bump_
    let lt ← peek
    if lt.tok != .lt then
      failAt lt.pos s!"expected `<` after `Array` (write `Array<T, N>`), got {lt.tok.describe}"
    bump_
    withNl true do
      let elem ← parseType
      expect_ .comma "`,` and the length in `Array<T, N>`"
      let len ← parseArrayLen
      expectCloseAngle "`>` to close `Array<T, N>`"
      return .array t.pos elem len
  | .ident n => bump_; return .named t.pos n
  | .amp | .andAnd =>
    failAt t.pos "borrow types (`&T`, `&mut T`) are only allowed on function parameters"
  | _ => expected "a type"

def parseParam : P Param := do
  let (p, name) ← expectIdent "a parameter name"
  expect_ .colon s!"`:` and a type after parameter `{name}`"
  let t ← peek
  let mode : BorrowKind ← match t.tok with
    | .amp =>
      bump_
      if (← peekTok) == .kw .mut then bump_; pure .refMut else pure .ref
    | .andAnd => failAt t.pos "`&&`: a parameter cannot borrow a borrow"
    | _ => pure .own
  let ty ← parseType
  return { pos := p, name, mode, ty }

def parseParams : P (List Param) := do
  expect_ .lparen "`(` and the parameter list"
  withNl true (commaList .rparen parseParam)

/-! ## Expressions and statements -/

mutual

partial def parseExpr : P Expr := parseBin 1

/-- Precedence climbing: parse operators with `prec ≥ minPrec` (all left-associative). -/
partial def parseBin (minPrec : Nat) : P Expr := do
  let start := (← peek).pos
  let mut lhs ← parseUnary
  repeat
    match ← peekBinOp with
    | some (op, j) =>
      if op.prec < minPrec then break
      jumpTo (j + 1)
      skipNls
      let rhs ← parseBin (op.prec + 1)
      lhs := .binary start op lhs rhs
    | none => break
  return lhs

partial def parseUnary : P Expr := do
  let t ← peek
  let op? : Option UnOp := match t.tok with
    | .minus => some .neg | .bang => some .not | .tilde => some .bnot | _ => none
  match op? with
  | some op =>
    bump_
    let a ← parseUnary
    return .unary t.pos op a
  | none => parsePostfix

partial def parsePostfix : P Expr := do
  let start := (← peek).pos
  let mut e ← parsePrimary
  repeat
    let t ← peek
    match t.tok with
    | .dot => bump_; e ← parseMember start e
    | .lbracket =>
      bump_
      let idx ← withNl true do
        let x ← parseExpr
        expect_ .rbracket "`]` to close the index"
        pure x
      e := .index start e idx
    | .newline =>
      let (t2, j) ← peekPastNl
      if t2.tok == .dot then
        jumpTo (j + 1)
        e ← parseMember start e
      else break
    | _ => break
  return e

/-- After `recv.`: a field read or a method call (`start` = first token of `recv`). -/
partial def parseMember (start : Pos) (recv : Expr) : P Expr := do
  let t ← peek
  if t.tok == .dot then
    failAt t.pos "`..` ranges are not supported; write `lo until hi`"
  let (_, name) ← expectIdent "a field or method name after `.`"
  if (← peekTok) == .lparen then
    let args ← parseArgs
    return .methodCall start recv name args
  return .field start recv name

partial def parseArgs : P (List Arg) := do
  expect_ .lparen "`(`"
  withNl true (commaList .rparen parseArg)

partial def parseArg : P Arg := do
  let t ← peek
  let s ← get
  match t.tok with
  | .ident n =>
    let j := skipNlFrom s (s.i + 1)
    if (tokAt s j).tok == .assign then
      jumpTo (j + 1)
      let v ← parseExpr
      return .mk t.pos (some n) v
    let v ← parseExpr
    return .mk t.pos none v
  | _ =>
    let v ← parseExpr
    return .mk t.pos none v

partial def parsePrimary : P Expr := do
  let t ← peek
  match t.tok with
  | .intLit v suf _ => bump_; return .intLit t.pos v suf
  | .kw .true => bump_; return .boolLit t.pos true
  | .kw .false => bump_; return .boolLit t.pos false
  | .ident n =>
    bump_
    if (← peekTok) == .lparen then
      let args ← parseArgs
      return .call t.pos n args
    return .ident t.pos n
  | .lparen =>
    bump_
    withNl true do
      if (← peekTok) == .rparen then
        bump_
        return .unitLit t.pos
      let e ← parseExpr
      expect_ .rparen s!"`)` to close the `(` at {t.pos}"
      return e
  | .lbracket =>
    bump_
    withNl true (parseArrayRest t.pos)
  | .kw .if => parseIf
  | .kw .when => parseWhen
  | .lbrace =>
    let (p, ss) ← parseBlock
    return .block p ss
  | _ => expected "an expression"

/-- After `[`: `]`, `e; N]` or `e1, e2, ...]`. -/
partial def parseArrayRest (p : Pos) : P Expr := do
  if (← peekTok) == .rbracket then
    bump_
    return .arrayLit p []
  let first ← parseExpr
  if (← peekTok) == .semi then
    bump_
    let n ← parseArrayLen
    expect_ .rbracket "`]` to close `[e; N]`"
    return .arrayRepeat p first n
  let mut elems := #[first]
  repeat
    let t ← peek
    match t.tok with
    | .comma =>
      bump_
      if (← peekTok) == .rbracket then
        bump_
        break
      elems := elems.push (← parseExpr)
    | .rbracket => bump_; break
    | _ => failAt t.pos s!"expected `,` or `]` in array literal, got {t.tok.describe}"
  return .arrayLit p elems.toList

/-- `( expr )` after `if`. -/
partial def parseCond (what : String) : P Expr := do
  expect_ .lparen s!"`(` after `{what}`"
  withNl true do
    let c ← parseExpr
    expect_ .rparen s!"`)` to close the `{what}` condition"
    pure c

/-- Is the next token an `else` that belongs to an `if` (not a `when` arm `else ->`)?
Consumes it if so. -/
partial def atElse : P Bool := do
  let t ← peek
  let s ← get
  let j := if t.tok == .newline then skipNlFrom s s.i else s.i
  if (tokAt s j).tok == .kw .else && (tokAt s (skipNlFrom s (j + 1))).tok != .arrow then
    jumpTo (j + 1)
    return true
  return false

partial def parseIf : P Expr := do
  let t ← bump
  let c ← parseCond "if"
  skipNls
  let thenB ← parseBranch
  if ← atElse then
    skipNls
    let elseB ← parseBranch
    return .ifE t.pos c thenB (some elseB)
  return .ifE t.pos c thenB none

/-- A branch body: a block, or a single statement (an expression statement yields the
expression itself; any other statement is wrapped in a one-statement block). -/
partial def parseBranch : P Expr := do
  if (← peekTok) == .lbrace then
    let (p, ss) ← parseBlock
    return .block p ss
  let st ← parseStmt
  match st with
  | .expr _ e => return e
  | st => return .block st.pos [st]

partial def parseWhen : P Expr := do
  let t ← bump
  let n ← peek
  if n.tok == .lparen then
    failAt n.pos "`when` with a subject (`when (x) { ... }`) is not supported in v0; \
      write `when { cond -> ... }`"
  skipNls
  let ob ← expect .lbrace "`{` after `when`"
  withNl false do
    let mut arms : Array WhenArm := #[]
    let mut elseB : Option Expr := none
    repeat
      skipSeps
      let a ← peek
      if a.tok == .rbrace then
        bump_
        break
      if a.tok == .eof then
        failAt a.pos s!"expected `}` to close the `when` opened at {ob.pos}, got end of file"
      if a.tok == .kw .else then
        if elseB.isSome then failAt a.pos "duplicate `else` arm in `when`"
        bump_
        expect_ .arrow "`->` after `else`"
        skipNls
        elseB := some (← parseBranch)
      else
        if elseB.isSome then failAt a.pos "the `else` arm must be the last arm of `when`"
        let c ← parseExpr
        expect_ .arrow "`->` after the `when` condition"
        skipNls
        let b ← parseBranch
        arms := arms.push (.mk a.pos c b)
    return .whenE t.pos arms.toList elseB

/-- `{ stmts }`. Returns the position of `{` and the statements. -/
partial def parseBlock : P (Pos × List Stmt) := do
  let ob ← expect .lbrace "`{`"
  withNl false do
    let mut ss : Array Stmt := #[]
    repeat
      skipSeps
      let t ← peek
      if t.tok == .rbrace then
        bump_
        break
      if t.tok == .eof then
        failAt t.pos s!"expected `}` to close the block opened at {ob.pos}, got end of file"
      ss := ss.push (← parseStmt)
      let n ← peek
      match n.tok with
      | .newline | .semi | .rbrace | .eof => pure ()
      | _ => failAt n.pos s!"expected a newline, `;` or `}` after the statement, got \
          {n.tok.describe}"
    return (ob.pos, ss.toList)

partial def parseStmt : P Stmt := do
  let t ← peek
  match t.tok with
  | .kw .val => parseBinding false
  | .kw .var => parseBinding true
  | .kw .for => parseFor
  | .kw .return =>
    bump_
    if canStartExpr (← peekTok) then
      let e ← parseExpr
      return .ret t.pos (some e)
    return .ret t.pos none
  | _ =>
    let e ← parseExpr
    let n ← peek
    match assignOpOf n.tok with
    | some op =>
      let some lv := toLValue e
        | failAt e.pos "invalid assignment target (expected a variable, `a[i]` or `r.f`)"
      bump_
      skipNls
      let v ← parseExpr
      return .assign t.pos lv op v
    | none => return .expr t.pos e

/-- `val x[: T] = e` / `var x[: T] = e`. -/
partial def parseBinding (mutable : Bool) : P Stmt := do
  let t ← bump
  let kw := if mutable then "var" else "val"
  let (_, name) ← expectIdent s!"a variable name after `{kw}`"
  let ty ← if (← peekTok) == .colon then bump_; some <$> parseType else pure none
  expect_ .assign s!"`=` and an initial value for `{name}`"
  skipNls
  let init ← parseExpr
  return if mutable then .varDecl t.pos name ty init else .valDecl t.pos name ty init

/-- `for (i[: T] in lo until hi) body`. -/
partial def parseFor : P Stmt := do
  let t ← bump
  expect_ .lparen "`(` after `for`"
  let (v, ty, lo, hi) ← withNl true do
    let (_, v) ← expectIdent "a loop variable name"
    let ty ← if (← peekTok) == .colon then bump_; some <$> parseType else pure none
    expect_ (.kw .in) "`in`"
    let lo ← parseExpr
    expect_ (.kw .until) "`until` (loops are written `for (i in lo until hi)`)"
    let hi ← parseExpr
    expect_ .rparen "`)` to close the `for` header"
    pure (v, ty, lo, hi)
  skipNls
  let body ← if (← peekTok) == .lbrace then (·.2) <$> parseBlock
    else do let st ← parseStmt; pure [st]
  return .forRange t.pos v ty lo hi body

end

/-! ## Declarations -/

def parseConst : P ConstDecl := do
  let t ← bump
  let (_, name) ← expectIdent "a constant name"
  expect_ .colon s!"`:` and a type after `const {name}` (constants need a type)"
  let ty ← parseType
  expect_ .assign s!"`=` and a value for `const {name}`"
  skipNls
  let value ← parseExpr
  return { pos := t.pos, name, ty, value }

def parseField : P FieldDecl := do
  let t ← peek
  let mutable ← match t.tok with
    | .kw .val => pure false
    | .kw .var => pure true
    | .ident n => failAt t.pos s!"expected `val` before record field `{n}` (write `val {n}: T`)"
    | _ => expected "a record field (`val name: T`)"
  bump_
  let (_, name) ← expectIdent "a field name"
  expect_ .colon s!"`:` and a type after field `{name}`"
  let ty ← parseType
  return { pos := t.pos, name, ty, mutable }

def parseData : P DataDecl := do
  let t ← bump
  let (_, name) ← expectIdent "a record name after `data`"
  expect_ .lparen s!"`(` and the field list (`data {name}(val f: T, ...)`)"
  let fields ← withNl true (commaList .rparen parseField)
  return { pos := t.pos, name, fields }

/-- `fun name(params)[: T] body` (`fun` not yet consumed; `start` = first keyword). -/
def parseFun (start : Pos) (isExport isExtern : Bool) : P FunDecl := do
  let after := if isExport then "after `export`" else if isExtern then "after `extern`" else ""
  expect_ (.kw .fun) s!"`fun` {after}"
  let (_, name) ← expectIdent "a function name"
  let params ← parseParams
  let ret ← if (← peekTok) == .colon then bump_; some <$> parseType else pure none
  let (n, j) ← peekPastNl
  if isExtern then
    if n.tok == .lbrace || n.tok == .assign then
      failAt n.pos s!"`extern fun {name}` cannot have a body"
    return { pos := start, name, params, ret, body := .none, isExport, isExtern }
  let body ← match n.tok with
    | .assign =>
      jumpTo (j + 1)
      skipNls
      let e ← parseExpr
      pure (FunBody.expr e)
    | .lbrace =>
      jumpTo j
      let (p, ss) ← parseBlock
      pure (FunBody.block p ss)
    | _ => failAt n.pos s!"expected `=` or `{"{"}` to start the body of `{name}`, got \
        {n.tok.describe}"
  return { pos := start, name, params, ret, body, isExport, isExtern }

def parseLaw : P LawDecl := do
  let t ← bump
  let (_, name) ← expectIdent "a law name"
  let params ← if (← peekTok) == .lparen then parseParams else pure []
  expect_ .colon s!"`:` and the claim (`law {name}(params): <Bool expression>`)"
  skipNls
  let claim ← parseExpr
  let (n, j) ← peekPastNl
  match n.tok with
  | .proofText txt =>
    jumpTo (j + 1)
    if txt.isEmpty then failAt n.pos "expected Lean tactics after `proof by`"
    return { pos := t.pos, name, params, claim, proof := some txt, proofPos := n.pos }
  | _ => return { pos := t.pos, name, params, claim }

def parseDecl : P Decl := do
  let t ← peek
  match t.tok with
  | .kw .const => return .const (← parseConst)
  | .kw .data => return .data (← parseData)
  | .kw .fun => return .func (← parseFun t.pos false false)
  | .kw .export => bump_; return .func (← parseFun t.pos true false)
  | .kw .extern => bump_; return .func (← parseFun t.pos false true)
  | .kw .law => return .law (← parseLaw)
  | .kw .val | .kw .var =>
    failAt t.pos "top-level `val`/`var` is not supported; use `const NAME: T = value`"
  | .proofText _ => failAt t.pos "`proof by` must directly follow the claim of a `law`"
  | _ => expected "a declaration (`const`, `data`, `fun`, `export fun`, `extern fun` or `law`)"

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
