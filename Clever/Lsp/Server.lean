import Lean.Data.Json
import Clever.Driver
import Clever.Core.Effects
import Clever.Proof.Key
import Clever.Fmt.Format

/-!
# Clever.Lsp.Server — `clever lsp` (SPEC-v3 §7.6)

A Language Server Protocol server over stdin/stdout (JSON-RPC 2.0 with `Content-Length`
framing), written with `Lean.Json`. Documents are synchronised in full
(`textDocumentSync = 1`). Supported:

* `initialize`, `initialized`, `shutdown`, `exit`;
* `textDocument/didOpen|didChange|didClose` → `textDocument/publishDiagnostics`: the first
  error of the parser, Elab, the ownership and move checks and effect checking (the
  compiler stops at the first error), with the range of the token it points at;
* `textDocument/hover`: on a name, its Core type (locals, constants); on a function (a call
  or its declaration) its signature, contract clauses, inferred effect set and the status
  of each of its laws in the last `clever prove` manifest (`F.proofs.json`); on any other
  expression start, the Core type of the expression;
* `textDocument/definition`: the declaration of a local, constant or function, also in
  another file of the document's package build (SPEC-v3 §8.1);
* `textDocument/documentSymbol`: the top-level declarations.

Hover and definition come from the position index Elab records when asked
(`Core.Index`, `Driver.frontendWith`); when the program does not elaborate, only the
diagnostic and the symbols are available.

Positions: LSP lines are 0-based and characters are UTF-16 code units; Clever positions are
1-based lines and code-point columns. The conversion uses the line's text.

Owner: `script`.
-/

namespace Clever.Lsp

open Lean

/-! ## Framing -/

/-- Read exactly `n` bytes (fewer at end of input). -/
partial def readExact (h : IO.FS.Stream) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  let chunk ← h.read (USize.ofNat (n - acc.size))
  if chunk.isEmpty then return acc
  readExact h n (acc ++ chunk)

def trimCrLf (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse

/-- One message, or `none` at end of input. -/
partial def readMessage (h : IO.FS.Stream) : IO (Option Json) := do
  let mut len : Option Nat := none
  repeat
    let line ← h.getLine
    if line.isEmpty then return none
    let l := trimCrLf line
    if l.isEmpty then break
    let pre := "Content-Length:"
    if l.startsWith pre then
      len := (String.ofList ((l.toList.drop pre.length).filter (· != ' '))).toNat?
  let some n := len | return none
  let bytes ← readExact h n
  match String.fromUTF8? bytes with
  | none => return none
  | some s =>
    match Json.parse s with
    | .ok j => return some j
    | .error _ => return some Json.null

def writeMessage (h : IO.FS.Stream) (j : Json) : IO Unit := do
  let b := j.compress.toUTF8
  h.putStr s!"Content-Length: {b.size}\r\n\r\n"
  h.write b
  h.flush

/-! ## Positions -/

def linesOf (text : String) : Array String := (text.splitOn "\n").toArray

/-- UTF-16 offset of 1-based code-point column `col` on `line`. -/
def utf16Of (line : String) (col : Nat) : Nat :=
  (line.toList.take (col - 1)).foldl (fun n c => n + (if c.toNat > 0xFFFF then 2 else 1)) 0

/-- 1-based code-point column of UTF-16 offset `ch` on `line`. -/
def colOf (line : String) (ch : Nat) : Nat := Id.run do
  let mut u := 0
  let mut col := 1
  for c in line.toList do
    if u ≥ ch then break
    u := u + (if c.toNat > 0xFFFF then 2 else 1)
    col := col + 1
  return col

def lspPos (ls : Array String) (p : Pos) : Json :=
  let line := ls[p.line - 1]?.getD ""
  Json.mkObj [("line", toJson (p.line - 1)), ("character", toJson (utf16Of line p.col))]

def lspRange (ls : Array String) (a b : Pos) : Json :=
  Json.mkObj [("start", lspPos ls a), ("end", lspPos ls b)]

/-- The token of `toks` that covers `p` (an identifier is preferred at its end). -/
def tokenAt (toks : Array Syntax.Token) (p : Pos) : Option Syntax.Token :=
  let inside (t : Syntax.Token) : Bool :=
    !Pos.lt p t.pos && (Pos.lt p t.stop || (p == t.stop && t.tok matches .ident _))
  toks.toList.reverse.find? fun t =>
    inside t && !(t.tok matches .newline) && !(t.tok matches .eof)

/-! ## Documents and analysis -/

/-- The result of analysing one document. -/
structure Analysis where
  /-- The main text (as the editor has it). -/
  text : String
  /-- The text the compiler saw: imports expanded and appended after the main text. -/
  full : String
  /-- Imported regions of `full`: first line (1-based) and file path. -/
  regions : List (Nat × String) := []
  mainLines : Nat
  core : Option Core.Program := none
  index : Array Core.Index.Entry := #[]
  error : Option String := none
  toks : Array Syntax.Token := #[]
  ast : Option Syntax.Program := none
  path : String

def pathOfUri (uri : String) : String :=
  let s := if uri.startsWith "file://" then String.ofList (uri.toList.drop 7) else uri
  -- minimal percent-decoding (spaces)
  s.replace "%20" " "

def uriOfPath (p : String) : String := "file://" ++ p.replace " " "%20"

/-- The text the compiler sees for a document: the editor's text, or, for a file of a
package build (SPEC-v3 §8.1), the combined source of its build with the editor's text in
place of the file's (the entry file comes first in a combined source, `Pkg.Load.combine`),
and the line ranges of the build's other files. -/
def expand (path text : String) : IO (String × List (Nat × String)) := do
  let disk ← try IO.FS.readFile path catch _ => pure text
  let combined ← try Driver.loadSource path catch _ => pure disk
  if !Pkg.isCombined combined || !combined.startsWith disk then return (text, [])
  let full := text ++ String.ofList (combined.toList.drop disk.length)
  let (segs, _) := Pkg.segments full
  return (full, segs.filterMap fun s => if s.isEntry then none else some (s.start, s.path))

def analyze (path text : String) : IO Analysis := do
  let (full, regions) ← expand path text
  let mainLines := (text.splitOn "\n").length
  let toks := (Syntax.Lexer.tokenize (Fmt.hideImports text)).toOption.getD #[]
  let ast := (Driver.parse full).toOption
  match Driver.frontendWith full true with
  | .ok (core, ix) =>
    return { text, full, regions, mainLines, core := some core, index := ix, toks, ast, path }
  | .error e =>
    return { text, full, regions, mainLines, error := some e, toks, ast, path }

/-- Split `"L:C: msg"` into a position and the message. -/
def splitError (e : String) : Option Pos × String :=
  match e.splitOn ":" with
  | l :: c :: rest =>
    match l.toNat?, c.toNat? with
    | some l, some c => (some ⟨l, c⟩, (":".intercalate rest).trimAscii.toString)
    | _, _ => (none, e)
  | _ => (none, e)

def diagnostics (a : Analysis) : Json :=
  let ls := linesOf a.text
  match a.error with
  | none => Json.arr #[]
  | some e =>
    let (p?, msg) := splitError e
    let (rng, msg) := match p? with
      | some p =>
        if p.line ≤ a.mainLines then
          let stop := match a.toks.find? (fun (t : Syntax.Token) => t.pos == p) with
            | some t => if t.stop.line == p.line && Pos.lt p t.stop then t.stop else ⟨p.line, p.col + 1⟩
            | none => ⟨p.line, p.col + 1⟩
          (lspRange ls p stop, msg)
        else
          (lspRange ls ⟨1, 1⟩ ⟨1, 1⟩, s!"in an imported file, line {p.line}: {msg}")
      | none => (lspRange ls ⟨1, 1⟩ ⟨1, 1⟩, msg)
    Json.arr #[Json.mkObj [("range", rng), ("severity", toJson (1 : Nat)),
                           ("source", "clever"), ("message", toJson msg)]]

/-! ## Hover -/

/-- The source lines of the contract clauses of the function declared at `p`. -/
def contractLines (text : String) (p : Pos) : List String := Id.run do
  let ls := linesOf text
  let mut out := #[]
  let mut i := p.line  -- the line after the header (0-based index = p.line)
  while i < ls.size do
    let t := ls[i]!.trimAscii.toString
    if t.startsWith "requires" || t.startsWith "ensures" || t.startsWith "decreases" then
      out := out.push t
      i := i + 1
    else if t.startsWith "proof by" || (out.size > 0 && !t.isEmpty && ls[i]!.startsWith "    ") then
      i := i + 1
    else break
  return out.toList

def renderParams (ps : List Core.Param) : String :=
  ", ".intercalate (ps.map fun q =>
    let m := match q.mode with
      | .own => "" | .ref => "&" | .refMut => "&mut "
    s!"{q.name}: {m}{q.ty}")

/-- Laws of the manifest `F.proofs.json` next to the file, if there is one. -/
def manifestEntries (path : String) : IO (Option (List Proof.Entry)) := do
  let m := (if path.endsWith ".clv" then (path.dropEnd 4).toString else path) ++ ".proofs.json"
  try
    let text ← IO.FS.readFile m
    return some (Proof.parseManifest text).2
  catch _ => return none

def funHover (a : Analysis) (core : Core.Program) (name : String) : IO (Option String) := do
  let some f := core.funcs.find? (·.name == name) | return none
  let kw := if f.isPartial then "partial fun" else if f.isExtern then "extern fun"
    else if f.isExport then "export fun" else "fun"
  let sig := s!"{kw} {name}({renderParams f.params}): {f.ret}"
  let contracts := if f.pos.line ≤ a.mainLines then contractLines a.text f.pos else []
  let effLine := ((Core.Effects.render { core with funcs := [f] }).splitOn "\n").headD ""
  let effs := match effLine.splitOn ": " with
    | [_, e] => e
    | _ => effLine
  let mentions (l : Core.Law) : Bool :=
    let line := (linesOf a.full)[l.pos.line - 1]?.getD ""
    (line.splitOn (name ++ "(")).length > 1
  let laws := core.laws.filter mentions
  let entries ← manifestEntries a.path
  let status (law : String) : String :=
    match entries with
    | none => "no manifest (run `clever prove`)"
    | some es => match es.find? (·.name == law) with
      | some e => e.status
      | none => "not in the manifest"
  let ensLaws := match entries with
    | some es => (es.filter (fun (e : Proof.Entry) => e.function == some name)).map
        fun (e : Proof.Entry) => (e.name, e.status)
    | none => []
  let lawLines := laws.map (fun l => s!"- law `{l.name}`: {status l.name}") ++
    ensLaws.map (fun (n, s) => s!"- `{n}`: {s}")
  let body := ["```clever", sig] ++ contracts ++ ["```", s!"effects: `{effs}`"] ++
    (if lawLines.isEmpty then [] else ["laws:"] ++ lawLines)
  return some ("\n".intercalate body)

/-- The declaration that `t` names, when `t` is the name in a declaration header. -/
def declNameAt (toks : Array Syntax.Token) (t : Syntax.Token) : Option String :=
  match toks.toList.findIdx? (· == t) with
  | some k =>
    if k == 0 then none else
    match toks[k - 1]!.tok, t.tok with
    | .kw .fun, .ident n | .kw .const, .ident n | .kw .data, .ident n | .kw .enum, .ident n
    | .kw .law, .ident n => some n
    | _, _ => none
  | none => none

def hover (a : Analysis) (p : Pos) : IO Json := do
  let some t := tokenAt a.toks p | return Json.null
  let ls := linesOf a.text
  let some core := a.core | return Json.null
  let es := Core.Index.at? a.index t.pos
  let name? := es.find? (·.what != "")
  let ty? := (es.find? (·.ty.isSome)).bind (·.ty)
  let text? : Option String ← match name? with
    | some e =>
      if e.what == "fun" then funHover a core e.name
      else pure (some s!"```clever\n{if e.what == "const" then "const" else "val"} {e.name}: {ty?.getD "?"}\n```")
    | none =>
      match declNameAt a.toks t with
      | some n =>
        if (core.funcs.find? (·.name == n)).isSome then funHover a core n
        else match core.consts.find? (·.name == n) with
          | some c => pure (some s!"```clever\nconst {n}: {c.ty}\n```")
          | none => pure none
      | none => pure (ty?.map fun ty => s!"```clever\n{ty}\n```")
  match text? with
  | none => return Json.null
  | some s =>
    return Json.mkObj [("contents", Json.mkObj [("kind", "markdown"), ("value", toJson s)]),
                       ("range", lspRange ls t.pos t.stop)]

/-! ## Definition and symbols -/

/-- A position of the compiler's text as (file, position in that file). -/
def locate (a : Analysis) (p : Pos) : String × Pos :=
  if p.line ≤ a.mainLines then (a.path, p) else
  match (a.regions.filter (·.1 ≤ p.line)).getLast? with
  | some (start, file) => (file, ⟨p.line - start + 1, p.col⟩)
  | none => (a.path, p)

def definition (a : Analysis) (p : Pos) : IO Json := do
  let some t := tokenAt a.toks p | return Json.null
  let es := Core.Index.at? a.index t.pos
  let some d := (es.find? (·.defPos.isSome)).bind (·.defPos) | return Json.null
  let (file, q) := locate a d
  let fileText ← if file == a.path then pure a.text
    else try IO.FS.readFile file catch _ => pure ""
  let ls := linesOf fileText
  -- package builds name their other files relative to the working directory
  let cwd ← IO.currentDir
  let abs := if (System.FilePath.mk file).isAbsolute then file else (cwd / file).toString
  return Json.mkObj [("uri", toJson (uriOfPath abs)), ("range", lspRange ls q q)]

def symbolKind : Syntax.Decl → Nat
  | .func _ => 12 | .const _ => 14 | .data _ => 23 | .enum _ => 10 | .law _ => 11
  | .module .. => 2 | .trait _ => 11 | .impl _ => 5 | _ => 13

def documentSymbols (a : Analysis) : Json := Id.run do
  let ls := linesOf a.text
  let some ast := a.ast | return Json.arr #[]
  let decls := ast.decls.filter fun d => !d.pos.isNone && d.pos.line ≤ a.mainLines
  let mut out := #[]
  for d in decls do
    let nameTok := a.toks.find? fun t =>
      t.tok == .ident d.name && !Pos.lt t.pos d.pos
    let sel := match nameTok with
      | some t => lspRange ls t.pos t.stop
      | none => lspRange ls d.pos d.pos
    let endLine := (ls[d.pos.line - 1]?.getD "").length + 1
    out := out.push (Json.mkObj [
      ("name", toJson d.name), ("kind", toJson (symbolKind d)),
      ("range", lspRange ls d.pos ⟨d.pos.line, endLine⟩), ("selectionRange", sel)])
  return Json.arr out

/-! ## The loop -/

structure State where
  docs : List (String × Analysis) := []
  shutdown : Bool := false

def getStr (j : Json) (path : List String) : Option String :=
  let rec go (j : Json) : List String → Option Json
    | [] => some j
    | k :: ks => (j.getObjVal? k).toOption.bind (go · ks)
  (go j path).bind (·.getStr?.toOption)

def getNat (j : Json) (path : List String) : Option Nat :=
  let rec go (j : Json) : List String → Option Json
    | [] => some j
    | k :: ks => (j.getObjVal? k).toOption.bind (go · ks)
  (go j path).bind (·.getNat?.toOption)

def respond (out : IO.FS.Stream) (id : Json) (result : Json) : IO Unit :=
  writeMessage out (Json.mkObj [("jsonrpc", "2.0"), ("id", id), ("result", result)])

def publish (out : IO.FS.Stream) (uri : String) (diags : Json) : IO Unit :=
  writeMessage out (Json.mkObj [("jsonrpc", "2.0"), ("method", "textDocument/publishDiagnostics"),
    ("params", Json.mkObj [("uri", toJson uri), ("diagnostics", diags)])])

/-- The position of a `textDocument/position` request, in Clever terms. -/
def reqPos (a : Analysis) (params : Json) : Pos :=
  let line := (getNat params ["position", "line"]).getD 0
  let ch := (getNat params ["position", "character"]).getD 0
  let text := (linesOf a.text)[line]?.getD ""
  ⟨line + 1, colOf text ch⟩

def capabilities : Json :=
  Json.mkObj [
    ("capabilities", Json.mkObj [
      ("textDocumentSync", toJson (1 : Nat)), ("hoverProvider", true),
      ("definitionProvider", true), ("documentSymbolProvider", true)]),
    ("serverInfo", Json.mkObj [("name", "clever"), ("version", "0.3")])]

partial def loop (inp out : IO.FS.Stream) (st : State) : IO UInt32 := do
  let some msg ← readMessage inp | return (if st.shutdown then 0 else 1)
  let meth := (getStr msg ["method"]).getD ""
  let id := (msg.getObjVal? "id").toOption
  let params := (msg.getObjVal? "params").toOption.getD Json.null
  let uri := (getStr params ["textDocument", "uri"]).getD ""
  let open_ (text : String) : IO State := do
    let a ← analyze (pathOfUri uri) text
    publish out uri (diagnostics a)
    pure { st with docs := (uri, a) :: st.docs.filter (·.1 != uri) }
  match meth with
  | "initialize" =>
    if let some i := id then respond out i capabilities
    loop inp out st
  | "shutdown" =>
    if let some i := id then respond out i Json.null
    loop inp out { st with shutdown := true }
  | "exit" => return (if st.shutdown then 0 else 1)
  | "textDocument/didOpen" =>
    loop inp out (← open_ ((getStr params ["textDocument", "text"]).getD ""))
  | "textDocument/didChange" =>
    let changes := ((params.getObjVal? "contentChanges").toOption.bind
      (·.getArr?.toOption)).getD #[]
    match changes.back? with
    | some c => loop inp out (← open_ ((getStr c ["text"]).getD ""))
    | none => loop inp out st
  | "textDocument/didClose" =>
    publish out uri (Json.arr #[])
    loop inp out { st with docs := st.docs.filter (·.1 != uri) }
  | "textDocument/hover" | "textDocument/definition" | "textDocument/documentSymbol" =>
    let some i := id | loop inp out st
    let r ← match st.docs.lookup uri with
      | none => pure Json.null
      | some a =>
        if meth == "textDocument/hover" then hover a (reqPos a params)
        else if meth == "textDocument/definition" then definition a (reqPos a params)
        else pure (documentSymbols a)
    respond out i r
    loop inp out st
  | _ =>
    -- notifications are ignored; an unknown request gets MethodNotFound
    if let some i := id then
      writeMessage out (Json.mkObj [("jsonrpc", "2.0"), ("id", i),
        ("error", Json.mkObj [("code", toJson (-32601 : Int)),
                              ("message", toJson s!"method not supported: {meth}")])])
    loop inp out st

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout) {}

end Clever.Lsp
