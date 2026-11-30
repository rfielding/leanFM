import Lean.Data.Json

/-! # The book's listings pick their highlighting from their text (clause selfhost.book.listings)

A listing of an MCP exchange (a tools/call or resources/read line, then the JSON it takes and
answers) is highlighted as MCP; one of LeanFM text (a structure, protocol, requirements, implementation or deployment block, a
local type's send or receive line, or an excerpt of a .leanfm file) is highlighted as LeanFM; Lean code (a declaration or command, or an
excerpt of a .lean file) as Lean; Python (a def name(args): line) as Python; TypeScript (an exported declaration, an interface, an import from) as TypeScript;
YAML (an OpenAPI document, or lines of keys and list items) as YAML; protocol buffers (a syntax line, a message, enum or service
block, or an excerpt of a .proto file) as Protobuf; one whose text is JSON (one value, or one
value per line, or any line beginning with {") as JSON; one whose text is s-expressions (LISP: CTL formulas in their s-expression form, reduce_run programs) as LISP; any
other text gets no language. scripts/book_listing_languages.py applies the same rule to every listing
in the book and fails on a listing whose language disagrees with its text. -/

namespace LeanFMBook.BookListing
open Lean

/-- Every nonempty line, or the whole text, parses as JSON, and it starts with { or [. -/
def isJson (body : String) : Bool :=
  let t := body.trimAscii.toString
  (t.startsWith "{" || t.startsWith "[") &&
    ((Json.parse t).isOk ||
     ((t.splitOn "\n").filter (!·.trimAscii.isEmpty)).all fun l => (Json.parse l.trimAscii.toString).isOk)

/-- The text, without comments (from ; to the end of a line) and strings, is one or more
parenthesized forms whose parentheses balance, and it starts with (. -/
def isLisp (body : String) : Bool :=
  let code := (body.splitOn "\n").map (fun l => (l.splitOn ";").headD "") |> "\n".intercalate
  let t := code.trimAscii.toString
  if !t.startsWith "(" then false else
  -- depth through the text, skipping strings; never below zero, zero at the end, and every
  -- character outside a form a space
  let rec go : List Char → Nat → Bool → Bool
    | [], d, inStr => d == 0 && !inStr
    | '\\' :: _ :: cs, d, true => go cs d true
    | c :: cs, d, true => go cs d (c != '"')
    | '"' :: cs, d, false => go cs d true
    | '(' :: cs, d, false => go cs (d + 1) false
    | ')' :: cs, d, false => d > 0 && go cs (d - 1) false
    | c :: cs, d, false => (d > 0 || c.isWhitespace) && go cs d false
  go t.toList 0 false

/-- A line that starts a block of LeanFM text: a structure, a protocol, requirements, an
implementation or a deployment (BookListingsCheck.startsBlock's rule). -/
def startsBlock (l : String) : Bool :=
  (l.startsWith "structure " && l.trimAsciiEnd.toString.endsWith " where") ||
  (l.startsWith "protocol " && l.contains '(' && l.trimAsciiEnd.toString.endsWith "{") ||
  l.startsWith "requirements {" ||
  ((l.startsWith "implementation " || l.startsWith "deployment ") && (l.splitOn " of ").length > 1)

/-- LeanFM text: a line starts a block, or the listing is an excerpt of a .leanfm or .protocol file
(its first line is -- from <path> with that extension). -/
def isLeanFM (body : String) : Bool :=
  let lines := body.trimAscii.toString.splitOn "\n"
  -- a local type: a line that sends or receives one message, as projection writes it
  let localStep := fun (l : String) =>
    let t := l.trimAscii.toString
    (t.startsWith "send " || t.startsWith "receive ") && t.endsWith ";" &&
      ((t.splitOn " to ").length > 1 || (t.splitOn " from ").length > 1)
  lines.any startsBlock || lines.any localStep ||
    match lines with
    | first :: _ => first.startsWith "-- from " && (first.trimAsciiEnd.toString.endsWith ".leanfm" || first.trimAsciiEnd.toString.endsWith ".protocol")
    | [] => false

/-- Lean code: a line starts a Lean declaration or command, or the listing is an excerpt of a .lean
file. -/
def isLean (body : String) : Bool :=
  let lines := body.trimAscii.toString.splitOn "\n"
  let starts := ["theorem ", "def ", "inductive ", "namespace ", "import ", "example ", "abbrev ",
    "instance ", "partial def ", "private def ", "@[", "open ", "variable "]
  -- def name(args): is the book's pseudocode, not Lean, which puts a space before its arguments
  let pseudo := fun (l : String) => l.startsWith "def " && (((l.drop 4).toString.splitOn " ").headD "").contains '('
  lines.any (fun l => starts.any (fun (p : String) => l.startsWith p) && !pseudo l) ||
    match lines with
    | first :: _ => first.startsWith "-- from " && first.trimAsciiEnd.toString.endsWith ".lean"
    | [] => false

/-- Protocol buffers: a line declares the syntax, or starts a message, enum or service block, or the
listing is an excerpt of a .proto file. -/
def isProto (body : String) : Bool :=
  let lines := body.trimAscii.toString.splitOn "\n"
  let block := fun (l : String) => (l.startsWith "message " || l.startsWith "enum " || l.startsWith "service ") &&
    l.trimAsciiEnd.toString.endsWith "{"
  lines.any (fun l => l.startsWith "syntax = \"proto" || block l) ||
    match lines with
    | first :: _ => (first.startsWith "// from " || first.startsWith "-- from ") && first.trimAsciiEnd.toString.endsWith ".proto"
    | [] => false

/-- An MCP exchange: its first line is a call, tools/call or resources/read with its name, followed by
the JSON it takes and the JSON it answers. -/
def isMcp (body : String) : Bool :=
  let t := body.trimAscii.toString
  t.startsWith "tools/call " || t.startsWith "resources/read "

/-- Python: a line defines a function as Python does, def name(args): with no space before the
arguments (the book's pseudocode is written so). -/
def isPython (body : String) : Bool :=
  (body.splitOn "\n").any fun l =>
    let l := l.trimAsciiStart.toString
    l.startsWith "def " && (((l.drop 4).toString.splitOn " ").headD "").contains '(' &&
      ((l.splitOn "#").headD "").trimAsciiEnd.toString.endsWith ":"

/-- JSON lines inside other text: some line begins with {". -/
def hasJsonLine (body : String) : Bool :=
  (body.splitOn "\n").any (·.trimAsciiStart.toString.startsWith "{\"")

/-- YAML: an OpenAPI document (a line beginning openapi:), or two or more lines, the first a key,
some nested or a list item, and every one a key or a list item. -/
def isYaml (body : String) : Bool :=
  let lines := (body.trimAscii.toString.splitOn "\n").filter (!·.trimAscii.isEmpty)
  let key := fun (l : String) =>
    let t := l.trimAsciiStart.toString
    let t := if t.startsWith "- " then (t.drop 2).toString else t
    match t.splitOn ":" with
    | k :: rest => !k.isEmpty && !rest.isEmpty && !k.contains ' ' && !k.startsWith "{" && !k.startsWith "(" &&
        (let r := ":".intercalate rest; r.isEmpty || r.startsWith " ")
    | [] => false
  lines.any (·.startsWith "openapi:") ||
    (match lines with
     | first :: _ :: _ => !first.startsWith " " && key first &&
        lines.any (fun l => l.startsWith " " || l.startsWith "- ") &&
        lines.all fun l => key l || l.trimAsciiStart.toString.startsWith "- "
     | _ => false)

/-- TypeScript: a line starts an exported or imported declaration, an interface or a type alias. -/
def isTypeScript (body : String) : Bool :=
  (body.splitOn "\n").any fun l =>
    ["export class ", "export interface ", "export function ", "export const ", "export type ", "interface ",
     "export abstract class ", "export default "].any (fun (p : String) => l.startsWith p) ||
    (l.startsWith "import " && (l.splitOn " from ").length > 1)

/-- The listings language for a text: MCP, LeanFM, Protobuf, Lean, Python, TypeScript, YAML, JSON,
Lisp, or none. -/
def languageOf (body : String) : String :=
  if isMcp body then "MCP" else if isLeanFM body then "LeanFM" else if isProto body then "Protobuf" else if isLean body then "Lean"
  else if isPython body then "Python" else if isTypeScript body then "TypeScript" else if isYaml body then "YAML" else if isJson body || hasJsonLine body then "JSON" else if isLisp body then "Lisp" else "{}"

/-- A listing of `body` with the options after the language. -/
def listingWith (opts : String) (body : String) : String :=
  "\\begin{lstlisting}[language=" ++ languageOf body ++ opts ++ "]\n" ++ body ++ "\n\\end{lstlisting}\n"

/-- A global type projected onto its roles: one listing per role, each in its own box titled with the
role, since each local type lives in its own file, owned by that role. -/
def projectionListings (opts : String) (locals : List (String × String)) : String :=
  String.join (locals.map fun (role, text) =>
    listingWith (opts ++ ",title={\\textbf{" ++ role ++ "}: its own file, owned by " ++ role ++ "}") text.trimAscii.toString ++ "\\smallskip\n")

end LeanFMBook.BookListing
