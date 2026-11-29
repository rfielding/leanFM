import Lean.Data.Json

/-! # The book's listings pick their highlighting from their text (clause selfhost.book.listings)

A listing of LeanFM text (a structure, protocol, requirements, implementation or deployment block, or
an excerpt of a .leanfm file) is highlighted as LeanFM; Lean code (a declaration or command, or an
excerpt of a .lean file) as Lean; protocol buffers (a syntax line, a message, enum or service
block, or an excerpt of a .proto file) as Protobuf; one whose text is JSON (one value, or one
value per line) as JSON; one whose text is s-expressions (LISP: CTL formulas in their s-expression form, reduce_run programs) as LISP; any
other text gets no language. scripts/book_listing_languages.py applies the same rule to every listing
in the book and fails on a listing whose language disagrees with its text. -/

namespace LeanFM.BookListing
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
  lines.any startsBlock ||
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

/-- The listings language for a text: LeanFM, Protobuf, Lean, JSON, Lisp, or none. -/
def languageOf (body : String) : String :=
  if isLeanFM body then "LeanFM" else if isProto body then "Protobuf" else if isLean body then "Lean"
  else if isJson body then "JSON" else if isLisp body then "Lisp" else "{}"

/-- A listing of `body` with the options after the language. -/
def listingWith (opts : String) (body : String) : String :=
  "\\begin{lstlisting}[language=" ++ languageOf body ++ opts ++ "]\n" ++ body ++ "\n\\end{lstlisting}\n"

end LeanFM.BookListing
