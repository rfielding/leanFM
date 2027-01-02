import Lean

/-!
# The session-type grammar (clause selfhost.session.lean-syntax)

One grammar, written with Lean's own parser combinators, read two ways:

* in a Lean file, `protocol` and `require` are Lean commands (`Session.Syntax` registers them), so
  `lake env lean File.leanfm` parses a session type with exactly these parsers;
* LeanFM's tools run the same parsers over text a client sends (`parseFile`), with Lean's parser and
  token rules but no elaboration: nothing in the text is compiled or run.

`Session.Text` turns the syntax tree into statements, checking every limit; both readings go
through it.

The construct words are non-reserved: a word such as `choice` is a construct only when followed by
its shape, so it can still be a label. A `where` condition is taken as raw text up to the `;` that
ends the statement (outside brackets and strings), as LeanFM's condition language
(`Session.Where`) reads it. Only the parsers reachable from the two commands carry formatters;
the statement parser hides its alternatives behind one, so Lean's pretty printer never has to
print a session type.
-/

namespace LeanFM.Session.Grammar
open Lean Parser PrettyPrinter

/-- A word that is a construct only here: an identifier, or a keyword Lean already reserves. -/
local macro "W" s:str : term => `(nonReservedSymbolNoAntiquot $s)

/-! ## Names and literals, without antiquotations

Lean's `ident`, `strLit` and `numLit` also accept an antiquotation (`$x`, `$(e)`), whose term is read
by `termParser`, a category parser that reads the environment. The grammar runs with no environment
(see `run`), so submitted text such as `from $(1 + 2) to B` reached it and crashed the server; these
forms never parse an antiquotation, and scripts/lean/ProofCheck.lean checks that no parser of this module can reach a
category parser or the environment (selfhost.session.text, hazard parser.environment). -/
def identP : Parser := identNoAntiquot
def strLitP : Parser := strLitNoAntiquot
def numLitP : Parser := numLitNoAntiquot

def optionalP (p : Parser) : Parser := optionalNoAntiquot p
def manyP (p : Parser) : Parser := manyNoAntiquot p
def many1P (p : Parser) : Parser := many1NoAntiquot p
def sepByP (p : Parser) (sep : String) : Parser := sepByNoAntiquot p (symbolNoAntiquot sep)
def sepBy1P (p : Parser) (sep : String) : Parser := sepBy1NoAntiquot p (symbolNoAntiquot sep)
/-- A doc comment, `/-- ... -/`, as Lean's command parser reads it but with no antiquotation. -/
def docCommentP : Parser := node ``Lean.Parser.Command.docComment (symbolNoAntiquot "/--" >> Command.commentBody)
def moduleDocP : Parser := node ``Lean.Parser.Command.moduleDoc (symbolNoAntiquot "/-!" >> Command.commentBody)

/-- A symbol written as a string in a parser is a symbol without token antiquotations (`%$x`). -/
local instance (priority := high) : Coe String Parser := ⟨fun s => symbolNoAntiquot s⟩

/-! ## Raw condition text -/

/-- The text of a `where` condition: up to the `;` that ends the statement, outside brackets and
strings. It becomes an atom whose value is the text, with its source position. -/
def condFn : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let start := s.pos
  let mut i := start
  let mut depth : Nat := 0
  let mut inStr := false
  while !String.Pos.Raw.atEnd input i do
    let ch := String.Pos.Raw.get input i
    if inStr then
      if ch == '\\' then
        i := String.Pos.Raw.next input i
        if String.Pos.Raw.atEnd input i then break
      else if ch == '"' then inStr := false
    else if ch == '"' then inStr := true
    else if ch == ';' && depth == 0 then break
    else if ch == '(' || ch == '[' || ch == '{' then depth := depth + 1
    else if ch == ')' || ch == ']' || ch == '}' then
      if depth == 0 then return s.mkErrorAt "a balanced condition (this bracket is never opened)" i
      depth := depth - 1
    i := String.Pos.Raw.next input i
  if String.Pos.Raw.atEnd input i then return s.mkErrorAt "a where condition ending with ';'" start
  let text := String.Pos.Raw.extract input start i
  if text.trimAscii.isEmpty then return s.mkErrorAt "a condition after where" start
  let info := SourceInfo.original "".toRawSubstring start "".toRawSubstring i
  return s.setPos i |>.pushSyntax (Syntax.atom info text)

def cond : Parser := { fn := condFn }
@[combinator_formatter cond] def cond.formatter : Formatter := pure ()
@[combinator_parenthesizer cond] def cond.parenthesizer : Parenthesizer := pure ()

/-! ## Constraint fields and Lean declarations -/

/-- The operators that make a field's type a proposition about the structure's own fields. -/
def constraintOps : List String := ["<=", ">=", "<", ">", "=", "\u2260", "\u2264", "\u2265", "\u2227", "\u2228", "\u00ac", "/\\", "\\/", "!="]

/-- A constraint field's proposition: the rest of the line (outside brackets), when it holds an
operator, such as `amount <= 10000`. A plain type name is not a constraint, so the field parser
falls back to a type. -/
def constraintFn : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let start := s.pos
  let mut i := start
  let mut depth : Nat := 0
  while !String.Pos.Raw.atEnd input i do
    let ch := String.Pos.Raw.get input i
    if ch == '\n' && depth == 0 then break
    if ch == '-' && String.Pos.Raw.get input (String.Pos.Raw.next input i) == '-' && depth == 0 then break
    if ch == '(' || ch == '[' then depth := depth + 1
    if (ch == ')' || ch == ']') && depth > 0 then depth := depth - 1
    i := String.Pos.Raw.next input i
  let text := (String.Pos.Raw.extract input start i).trimAscii.toString
  -- `y : Nat := 3` is a default value (refused elsewhere), not a proposition
  if text.isEmpty || (text.splitOn ":=").length > 1 || !(constraintOps.any (text.contains ·)) then
    return s.mkErrorAt "a proposition about this structure's fields, such as amount <= 10000" start
  let info := SourceInfo.original "".toRawSubstring start "".toRawSubstring i
  -- a token takes the whitespace after it; this raw text must too, or the next token fails
  return whitespace c (s.setPos i |>.pushSyntax (Syntax.atom info text))

def constraint : Parser := { fn := constraintFn }
@[combinator_formatter constraint] def constraint.formatter : Formatter := pure ()
@[combinator_parenthesizer constraint] def constraint.parenthesizer : Parenthesizer := pure ()

/-- Words that start a Lean declaration the tools carry but do not read: theorems and definitions
about the messages (smart constructors, encodings, proofs), which Lean checks when the file is
elaborated. -/
def leanDeclWords : List String :=
  ["theorem", "def", "instance", "abbrev", "example", "lemma", "private", "protected", "noncomputable",
   "open", "namespace", "end", "section", "attribute", "@["]
-- `#eval`, `#guard` and other commands are not here: in a protocol they are an error, never carried

/-- A Lean declaration, kept as text: from one of `leanDeclWords` to the next line that starts in
column 0. Its continuation lines are indented, as Lean code is. -/
def leanDeclFn : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let start := s.pos
  let rest := (String.Pos.Raw.extract input start input.rawEndPos)
  if !(leanDeclWords.any fun w => rest.startsWith (w ++ " ") || rest.startsWith (w ++ "\n") || (w == "@[" && rest.startsWith w)) then
    return s.mkErrorAt "a Lean declaration" start
  -- a declaration starts in column 0: an indented one is a structure's field named with a keyword
  -- (`section : String`), which would otherwise end the structure there and swallow its other fields
  if start.byteIdx > 0 then
    let before := String.Pos.Raw.get input ⟨start.byteIdx - 1⟩
    if before == ' ' || before == '\t' then
      let w := (rest.takeWhile fun ch => ch.isAlphanum || ch == '_').toString
      return s.mkErrorAt s!"a field name that is not a Lean keyword ({w} is one; rename the field)" start
  let mut i := start
  while !String.Pos.Raw.atEnd input i do
    let ch := String.Pos.Raw.get input i
    i := String.Pos.Raw.next input i
    if ch == '\n' && !String.Pos.Raw.atEnd input i then
      let nx := String.Pos.Raw.get input i
      if !(nx == ' ' || nx == '\t' || nx == '\n' || nx == '\r') then break
  let text := String.Pos.Raw.extract input start i
  let info := SourceInfo.original "".toRawSubstring start "".toRawSubstring i
  return whitespace c (s.setPos i |>.pushSyntax (Syntax.atom info text))

def leanDecl : Parser := node `LeanFM.Session.Grammar.leanDecl { fn := leanDeclFn }

/-! ## Annotations: numbers, durations, amounts and times -/

def frac : Parser := node `LeanFM.Session.Grammar.frac (numLitP >> optionalP ("/" >> numLitP))
def dur : Parser := node `LeanFM.Session.Grammar.dur (numLitP >> identP)
def durWeight : Parser := node `LeanFM.Session.Grammar.durWeight (dur >> ":" >> frac >> ";")
def delay : Parser := node `LeanFM.Session.Grammar.delay
  ((atomic (W "sample" >> lookahead "{") >> "{" >> manyP durWeight >> "}") <|> dur)
/-- `time(x)` (the tokenizer reads `time(` whole where some syntax names it) or `max(time(a), time(b))`. -/
def timeRef1 : Parser := node `LeanFM.Session.Grammar.timeRef1
  (("time(" <|> atomic (W "time" >> "(")) >> identP >> ")")
def timeRef : Parser := node `LeanFM.Session.Grammar.timeRef
  (timeRef1 <|> (atomic (W "max" >> "(") >> timeRef1 >> "," >> timeRef1 >> ")"))
def timeExpr : Parser := node `LeanFM.Session.Grammar.timeExpr
  ((W "next" >> dur) <|> ((timeRef <|> identP) >> optionalP ("+" >> delay)))
def qty : Parser := node `LeanFM.Session.Grammar.qty (optionalP "-" >> numLitP >> identP)
def qtyWeight : Parser := node `LeanFM.Session.Grammar.qtyWeight (qty >> ":" >> frac >> ";")
def amount : Parser := node `LeanFM.Session.Grammar.amount
  (W "amount" >> ((atomic (W "sample" >> lookahead "{") >> "{" >> manyP qtyWeight >> "}") <|>
    ("{" >> manyP (qty >> ";") >> "}") <|> qty))
def timing : Parser := node `LeanFM.Session.Grammar.timing ((W "at" >> timeExpr) <|> (W "after" >> delay))
def eventTiming : Parser := node `LeanFM.Session.Grammar.eventTiming
  ((W "after" >> delay) <|> (W "at" >> W "next" >> dur))
def rate : Parser := node `LeanFM.Session.Grammar.rate
  (optionalP "-" >> numLitP >> identP >> W "per" >> (dur <|> identP))

/-! ## Statements -/

def block (st : Parser) : Parser := node `LeanFM.Session.Grammar.block ("{" >> manyP st >> "}")

def msg : Parser := node `LeanFM.Session.Grammar.msg
  (optionalP (atomic (identP >> ":")) >> identP >> W "from" >> identP >> W "to" >> identP >>
    optionalP (W "cause" >> identP) >> optionalP (W "route" >> strLitP) >> optionalP (W "status" >> numLitP) >>
    optionalP (W "media" >> strLitP) >> optionalP amount >> optionalP timing >> optionalP (W "where" >> cond) >> optionalP (W "breach") >>
    optionalP (W "handled" >> W "by" >> identP) >> ";")
def event : Parser := node `LeanFM.Session.Grammar.event
  (atomic (identP >> W "at") >> identP >> optionalP eventTiming >> ";")
def choice (st : Parser) : Parser := node `LeanFM.Session.Grammar.choice
  (atomic (W "choice" >> lookahead "{") >> block st >> manyP (W "or" >> block st))
def wbranch (st : Parser) : Parser := node `LeanFM.Session.Grammar.wbranch
  ("{" >> optionalP (atomic (W "probability" >> lookahead numLitP) >> frac >> ":") >> manyP st >> "}")
def declared (st : Parser) : Parser := node `LeanFM.Session.Grammar.declared
  (atomic (W "choice" >> W "at") >> identP >> W "using" >> W "declared" >> "(" >> strLitP >> ")" >>
    wbranch st >> manyP (W "or" >> wbranch st))
def par (st : Parser) : Parser := node `LeanFM.Session.Grammar.par
  (atomic ((W "parallel" <|> W "par") >> lookahead "{") >> block st >> manyP (W "and" >> block st))
def join (st : Parser) : Parser := node `LeanFM.Session.Grammar.join
  (atomic (W "join" >> lookahead numLitP) >> numLitP >> W "of" >> block st >> manyP (W "and" >> block st))
def recP (st : Parser) : Parser := node `LeanFM.Session.Grammar.rec
  (atomic ((W "loop" <|> W "rec") >> identP >> lookahead "{") >> block st)
def bounded (st : Parser) : Parser := node `LeanFM.Session.Grammar.bounded
  (atomic ((W "loop" <|> W "rec") >> identP >> W "at") >> W "most" >> numLitP >> block st >> optionalP (W "otherwise" >> block st))
def sessions (st : Parser) : Parser := node `LeanFM.Session.Grammar.sessions
  (atomic (W "accept" >> lookahead "{") >> block st)
/-- `accept until M { ... }` (selfhost.session.accept-until). -/
def sessionsUntil (st : Parser) : Parser := node `LeanFM.Session.Grammar.sessionsUntil
  (atomic (W "accept" >> W "until") >> identP >> block st)
def keyed (st : Parser) : Parser := node `LeanFM.Session.Grammar.keyed
  (atomic (W "accept" >> W "by") >> identP >> block st)
/-- `group Name { ... }`: a bracket for people (selfhost.session.group). -/
def group (st : Parser) : Parser := node `LeanFM.Session.Grammar.group
  (atomic (W "group" >> identP >> lookahead "{") >> block st)
def cont : Parser := node `LeanFM.Session.Grammar.cont (atomic (W "continue" >> identP >> ";"))
/-- `token` or `token = sid` after `with` (selfhost.session.identity.scopes). -/
def binding : Parser := node `LeanFM.Session.Grammar.binding (identP >> optionalP ("=" >> identP))
def incl : Parser := node `LeanFM.Session.Grammar.incl
  (atomic (W "include" >> identP) >> manyP identP >> optionalP ("with" >> sepBy1P binding ",") >> ";")
def clock : Parser := node `LeanFM.Session.Grammar.clock (atomic (W "clock" >> identP >> "=") >> timeRef >> ";")
def obligation : Parser := node `LeanFM.Session.Grammar.obligation
  (atomic (W "obligation" >> identP >> W "on") >> identP >> "{" >> W "trigger" >> identP >> ";" >>
    W "require" >> identP >> manyP (W "or" >> identP) >> W "within" >> dur >> ";" >>
    W "on" >> W "breach" >> W "record" >> identP >> optionalP (W "pays" >> qty >> W "to" >> identP) >> ";" >> "}")
def accrue : Parser := node `LeanFM.Session.Grammar.accrue
  (atomic (W "accrue" >> lookahead (numLitP <|> "{" <|> "-")) >>
    (("{" >> manyP (rate >> ";") >> "}") <|> rate) >> W "from" >> identP >> W "to" >> identP >> ";")

/-- Every statement form, the recursive ones over `st`; keyword forms first, messages last. -/
def alternatives (st : Parser) : Parser :=
  clock <|> obligation <|> accrue <|> declared st <|> choice st <|> par st <|> keyed st <|> sessionsUntil st <|> sessions st <|>
  join st <|> bounded st <|> recP st <|> group st <|> cont <|> incl <|> event <|> msg

/-- One statement. -/
partial def stmtFn : ParserFn := fun c s => (alternatives { fn := stmtFn }).fn c s

def stmt : Parser := { fn := stmtFn, info := (alternatives skip).info }
@[combinator_formatter stmt] def stmt.formatter : Formatter := pure ()
@[combinator_parenthesizer stmt] def stmt.parenthesizer : Parenthesizer := pure ()

/-! ## Protocols, requirements, structures, files -/

/-- A role, with its inbox size where the protocol gives one: `Api[8]` (selfhost.session.buffers), and
the TLS it demands of whoever connects: `Api tls` or `Api mtls` (selfhost.session.tls). -/
def protocolRole : Parser := node `LeanFM.Session.Grammar.protocolRole
  (identP >> optionalP ("[" >> numLitP >> "]") >> optionalP (W "tls" <|> W "mtls"))

def protocolBody : Parser := node `LeanFM.Session.Grammar.protocolBody
  ("protocol " >> identP >> "(" >> sepByP protocolRole "," >> ")" >> optionalP (W "version" >> numLitP) >>
    optionalP (W "given" >> many1P identP) >> block stmt)

def reqOpt : Parser := node `LeanFM.Session.Grammar.reqOpt
  ((W "within" >> dur) <|> (W "over" >> numLitP >> identP) <|> (W "confidence" >> frac) <|>
    (W "expecting" >> numLitP >> W "per" >> identP))
def reqClause : Parser := node `LeanFM.Session.Grammar.reqClause
  (((W "every" >> identP >> W "reaches") <|> (W "at" >> (W "least" <|> W "most") >> frac >> W "of" >> identP >> W "reach")) >>
    sepBy1P identP "," >> manyP reqOpt >> ";")
def requireBody : Parser := node `LeanFM.Session.Grammar.requireBody
  ("require " >> W "per" >> identP >> "{" >> manyP reqClause >> "}")

/-- `instance db : Db serial;`: a shared instance named `db` playing role `Db`. -/
def instDecl : Parser := node `LeanFM.Session.Grammar.instDecl
  ("instance " >> identP >> " : " >> identP >> optionalP (W "serial") >> ";")
/-- One player of an accept: `fresh Role` or the name of a shared instance. -/
def acceptArg : Parser := node `LeanFM.Session.Grammar.acceptArg (optionalP (W "fresh") >> identP)
/-- `accept Order (fresh Client, db, cache);`: one instance of `Order` per accept. -/
def acceptDecl : Parser := node `LeanFM.Session.Grammar.acceptDecl
  (W "accept" >> identP >> "(" >> sepBy1P acceptArg "," >> ")" >> ";")
def systemBody : Parser := node `LeanFM.Session.Grammar.systemBody
  ("system " >> identP >> "{" >> manyP (instDecl <|> acceptDecl) >> "}")

/-! ## Deployments (selfhost.session.deployment) -/

/-- `ingress https : ingressHttps;`: an interface of a placed role, its scope, name and kind. -/
def ifaceDecl : Parser := node `LeanFM.Session.Grammar.ifaceDecl
  ((W "ingress" <|> W "peering" <|> W "internal" <|> W "local") >> identP >> " : " >> identP >> ";")
/-- `kind grpc refines http adds "deadline exceeded";`: an interface kind refined from a known one. -/
def kindDecl : Parser := node `LeanFM.Session.Grammar.kindDecl
  (atomic (W "kind" >> identP >> W "refines") >> identP >> optionalP (W "adds" >> sepBy1P strLitP ",") >>
    optionalP (W "removes" >> sepBy1P strLitP ",") >> ";")
/-- `outside { ... }`, or `island us { ... }` and the other places with a name. -/
def groupDecl (it : Parser) : Parser := node `LeanFM.Session.Grammar.groupDecl
  ((atomic (W "outside" >> lookahead "{") >> "{" >> manyP it >> "}") <|>
   (atomic ((W "island" <|> W "datacenter" <|> W "machine" <|> W "replicated" <|> W "sharded") >> identP >> lookahead "{") >>
     "{" >> manyP it >> "}"))
/-- `Role;` or `Role { interfaces }`: a role of the protocol, placed here. -/
def roleDecl : Parser := node `LeanFM.Session.Grammar.roleDecl
  (identP >> (";" <|> ("{" >> manyP ifaceDecl >> "}")))

/-- Every item of a deployment, groups over `it`; keyword forms first, roles last. -/
def deployAlternatives (it : Parser) : Parser := kindDecl <|> groupDecl it <|> roleDecl

/-- One item of a deployment. -/
partial def deployItemFn : ParserFn := fun c s => (deployAlternatives { fn := deployItemFn }).fn c s

def deployItem : Parser := { fn := deployItemFn, info := (deployAlternatives skip).info }
@[combinator_formatter deployItem] def deployItem.formatter : Formatter := pure ()
@[combinator_parenthesizer deployItem] def deployItem.parenthesizer : Parenthesizer := pure ()

/-- `deployment Name of P { ... }`; the leading word is not reserved, as `requirements`. -/
def deploymentBody : Parser := node `LeanFM.Session.Grammar.deploymentBody
  (nonReservedSymbolNoAntiquot "deployment" true >> identP >> W "of" >> identP >> "{" >> manyP deployItem >> "}")

/-! ## Requirement and implementation maps (selfhost.requirements.map, selfhost.implementations.map) -/

/-- A CTL formula as an s-expression: from `(` to its matching `)`, outside strings, kept as one
atom whose value is the text; `session_ctl`'s reader parses it when the entry is checked. -/
def sexprFn : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let start := s.pos
  if String.Pos.Raw.atEnd input start || String.Pos.Raw.get input start != '(' then
    return s.mkErrorAt "a formula in parentheses, such as (AG (EF stop))" start
  let mut i := start
  let mut depth : Nat := 0
  let mut inStr := false
  while !String.Pos.Raw.atEnd input i do
    let ch := String.Pos.Raw.get input i
    if inStr then
      if ch == '\\' then
        i := String.Pos.Raw.next input i
        if String.Pos.Raw.atEnd input i then break
      else if ch == '"' then inStr := false
    else if ch == '"' then inStr := true
    else if ch == '(' then depth := depth + 1
    else if ch == ')' then
      depth := depth - 1
      if depth == 0 then
        let stop := String.Pos.Raw.next input i
        let info := SourceInfo.original "".toRawSubstring start "".toRawSubstring stop
        -- the whitespace after the formula is skipped, as after any token, so a keyword may follow it
        return whitespace c (s.setPos stop |>.pushSyntax (Syntax.atom info (String.Pos.Raw.extract input start stop)))
    i := String.Pos.Raw.next input i
  return s.mkErrorAt "a formula whose parentheses close" start

def sexpr : Parser := { fn := sexprFn }
@[combinator_formatter sexpr] def sexpr.formatter : Formatter := pure ()
@[combinator_parenthesizer sexpr] def sexpr.parenthesizer : Parenthesizer := pure ()

/-- What a requirement points at: `sorry` (with an optional note), a signal claim (STL over measured
values, `signal (claim) [from "t"]`), a protocol, or `P satisfies φ`, with `allowing (crashed R) (lost M)`
after it for the assumptions the entry drops and `assuming φ` for a weaker one it adds back, or `P allows
(crashed R) ... [assuming φ]`, an assumption of the whole list (selfhost.mcp.logic.assumptions-dropped). The retired `⊨` is read only so
that it can be refused where it stands, naming `satisfies` (selfhost.session.keywords). -/
def reqPointer : Parser := node `LeanFM.Session.Grammar.reqPointer
  ((W "sorry" >> optionalP strLitP) <|> (W "signal" >> sexpr >> optionalP (W "from" >> strLitP)) <|>
   (identP >> optionalP (((W "satisfies" <|> " ⊨ ") >> sexpr >> optionalP (W "allowing" >> manyP sexpr >> optionalP (W "assuming" >> sexpr))) <|>
     (W "allows" >> manyP sexpr >> optionalP (W "assuming" >> sexpr)) <|>
     (W "follows" >> identP >> optionalP (W "as" >> manyP identP)))))
/-- `Short "sentence" => pointer;`: an optional short name (an identifier; a SelfHosting clause id
says which clause the entry formalizes), the requirement in English, and what it reduces to. -/
def reqEntry : Parser := node `LeanFM.Session.Grammar.reqEntry (optionalP identP >> strLitP >> " => " >> reqPointer >> ";")
def requirementsBody : Parser := node `LeanFM.Session.Grammar.requirementsBody
  (nonReservedSymbolNoAntiquot "requirements" true >> "{" >> manyP reqEntry >> "}")

/-- Evidence for an imported requirement, or a pointer for the implementation's own CTL. -/
def evidence : Parser := node `LeanFM.Session.Grammar.evidence
  ((W "conform" >> strLitP) <|> (W "test" >> strLitP) <|> (W "proof" >> strLitP) <|> (W "pure" >> strLitP) <|> (W "readonly" >> strLitP) <|> (W "samples" >> strLitP) <|> (W "reduced" >> strLitP >> W "over" >> strLitP) <|> (W "conjecture" >> strLitP) <|> reqPointer)
/-- One line of an implementation: `refines P by Q;`, `hint "text";` or `"name" => evidence;`. -/
def implItem : Parser := node `LeanFM.Session.Grammar.implItem
  ((W "refines" >> identP >> W "by" >> identP >> ";") <|> (W "hint" >> strLitP >> ";") <|> (strLitP >> " => " >> evidence >> ";"))
def implementationBody : Parser := node `LeanFM.Session.Grammar.implementationBody
  (nonReservedSymbolNoAntiquot "implementation" true >> identP >> W "of" >> identP >> "{" >> manyP implItem >> "}")

/-- `requirements { ... }` as a Lean command (checked by the tools, nothing elaborated). -/
@[command_parser] def requirementsCmd : Parser := leading_parser requirementsBody
/-- `implementation Name of Module { ... }` as a Lean command. -/
@[command_parser] def implementationCmd : Parser := leading_parser optionalP docCommentP >> implementationBody

/-- `protocol Name (Roles) { ... }` as a Lean command (`Session.Syntax` elaborates it). -/
@[command_parser] def protocolCmd : Parser := leading_parser optionalP docCommentP >> protocolBody

/-- `system Name { instance ...; accept ...; }` as a Lean command (selfhost.session.instances). -/
@[command_parser] def systemCmd : Parser := leading_parser optionalP docCommentP >> systemBody

/-- `deployment Name of P { ... }` as a Lean command (selfhost.session.deployment). -/
@[command_parser] def deploymentCmd : Parser := leading_parser optionalP docCommentP >> deploymentBody

/-- `require per q { ... }` as a Lean command. -/
@[command_parser] def requireCmd : Parser := leading_parser requireBody

/-- A field's type: a name; `List`, `Array` or `Option` of one plain name; `Fresh`, `Link` or `Ref` of one
plain name (selfhost.session.identity.marks); or `Header`, `PathParam` or `QueryParam` of one plain
name or of a parenthesized mark, `Header (Link String)`. The node holds up to three names, the
parentheses dropped: `[Header, Link, String]`, `[Link, String, -]`, `[String, -, -]`. `Measure` and
`Point` take a unit, a string, before the type (selfhost.session.units): `[Measure, "s", Nat]`,
`[Header, Measure, "s", Nat]`. -/
def fieldTypeFn : ParserFn := fun c s =>
  let iniSz := s.stackSize
  let s := identFn c s
  if s.hasError then s else
  let n := s.stxStack.back.getId.toString
  let noParen (s : ParserState) : ParserState :=
    if n == "Fresh" || n == "Link" || n == "Ref" || n == "Echo" then
      s.mkUnexpectedError s!"'('; {n} holds one plain type, such as {n} String (a placement wraps a mark: Header ({n} String))"
    else s.mkUnexpectedError s!"'('; {n} holds one plain type, such as {n} Nat (protobuf has no {n} of a List or Option)"
  -- the unit and the type after Measure or Point; the caller closes the node
  let measured (s : ParserState) : ParserState :=
    let s := strLitFn c s
    if s.hasError then s else identFn c s
  match n with
  | "Measure" | "Point" =>
    let s := whitespace c s
    (if String.Pos.Raw.get c.inputString s.pos == '"' then measured s
      else s.mkUnexpectedError s!"a unit after {n}, as in {n} \"s\" Nat").mkNode `LeanFM.Session.Grammar.fieldType iniSz
  | "List" | "Array" | "Option" | "Fresh" | "Link" | "Ref" | "Echo" =>
    let s := whitespace c s
    if String.Pos.Raw.get c.inputString s.pos == '(' then noParen s
    else
    let s := identFn c s
    if s.hasError then s.mkNode `LeanFM.Session.Grammar.fieldType iniSz
    else (s.pushSyntax mkNullNode).mkNode `LeanFM.Session.Grammar.fieldType iniSz
  | "Header" | "PathParam" | "QueryParam" =>
    let s := whitespace c s
    if String.Pos.Raw.get c.inputString s.pos == '(' then
      let s := (symbolFn "(" c s)
      if s.hasError then s.mkNode `LeanFM.Session.Grammar.fieldType iniSz else
      let s := s.popSyntax
      let s := identFn c s
      if s.hasError then s.mkNode `LeanFM.Session.Grammar.fieldType iniSz else
      let s := whitespace c s
      let s := if String.Pos.Raw.get c.inputString s.pos == '"' then measured s else identFn c s
      if s.hasError then s.mkNode `LeanFM.Session.Grammar.fieldType iniSz else
      let s := symbolFn ")" c s
      if s.hasError then s.mkNode `LeanFM.Session.Grammar.fieldType iniSz else
      (s.popSyntax).mkNode `LeanFM.Session.Grammar.fieldType iniSz
    else
    let s := identFn c s
    if s.hasError then s.mkNode `LeanFM.Session.Grammar.fieldType iniSz
    else (s.pushSyntax mkNullNode).mkNode `LeanFM.Session.Grammar.fieldType iniSz
  | _ => (s.pushSyntax mkNullNode |>.pushSyntax mkNullNode).mkNode `LeanFM.Session.Grammar.fieldType iniSz
def fieldType : Parser := { fn := fieldTypeFn }

def field : Parser := node `LeanFM.Session.Grammar.field
  (many1P identP >> ":" >> (node `LeanFM.Session.Grammar.constraintField (atomic constraint) <|> fieldType) >>
    notFollowedBy ":=" "default values (:=); they are not part of a message type")
/-- `mk ::` or `private mk ::`: the structure's constructor, private when only a smart constructor
(a function that checks, then builds) may make one. -/
def ctorLine : Parser := node `LeanFM.Session.Grammar.ctorLine
  (atomic (optionalP "private " >> identP >> " ::"))
def structureBody : Parser := node `LeanFM.Session.Grammar.structureBody
  ("structure " >> identP >> optionalP ("where" >> optionalP ctorLine >> manyP field) >> optionalP ("deriving" >> sepBy1P identP ","))

/-- A file as the tools read it: the Lean header, then structures, protocols and requirements. -/
def file : Parser := node `LeanFM.Session.Grammar.file
  (manyP (node `LeanFM.Session.Grammar.import ("import " >> identP)) >>
    manyP (node `LeanFM.Session.Grammar.item (optionalP docCommentP >>
      (structureBody <|> protocolBody <|> requireBody <|> systemBody <|> deploymentBody <|> requirementsBody <|> implementationBody <|> leanDecl))) >>
    notFollowedBy (moduleDocP) "module doc comment (/-! -/); use -- comments")

/-! ## Running the grammar on text -/

/-- The tokens the grammar needs beyond Lean's built-in ones. -/
def tokens : TokenTable :=
  (file.info.collectTokens []).foldl (fun t tk => t.insert tk tk) {}

/-- Nesting deeper than this is refused before parsing, so no input can exhaust the stack. -/
def maxBraceDepth : Nat := 64

/-- The deepest `{` nesting outside strings and comments (an over-approximation is fine). -/
def braceDepth (text : String) : Nat := Id.run do
  let mut depth := 0
  let mut deepest := 0
  let mut inStr := false
  let mut prev := ' '
  for ch in text.toList do
    if inStr then
      if ch == '"' && prev != '\\' then inStr := false
    else if ch == '"' then inStr := true
    else if ch == '{' then depth := depth + 1; deepest := max deepest depth
    else if ch == '}' then depth := depth - 1
    prev := if prev == '\\' && ch == '\\' then ' ' else ch
  return deepest

/-- Run parser `p` over all of `text` with the given token table and the grammar's own tokens.
`env` is only carried in the parser context: none of the grammar's parsers reads it. -/
def runWith (env : Environment) (base : TokenTable) (p : Parser) (what : String) (text : String) : Except String Syntax := do
  if braceDepth text > maxBraceDepth then throw s!"statements are nested more than {maxBraceDepth} deep"
  let ictx := mkInputContext text "<protocol>"
  let tokens := (file.info.collectTokens []).foldl (fun t tk => t.insert tk tk) base
  let s := (whitespace >> p.fn).run ictx { env, options := {} } tokens (mkParserState text)
  let pos := ictx.fileMap.toPosition s.pos
  match s.errorMsg with
  | some e => throw s!"line {pos.line}, column {pos.column + 1}: {e}"
  | none =>
    if !String.Pos.Raw.atEnd text s.pos then throw s!"line {pos.line}, column {pos.column + 1}: expected {what}"
    return s.stxStack.back

/- The tools parse with Lean's built-in token table and no environment at all. An environment
cannot be created while a program initializes, and a compiled program computes some constants then
(a `def` holding a parsed example, in any module it links); none of the grammar's parsers is a
category parser, the only kind that reads the environment, so the context carries a placeholder
that is never read. -/
private unsafe def runImpl (p : Parser) (what : String) (text : String) : Except String Syntax :=
  let base := unsafeBaseIO builtinTokenTable.get
  runWith (unsafeCast ()) base p what text

/-- Run a grammar parser over text, without elaborating anything. -/
@[implemented_by runImpl, never_extract] opaque run (p : Parser) (what : String) (text : String) : Except String Syntax

/-- Parse protocol text: the Lean header, structures, protocols and requirements. -/
def parseFile (text : String) : Except String Syntax := run file "structure, protocol, require, system, deployment, requirements or implementation" text

/-- Parse one annotation value, such as a fraction, duration or time expression. -/
def parseValue (p : Parser) (text : String) : Except String Syntax := run p "the end of the value" text

end LeanFM.Session.Grammar
