import LeanFMBook.BookListing
import LeanFM.LLMGenerated.Catalog
import LeanFM.SessionTools
import LeanFM.MCP
import LeanFM.KiroView
import LeanFM.Logic
import LeanFM.SessionCtl.Faithful
import LeanFM.SessionCtl.Threads
import Lean.Data.Json.Elab

/-!
Generates every listing, typestate graph, rule, table and MCP transcript in the book
(book/main.tex: multiparty session types reduced to CTL) through the same functions the MCP tools
call. Nothing in those chapters is drawn or typed by hand: a typestate graph is LeanFM's own
bisimulation classes laid out by depth, a rule is Faithful.rules written by Formula.symbols, and a
transcript is the request a client sends and an excerpt of the answer LeanFM gives.

Run from the LeanFM root (compiled: interpreted, the checker runs for a minute):
  lake -d book/lean build ctl-book-example && book/lean/.lake/build/bin/ctl-book-example
  python3 scripts/svg_to_pdf.py book/generated/ctl-*.svg
  for f in book/generated/ctl-*-ts-*.dot; do dot -Tpdf "$f" -o "${f%.dot}.pdf"; done
-/

namespace CtlBookExample
open Lean LeanFM LeanFM.SessionTools LeanFM.SessionCtl.Faithful

def out := "book/generated/"

def listing (body : String) : String :=
  LeanFMBook.BookListing.listingWith ",basicstyle=\\ttfamily\\footnotesize,breaklines=true" (body.trimAscii.toString)

def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD ""
def strs (j : Json) (k : String) : List String :=
  match j.getObjValD k with
  | .arr a => a.toList.filterMap fun (x : Json) => x.getStr?.toOption
  | _ => []

def withLean (text : String) (more : List (String × Json) := []) : Json :=
  Json.mkObj ([("lean", Json.str text)] ++ more)

/-- Run a tool; a refusal is a generator failure, never a silent gap in the book. -/
def tool (name : String) (r : Except String Json) : IO Json :=
  match r with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"{name}: {e}"

def write (name body : String) : IO Unit := IO.FS.writeFile (out ++ name) body

def tex (t : String) : String := t.foldl (fun acc ch => acc ++ match ch with
  | '_' => "\\_" | '&' => "\\&" | '#' => "\\#" | '%' => "\\%" | '{' => "\\{" | '}' => "\\}" | '$' => "\\$" | ch => ch.toString) ""

/-- An answer cut down for print: long strings and arrays shortened, and only the keys asked for. -/
partial def trim (j : Json) (maxStr : Nat := 150) (maxArr : Nat := 6) : Json :=
  match j with
  | .str s => if s.length > maxStr then .str ((s.take maxStr).toString ++ " ...") else .str s
  | .arr a =>
    let kept := (a.toList.take maxArr).map (trim · maxStr maxArr)
    .arr (if a.size > maxArr then (kept ++ [Json.str s!"... {a.size - maxArr} more"]).toArray else kept.toArray)
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, trim v maxStr maxArr))
  | other => other

def pick (j : Json) (keys : List String) : Json :=
  Json.mkObj (keys.filterMap fun k => match j.getObjVal? k with | .ok v => some (k, v) | .error _ => none)

/-- A request and the answer's chosen keys, as a client sees them over MCP. -/
def transcript (toolName : String) (args : Json) (answer : Json) (keys : List String) (maxStr : Nat := 150) : String :=
  listing s!"tools/call {toolName}\n{(trim args 400 4).pretty 96}\n\nanswer (excerpt)\n{(trim (pick answer keys) maxStr).pretty 96}"

/-- A protocol's checker model and typestates, from its text. -/
def typestatesOf (text : String) : IO (LGraph × Typestates) := do
  let p ← IO.ofExcept (parseProtocol (withLean text))
  let (d, _) ← IO.ofExcept (p.global.draft p.name)
  let g ← IO.ofExcept (modelOfDraft d)
  return (g, typestates g)

/-- The typestate graph for Graphviz: each class a box named by its last message (a double border
where the session may stop), the start marked by an arrow, an ended session's stutter a loop. dot
only places the boxes; the classes and their steps are LeanFM's. Themes: light, dark, cover. -/
def dotOf (t : Typestates) (theme : String) : String := Id.run do
  let (ink, fill, bg) := match theme with
    | "dark" => ("#e8e8eb", "#22242a", "#121214")
    | "cover" => ("#e2b94b", "#1e3a5e", "#1e3a5e")
    | _ => ("#141416", "#f7f7f9", "#ffffff")
  let start := t.final[0]!
  let esc := fun (x : String) => x.replace "\"" "\\\""
  let mut out := s!"digraph T \{\n  rankdir=LR; bgcolor=\"{bg}\"; nodesep=0.25; ranksep=0.45; margin=0.1;\n" ++
    s!"  node [shape=box, style=\"rounded,filled\", color=\"{ink}\", fillcolor=\"{fill}\", fontcolor=\"{ink}\", fontname=\"Helvetica\", fontsize=11, penwidth=1.3, height=0.32];\n" ++
    s!"  edge [color=\"{ink}\", arrowsize=0.7, penwidth=1.2];\n  s [shape=point, width=0.08, color=\"{ink}\"];\n  s -> t{start};\n"
  for c in [0:t.count] do
    let (msg, ends) := t.labelOf c
    out := out ++ s!"  t{c} [label=\"{esc (msg.getD "start")}\"{if ends then ", peripheries=2" else ""}];\n"
  for c in [0:t.count] do
    for d in t.next[c]! do
      out := out ++ s!"  t{c} -> t{d};\n"
  return out ++ "}\n"

/-- Each thread's typestates for Graphviz, each thread in its own box (selfhost.session.threads):
the boxes are separate machines, each with its own position, never one machine of their positions.
A fork step in a thread is drawn as a dashed arrow to the start of each branch it forks. -/
def dotOfThreads (ts : List (LeanFM.SessionCtl.Threads.Thread × Typestates)) (theme : String) : String := Id.run do
  let (ink, fill, bg) := match theme with
    | "dark" => ("#e8e8eb", "#22242a", "#121214")
    | "cover" => ("#e2b94b", "#1e3a5e", "#1e3a5e")
    | _ => ("#141416", "#f7f7f9", "#ffffff")
  let esc := fun (x : String) => x.replace "\"" "\\\""
  let mut out := s!"digraph T \{\n  rankdir=LR; bgcolor=\"{bg}\"; nodesep=0.25; ranksep=0.45; margin=0.1; compound=true;\n" ++
    s!"  node [shape=box, style=\"rounded,filled\", color=\"{ink}\", fillcolor=\"{fill}\", fontcolor=\"{ink}\", fontname=\"Helvetica\", fontsize=11, penwidth=1.3, height=0.32];\n" ++
    s!"  edge [color=\"{ink}\", arrowsize=0.7, penwidth=1.2];\n"
  -- the start node of each thread, for the fork arrows
  let mut starts : List (String × String) := []
  for ((th, _), k) in ts.zipIdx do
    starts := starts ++ [(th.name, s!"k{k}s")]
  for ((th, t), k) in ts.zipIdx do
    out := out ++ s!"  subgraph cluster_{k} \{\n    label=\"{esc th.name}\"; fontcolor=\"{ink}\"; color=\"{ink}\"; fontname=\"Helvetica\"; fontsize=10; style=dashed;\n" ++
      s!"    k{k}s [shape=point, width=0.08, color=\"{ink}\"];\n    k{k}s -> k{k}t{t.final[0]!};\n"
    for c in [0:t.count] do
      let (msg, ends) := t.labelOf c
      out := out ++ s!"    k{k}t{c} [label=\"{esc (msg.getD "start")}\"{if ends then ", peripheries=2" else ""}];\n"
    for c in [0:t.count] do
      for d in t.next[c]! do
        out := out ++ s!"    k{k}t{c} -> k{k}t{d};\n"
    out := out ++ "  }\n"
  -- a fork step forks the threads named for it: dashed to each one's start
  for ((th, t), k) in ts.zipIdx do
    for c in [0:t.count] do
      let (msg, _) := t.labelOf c
      if let some m := msg then
        if m.startsWith "parallel block " || m.startsWith "accept block " then
          for (child, node) in starts do
            if child.startsWith (th.name ++ " / ") && !((child.drop (th.name.length + 3)).toString.contains '/') then
              out := out ++ s!"  k{k}t{c} -> {node} [style=dashed, arrowhead=empty];\n"
  return out ++ "}\n"

/-- Write a typestate graph in every theme. -/
def writeDot (name : String) (t : Typestates) : IO Unit := do
  for theme in ["light", "dark", "cover"] do
    IO.FS.writeFile s!"book/generated/{name}-ts-{theme}.dot" (dotOf t theme)

/-- The rules as a transition table: one formula per line, as session_ctl writes them. -/
def rulesText (t : Typestates) : String :=
  "\n".intercalate ((rules t).map fun (_, f) => (LeanFM.Logic.Dag.ofFormula f).toSexpr)

/-- A truth table: one row per state of the protocol (its last message and whether it may stop),
one column per formula, each cell the formula's truth at that state as LeanFM's evaluator gives it. -/
def truthTable (text : String) (cols : List (String × String)) : IO String := do
  let p ← IO.ofExcept (parseProtocol (withLean text))
  let (d, _) ← IO.ofExcept (p.global.draft p.name)
  let tm ← IO.ofExcept (LeanFM.Logic.parseDraft d)
  let some m := LeanFM.Logic.buildModel tm | throw (IO.userError "the protocol's model is too large")
  let sets ← cols.mapM fun (_, f) => do
    let φ ← IO.ofExcept (LeanFM.Logic.parseFormula (Json.str f))
    pure (LeanFM.Logic.Model.sat m φ)
  let rowName (i : Nat) : String :=
    let n := m.nodes[i]!
    let msg := (n.message.map fun x => s!"just after {x}").getD "start"
    if m.task.terminals.contains n.state then msg ++ ", may stop" else msg
  let numbered := (List.range cols.length).map (· + 1)
  let header := "state & " ++ " & ".intercalate (numbered.map fun k => s!"({k})") ++ " \\\\"
  let key := "\\begin{center}\\begin{tabular}{@{}rl@{}}\n" ++ "\n".intercalate ((numbered.zip cols).map fun (k, (h, _)) =>
    s!"({k}) & \\texttt\{{h}} \\\\") ++ "\n\\end{tabular}\\end{center}\n"
  let rows := (List.range m.nodes.size).map fun i =>
    rowName i ++ " & " ++ " & ".intercalate (sets.map fun z => if z[i]?.getD false then "T" else "F") ++ " \\\\"
  return key ++ "\\begin{center}\\begin{tabular}{@{}l" ++ String.join (cols.map fun _ => "c") ++ "@{}}\n\\toprule\n" ++ header ++ "\n\\midrule\n" ++
    "\n".intercalate rows ++ "\n\\bottomrule\n\\end{tabular}\\end{center}\n"

def images : String := "structure GetImage where
  id : String

structure Image where
  imageId : Header String
  contentLength : Header Nat
  cacheControl : Header String
  cached : cacheControl = \"max-age=3600\" or cacheControl = \"no-store\"
  small : size <= 5000000
  measured : contentLength = size

protocol Images (Browser, Server) {
  g: GetImage from Browser to Server route \"GET /images/{id}\";
  choice {
    i: Image from Server to Browser cause g status 200 media \"image/png\" where i.imageId = g.id;
  } or {
    NotFound from Server to Browser cause g status 404;
  }
}"

/-! `include`, shown on a login that mints `sid` and an order protocol that is given it as `token`. -/

/-- The site's own messages: LoggedIn mints the session id sid, Logout names it again. -/
def siteStructs : String := "structure Login where
  user : String
structure LoggedIn where
  sid : Header (Fresh String)
structure Logout where
  sid : Header (Link String)
"

/-- The order's messages, carrying the session id under `tokenField`. -/
def orderStructs (tokenField : String) : String := s!"structure Create where
  {tokenField} : Header (Link String)
  item : String
structure Made where
  {tokenField} : Header (Link String)
  orderId : Fresh String
"

def includeStructs (tokenField : String) : String := siteStructs ++ orderStructs tokenField

def includeProtocols : String := "protocol Order (Client, Shop) given token {
  c: Create from Client to Shop;
  Made from Shop to Client cause c;
}

protocol Site (Customer, Store) {
  l: Login from Customer to Store;
  i: LoggedIn from Store to Customer cause l;
  include Order Customer Store with token = i.sid;
  o: Logout from Customer to Store;
  Bye from Store to Customer cause o;
}"

def pastedProtocol : String := "protocol Site (Customer, Store) {
  l: Login from Customer to Store;
  LoggedIn from Store to Customer cause l;
  c: Create from Customer to Store;
  Made from Store to Customer cause c;
  o: Logout from Customer to Store;
  Bye from Store to Customer cause o;
}"

def main : IO Unit := do
  IO.FS.createDirAll out
  let order ← IO.FS.readFile "examples/sessions/PlaceOrder.leanfm"
  let goserver ← IO.FS.readFile "projects/GoServer/source/cmd/demo/static/session/goserver.leanfm"

  /- Start here: designing TicTacToe with LeanFM (book chapter start). The first draft lets the
     players trade moves forever; LeanFM disproves that every game ends; one bound fixes it. -/
  -- the protocol is examples/sessions/TicTacToe.leanfm; the draft is the same loop without its bound
  let tttFile ← IO.FS.readFile "examples/sessions/TicTacToe.leanfm"
  let ttt := match (tttFile.splitOn "protocol TicTacToe").drop 1 with
    | rest :: _ => "protocol TicTacToe" ++ ((rest.splitOn "\nrequirements {").headD rest).trimAsciiEnd.toString
    | [] => ""
  let tttDraft := (ttt.replace "  loop Round at most 5 {\n" "  loop Round {\n").replace
    "  } otherwise {\n    Result from Referee to X;\n    Result from Referee to O;\n  }\n}" "  }\n}"
  write "ctl-tictactoe-draft.tex" (listing tttDraft)
  write "ctl-tictactoe.tex" (listing ttt)
  for theme in ["light", "dark"] do
    let d ← tool "session_diagram" (diagram (withLean tttDraft [("theme", Json.str theme)]))
    write s!"ctl-tictactoe-{theme}.svg" (str d "svg")
  let ends ← tool "session_ctl" (ctl (withLean tttDraft [("formula", Json.str "(inevitably (on Result))")]))
  write "ctl-tictactoe-draft-ends.tex" (listing (str ends "verdict" ++ ": " ++ str ends "reading" ++ "\n" ++ str ends "report"))
  let tttChecks : List (String × String) :=
    [ ("Every game ends with a result", "(inevitably (on Result))")
    , ("O moves only after the game starts", "(precedes (on Joined) (on MoveO))")
    , ("O moves only when told it is its turn", "(precedes (on OTurn) (on MoveO))")
    , ("Every move by X is answered", "(stronglyImplies (on MoveX) (inevitably (or (on OTurn) (on Result))))")
    , ("A game can always still end", "(always (possibly stop))") ]
  let mut tttRows : Array String := #[]
  for (sentence, f) in tttChecks do
    let r ← tool "session_ctl" (ctl (withLean ttt [("formula", Json.str f)]))
    tttRows := tttRows.push s!"{sentence} & \\texttt\{{f}} & {str r "verdict"} \\\\"
  write "ctl-tictactoe-checks.tex" ("{\\footnotesize\\begin{tabular}{@{}p{.3\\textwidth}p{.5\\textwidth}l@{}}\n\\toprule\nRequirement & Formula & Verdict \\\\\n\\midrule\n" ++
    "\n".intercalate tttRows.toList ++ "\n\\bottomrule\n\\end{tabular}}\n")

  /- Part I: the language -/
  -- include: the same protocol written with include and with Order's body pasted in place
  let withInclude := includeStructs "token" ++ "\n" ++ includeProtocols
  let pasted := includeStructs "sid" ++ "\n" ++ pastedProtocol
  -- the listings show the checked text: every field the protocols name is declared in it
  write "ctl-include.tex" (listing withInclude)
  write "ctl-include-pasted.tex" (listing pasted)
  for theme in ["light", "dark"] do
    let d ← tool "session_diagram" (diagram (withLean withInclude [("theme", Json.str theme)]))
    write s!"ctl-include-{theme}.svg" (str d "svg")
  let incF ← tool "session_ctl" (ctl (withLean withInclude [("faithful", Json.mkObj [("lean", Json.str pasted)])]))
  write "ctl-include-faithful.tex" (listing (str incF "reading"))
  write "ctl-images.tex" (listing images)
  write "ctl-placeorder.tex" (listing order)
  for theme in ["light", "dark"] do
    for (name, text) in [("images", images), ("placeorder", order)] do
      let d ← tool "session_diagram" (diagram (withLean text [("theme", Json.str theme)]))
      write s!"ctl-{name}-{theme}.svg" (str d "svg")
  let c ← tool "session_check" (check (withLean order))
  let proj := c.getObjValD "projections"
  write "ctl-placeorder-locals.tex" (LeanFMBook.BookListing.projectionListings ",basicstyle=\\ttfamily\\footnotesize,breaklines=true"
    (["Client", "Shop", "Bank"].map fun r => (r, str (proj.getObjValD r) "local")))
  write "ctl-placeorder-check.tex" (listing (str c "reading"))
  -- the standards a protocol already is: the server's HTTP API as OpenAPI, the messages as protobuf
  let imgApi ← tool "session_openapi" (openapi (withLean images [("role", Json.str "Server")]))
  write "ctl-images-openapi.tex" (listing (str imgApi "code"))
  write "ctl-images-openapi-reading.tex" (str imgApi "reading")
  let orderTypes ← tool "session_types" (types (withLean order))
  write "ctl-placeorder-proto.tex" (listing (str orderTypes "proto"))
  let race := "protocol Race (Client, Shop) {\n  choice {\n    Cancel from Client to Shop;\n  } or {\n    Ship from Shop to Client;\n  }\n}"
  let blind := "protocol Blind (Client, Shop, Bank) {\n  h: Hold from Client to Bank;\n  choice {\n    Capture from Shop to Bank;\n    Ship from Shop to Client;\n  } or {\n    SoldOut from Shop to Client;\n  }\n}"
  for (name, text) in [("race", race), ("blind", blind)] do
    let r ← tool "session_check" (check (withLean text))
    write s!"ctl-{name}.tex" (listing text)
    write s!"ctl-{name}-issues.tex" (listing ("\n".intercalate (strs r "issues")))
  -- where clauses run on a log: the client pays 12 against a quote of 10
  let wrongAmount := json% [
    {id: "e1", session: "7", «from»: "Client", to: "Shop", label: "CreateOrder"},
    {id: "e2", session: "7", «from»: "Shop", to: "Client", label: "Quote", cause: "e1", fields: {price: 10}},
    {id: "e3", session: "7", «from»: "Client", to: "Shop", label: "Pay", cause: "e2", fields: {amount: 12}}]
  let wf ← tool "session_conform" (conform (withLean order [("events", wrongAmount), ("allowIncomplete", Json.bool true)]))
  write "ctl-where-log.tex" (listing ("\n".intercalate ((match wrongAmount with | .arr a => a.toList | _ => []).map Json.compress)))
  write "ctl-where.tex" (listing (str wf "reading"))
  -- units (selfhost.session.units): a protocol that keeps them, conditions that do not, and sentences
  let oven (cond : String) := "structure Order where\n  bake : Measure \"s\" Nat\n  sent : Point \"ms\" Nat\n\nstructure Done where\n  took : Measure \"s\" Nat\n  mass : Measure \"g\" Nat\n  ended : Point \"ms\" Nat\n\nprotocol Oven (Client, Baker) {\n  o: Order from Client to Baker;\n  d: Done from Baker to Client cause o\n    where " ++ cond ++ ";\n}"
  let good := "d.took <= o.bake + 60 \"s\" and d.mass <= 300 \"g\""
  let _ ← tool "session_check" (check (withLean (oven good)))
  write "units-protocol.tex" (listing (oven good))
  let mut refusals : List String := []
  for c in ["d.took <= d.mass", "d.took <= 300", "d.ended + o.sent > 0", "d.ended - o.sent <= d.took"] do
    match check (withLean (oven c)) with
    | .ok _ => throw <| IO.userError s!"units: {c} was accepted"
    | .error e => refusals := refusals ++ [(e.splitOn "where ").getLastD e]
  write "units-refused.tex" (listing ("\n\n".intercalate refusals))
  -- money and interest (selfhost.session.units), and the slips units catch in them
  let bakery (pay statement : String) := "structure Ask where\n  loaves : Measure \"{loaf}\" Nat\n  price : Measure \"{cent}/{loaf}\" Nat\n\nstructure Pay where\n  amount : Measure \"{cent}\" Nat\n\nstructure Statement where\n  balance : Measure \"{cent}\" Nat\n  rate : Measure \"%/month\" Nat\n\nprotocol Tab (Client, Baker) {\n  a: Ask from Client to Baker;\n  p: Pay from Client to Baker\n    where p.amount = " ++ pay ++ ";\n  s: Statement from Baker to Client;\n  t: Statement from Baker to Client\n    where t.balance * 100 \"%\" <= " ++ statement ++ ";\n}"
  let buys := "a.price * a.loaves"
  let grows := "s.balance * (100 \"%\" + s.rate * 1 \"month\")"
  let _ ← tool "session_check" (check (withLean (bakery buys grows)))
  write "units-money.tex" (listing (bakery buys grows))
  let mut slips : List String := []
  for (b, g) in [("a.loaves", grows), ("a.price", grows), (buys, "s.balance * (100 \"%\" + s.rate)"), (buys, "s.balance * (100 \"%\" + s.rate * 30 \"day\")")] do
    match check (withLean (bakery b g)) with
    | .ok _ => throw <| IO.userError s!"units: {b}, {g} was accepted"
    | .error e => slips := slips ++ [(e.splitOn "where ").getLastD e]
  write "units-money-refused.tex" (listing ("\n\n".intercalate slips))
  -- a locked exchange rate: a late send, and a timely one refused, both caught in the log
  let remit := "structure Quote where\n  rate : Measure \"{centavo}/{cent}\" Nat\n  taken : Point \"ms@UTC\" Nat\n  sendBy : Point \"ms@UTC\" Nat\n\nstructure Send where\n  paid : Measure \"{cent}\" Nat\n\nstructure Accepted where\n  arrived : Point \"ms@UTC\" Nat\n  payout : Measure \"{centavo}\" Nat\n\nstructure Expired where\n  arrived : Point \"ms@UTC\" Nat\n\nprotocol Remit (Sender, Provider) {\n  q: Quote from Provider to Sender where q.taken <= q.sendBy;\n  s: Send from Sender to Provider cause q;\n  choice {\n    a: Accepted from Provider to Sender cause s\n      where a.arrived <= q.sendBy and a.payout = s.paid * q.rate;\n  } or {\n    e: Expired from Provider to Sender cause s\n      where e.arrived > q.sendBy;\n  }\n}"
  write "units-remit.tex" (listing remit)
  let ev (id l s d : String) (c : List (String × Json)) (f : List (String × Json)) :=
    Json.mkObj ([("id", Json.str id), ("session", "1"), ("label", Json.str l), ("from", Json.str s), ("to", Json.str d), ("fields", Json.mkObj f)] ++ c)
  let mut remitRows : List String := []
  for (what, l, at_, pay, want) in [("Accepted, arrived 900, payout 5600", "Accepted", 900, [("payout", (5600 : Json))], true),
      ("Accepted, arrived 1001, payout 5600", "Accepted", 1001, [("payout", 5600)], false), ("Expired, arrived 900", "Expired", 900, [], false)] do
    let r ← tool "session_conform" (conform (withLean remit [("events", Json.arr #[ev "1" "Quote" "Provider" "Sender" [] [("rate", 56), ("taken", 0), ("sendBy", 1000)],
      ev "2" "Send" "Sender" "Provider" [("cause", "1")] [("paid", 100)],
      ev "3" l "Provider" "Sender" [("cause", "2")] ([("arrived", toJson (at_ : Nat))] ++ pay)])]))
    if (str r "verdict" == "conforms") != want then throw <| IO.userError s!"units: {what} gave {str r "verdict"}"
    remitRows := remitRows ++ [s!"{what}\n  {str r "reading"}"]
  -- the questions session_check asks, which never change its verdict (selfhost.session.questions)
  let questionsOf (t : String) : IO (List String) := do
    let j ← tool "session_check" (check (withLean t))
    if str j "verdict" != "ok" then throw <| IO.userError s!"units: questions changed a verdict: {str j "reading"}"
    return match j.getObjValD "questions" with | .arr a => a.toList.map (str · "text") | _ => []
  if (← questionsOf remit) != [] then throw <| IO.userError "units: the remittance still has questions"
  let vague := ((remit.replace "  taken : Point \"ms@UTC\" Nat\n" "").replace " where q.taken <= q.sendBy" "").replace "  payout : Measure" "  parcels : Nat\n  payout : Measure"
  let bolt := "structure Bolt where\n  cut : Measure \"mm\" Nat\n\nprotocol Cut (Customer, Shop) {\n  Ask from Customer to Shop;\n  b: Bolt from Shop to Customer where b.cut = 100 \"mm\";\n}"
  let asked := (← questionsOf vague) ++ (← questionsOf bolt)
  if asked.length != 3 then throw <| IO.userError s!"units: {asked.length} questions"
  write "units-questions.tex" (listing ("\n\n".intercalate asked))
  write "units-remit-log.tex" (listing ("\n\n".intercalate remitRows))
  let sentences := ["`Done` with `mass <= 300 g`", "`Done` with `mass <= 300 s`", "`Done` weighing at most 300 g", "`Done` by 5pm", "`Done` within 2 business days"].map ("WHEN `Order` is sent THE SYSTEM SHALL send " ++ ·)
  let trs := sentences.map fun t => LeanFM.Ears.translate ["Order", "Done"] { id := "1.1", text := t }
  let decided := LeanFM.KiroView.decideAll (withLean (oven good)) trs
  if decided.map (·.1) != ["proved", "refused", "sorry", "sorry", "sorry"] then throw <| IO.userError s!"units: sentences decided {decided.map (·.1)}"
  write "units-ears.tex" (listing ("\n\n".intercalate ((sentences.zip (trs.zip decided)).map fun (t, tr, (v, why, _)) =>
    t ++ "\n  " ++ (match tr.formula with | some f => f ++ "\n  " | none => "") ++ v ++ (if v == "proved" then "" else ": " ++ why))))
  -- a bound from an earlier message (selfhost.session.dependent): LeanFM's own page offset
  let leanfm ← IO.FS.readFile "LeanFM/LLMGenerated/LeanFM.leanfm"
  let ls := leanfm.splitOn "\n"
  -- excerpts, verbatim: the two structures, and the request that one bounds by the other
  let structs := (ls.dropWhile fun l => !l.startsWith "/-- A page the view asks for").takeWhile (· != "structure Load where")
  write "dependent-protocol.tex" (listing ("\n".intercalate (["-- from LeanFM/LLMGenerated/LeanFM.leanfm"] ++ (structs.reverse.dropWhile (·.trimAscii.isEmpty)).reverse)))
  let pageLine := (ls.find? fun l => (l.splitOn "p: Page from View").length > 1).getD ""
  write "dependent-request.tex" (listing ("-- from LeanFM/LLMGenerated/LeanFM.leanfm\n" ++ pageLine.trimAscii.toString))
  let mcpTypes ← tool "session_types" (types (withLean leanfm [("protocolName", "LeanFMMcp")]))
  let generated := (str mcpTypes "leanTypes").splitOn "\n"
  let dep := (generated.dropWhile fun l => (l.splitOn "A Page whose bound").length == 1).takeWhile (· != "end LeanFMMcpTypes")
  write "dependent-types.tex" (listing ("\n".intercalate dep))
  let unhandled := "structure Shown where\n  count : Nat\n\nstructure Page where\n  offset : Nat\n\nprotocol P (A, B) {\n  q: Ask from A to B;\n  s: Shown from B to A cause q;\n  p: Page from A to B where p.offset <= s.count;\n  Paged from B to A cause p;\n}"
  let ur ← tool "session_check" (check (withLean unhandled))
  write "dependent-unhandled.tex" (listing unhandled)
  write "dependent-issues.tex" (listing ("\n".intercalate (strs ur "issues")))
  -- two sessions in one log without session ids: told apart by their causes
  let interleaved := json% [
    {id: "a1", «from»: "Browser", to: "Server", label: "GetImage", fields: {id: "cat"}},
    {id: "b1", «from»: "Browser", to: "Server", label: "GetImage", fields: {id: "dog"}},
    {id: "b2", «from»: "Server", to: "Browser", label: "NotFound", cause: "b1"},
    {id: "a2", «from»: "Server", to: "Browser", label: "Image", cause: "a1", fields: {imageId: "cat"}}]
  let ic ← tool "session_conform" (conform (withLean images [("events", interleaved)]))
  -- a raw body's size against its Content-Length header (selfhost.session.wire-constraints)
  let wrongLength := json% [
    {id: "a1", «from»: "Browser", to: "Server", label: "GetImage", fields: {id: "cat"}},
    {id: "a2", «from»: "Server", to: "Browser", label: "Image", cause: "a1",
     fields: {imageId: "cat", contentLength: "48213", cacheControl: "no-store", size: "48000"}}]
  let wl ← tool "session_conform" (conform (withLean images [("events", wrongLength)]))
  write "ctl-images-size-log.tex" (listing ("\n".intercalate ((match wrongLength with | .arr a => a.toList | _ => []).map Json.compress)))
  write "ctl-images-size.tex" (listing (str wl "reading" ++ "\n" ++ "\n".intercalate (strs wl "issues")))
  write "ctl-interleaved-log.tex" (listing ("\n".intercalate ((match interleaved with | .arr a => a.toList | _ => []).map Json.compress)))
  write "ctl-interleaved.tex" (listing (str ic "reading" ++ "\n\nderived sessions:\n" ++ "\n".intercalate
    ((match (ic.getObjValD "derivedSessions").getObjValD "sessions" with | .arr a => a.toList | _ => []).map fun s => s!"  {str s "key"}: events {(s.getObjValD "events").compress}")))
  -- GoServer: games as sessions of their own, and a seat that joins a person and a game
  let lines := goserver.splitOn "\n"
  let block := fun (name : String) =>
    let from_ := lines.dropWhile (fun l => !l.startsWith s!"protocol {name} ")
    "\n".intercalate ((from_.takeWhile (· != "}")) ++ ["}"])
  -- excerpts of a file the book checks whole say where they are from (selfhost.book.listings)
  let goserverPath := "projects/GoServer/source/cmd/demo/static/session/goserver.leanfm"
  write "ctl-goserver-gamep.tex" (listing (s!"-- from {goserverPath}\n" ++ block "GameP"))
  write "ctl-goserver-seatp.tex" (listing (s!"-- from {goserverPath}\n" ++ block "SeatP"))
  let persons ← IO.FS.readFile "projects/GoServer/events/two-persons.json"
  let personsJ ← IO.ofExcept (Json.parse persons)
  let gc ← tool "session_conform" (conform (withLean goserver [("events", personsJ), ("allowIncomplete", Json.bool true)]))
  let sessions := match (gc.getObjValD "derivedSessions").getObjValD "sessions" with | .arr a => a.toList | _ => []
  write "ctl-goserver-conform.tex" (listing (str gc "reading" ++ "\n\n" ++ "\n".intercalate (sessions.take 12 |>.map fun s =>
    let parents := strs s "parents"
    s!"{str s "key"}: {(match s.getObjValD "events" with | .arr a => a.size | _ => 0)} events" ++
      (if parents.isEmpty then (match s.getObjValD "parent" with | .str p => s!", child of {p}" | _ => "") else s!", joins {", ".intercalate parents}"))))

  /- Part II: the reduction to CTL -/
  let (_, imgT) ← typestatesOf images
  writeDot "ctl-images" imgT
  write "ctl-images-rules.tex" (listing (rulesText imgT))
  -- what a deployment can do: unrelated pairs, and a deadlock a buffer makes possible (selfhost.session.buffers)
  let unrelated := "protocol Pairs (A, B, C, D) {\n  X from A to B;\n  Y from C to D;\n}"
  let jam := "protocol Jam (A, B[1], C) {\n  X from A to B;\n  Y from C to B;\n}"
  let ru ← tool "session_realizable" (realizable (withLean unrelated))
  let rj ← tool "session_realizable" (realizable (withLean jam))
  let waits (j : Json) : List String := match j.getObjValD "waiting" with
    | .obj kv => kv.toList.map fun (r, v) => s!"  {r} waits to: {", ".intercalate ((v.getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption))}"
    | _ => []
  let boxes (j : Json) : List String := match j.getObjValD "inboxes" with
    | .obj kv => kv.toList.map fun (r, v) => s!"  {r}'s inbox: {", ".intercalate ((v.getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption))}"
    | _ => []
  write "ctl-realizable-pairs.tex" (listing unrelated)
  write "ctl-realizable-pairs-answer.tex" (listing (str ru "reading"))
  write "ctl-realizable-jam.tex" (listing jam)
  write "ctl-realizable-jam-answer.tex" (listing ("\n".intercalate ([str rj "reading"] ++ boxes rj ++ waits rj)))
  -- CTL in a page of Lean: the part of book/examples/CtlTiny.lean between its markers, which
  -- make check compiles with its guards, so the book prints only code that runs (Chapter 4)
  let tiny ← IO.FS.readFile "book/examples/CtlTiny.lean"
  let core := match tiny.splitOn "-- @book begin\n" with
    | [_, rest] => (rest.splitOn "-- @book end").headD ""
    | _ => ""
  if core.isEmpty then throw (IO.userError "book/examples/CtlTiny.lean has no @book markers")
  write "ctl-lean-core.tex" ("\\begin{lstlisting}[language=Lean,basicstyle=\\ttfamily\\footnotesize]\n" ++ core.trimAsciiEnd.toString ++ "\n\\end{lstlisting}\n")
  -- the same formulas as columns of a truth table over the protocol's states (Chapter 4)
  write "ctl-images-truth.tex" (← truthTable images
    [("on GetImage", "(on GetImage)"), ("stop", "stop"), ("someNext (state NotFound stop)", "(someNext (state NotFound stop))"),
     ("possibly (on NotFound)", "(possibly (on NotFound))"), ("inevitably stop", "(inevitably stop)"),
     ("always (possibly stop)", "(always (possibly stop))")])
  let (orderG, orderT) ← typestatesOf order
  writeDot "ctl-placeorder" orderT
  write "ctl-placeorder-rules.tex" (listing (rulesText orderT))
  write "ctl-placeorder-counts.tex" s!"{orderG.size} checker nodes, {orderT.count} typestates, lookahead {orderT.lookahead}"
  -- one construct at a time: what each costs in typestates and lookahead
  let constructs : List (String × String × String) :=
    [ ("sequence", "a request and its answer", "protocol Seq (A, B) {\n  q: Ask from A to B;\n  Answer from B to A cause q;\n}")
    , ("choice", "an answer of two kinds", images)
    , ("loop", "ask again until done", "protocol Poll (A, B) {\n  loop L {\n    choice {\n      q: Ask from A to B;\n      Answer from B to A cause q;\n      continue L;\n    } or {\n      Bye from A to B;\n    }\n  }\n}")
    , ("bounded loop", "at most three tries", "protocol Retry (A, B) {\n  loop Try at most 3 {\n    q: Ask from A to B;\n    choice {\n      Ok from B to A cause q;\n    } or {\n      Busy from B to A cause q;\n      continue Try;\n    }\n  } otherwise {\n    GiveUp from A to B;\n  }\n}")
    , ("parallel", "two independent requests", "protocol Both (A, B, C) {\n  parallel {\n    q: Ask from A to B;\n    Answer from B to A cause q;\n  } and {\n    r: Ask2 from A to C;\n    Answer2 from C to A cause r;\n  }\n}") ]
  let mut crow : Array String := #[]
  for (name, what, text) in constructs do
    let (_, t) ← typestatesOf text
    if name != "choice" then write s!"ctl-construct-{name.replace " " "-"}.tex" (listing text)
    -- each thread its own machine (selfhost.session.threads): the counts add up over the threads
    let p ← IO.ofExcept (parseProtocol (Json.mkObj [("lean", Json.str text)]))
    let threads := LeanFM.SessionCtl.Threads.threads p.name p.global
    let per ← threads.mapM fun th => do pure (th, ← IO.ofExcept (th.typestates LeanFM.SessionCtl.sessionBounds))
    let count := per.foldl (fun n (_, x) => n + x.count) 0
    let look := per.foldl (fun n (_, x) => max n x.lookahead) 0
    let nodes := per.foldl (fun n (_, x) => n + x.graph.size) 0
    let det := per.all fun (_, x) => x.deterministic
    crow := crow.push s!"{name} & {what} & {nodes} & {count} & {look} & {if det then "yes" else "no"} \\\\"
    if name == "parallel" then
      for theme in ["light", "dark", "cover"] do
        IO.FS.writeFile s!"book/generated/ctl-parallel-ts-{theme}.dot" (dotOfThreads per theme)
      write "ctl-parallel-counts.tex" s!"{threads.length} threads of {", ".intercalate (per.map fun (_, x) => toString x.count)} typestates, {count} in all; the interleaved product has {t.count}, with lookahead {t.lookahead}"
    if name == "bounded loop" then
      writeDot "ctl-retry" t
      -- the name of the start typestate needs lookahead 4: as a tree it is large, as a DAG it is not
      let rs := rules t
      let lines := rs.map fun (n, f) => let d := LeanFM.Logic.Dag.ofFormula f; s!"{n}: {d.treeSize 1000000000} nodes as a tree, {d.size} distinct subformulas"
      write "ctl-retry-sizes.tex" (listing ("\n".intercalate lines))
      let start := LeanFM.Logic.Dag.ofFormula ((rs.headD ("", .tt)).2)
      write "ctl-retry-start.tex" (listing start.toSexprPretty)
      write "ctl-retry-start-english.tex" (listing start.toReadingIndented)
      -- hidden state per message name (selfhost.session.bits), from the same function session_ctl uses
      let brows := (bitsOf t).map fun (n, k, b) => s!"\\texttt\{{n}} & {k} & {b} \\\\"
      write "ctl-retry-bits.tex" ("\\begin{tabular}{@{}lrr@{}}\n\\toprule\nMessage & Typestates & Bits \\\\\n\\midrule\n" ++ "\n".intercalate brows ++ "\n\\bottomrule\n\\end{tabular}\n")
  write "ctl-constructs.tex" ("\\begin{tabular}{@{}llrrrl@{}}\n\\toprule\nConstruct & Example & Nodes & Typestates & Lookahead & Deterministic \\\\\n\\midrule\n" ++ "\n".intercalate crow.toList ++ "\n\\bottomrule\n\\end{tabular}\n")
  -- the protocols LeanFM carries
  let corpus : List (String × String) :=
    [ ("Ping (examples)", "examples/sessions/Ping.leanfm"), ("PlaceOrder (examples)", "examples/sessions/PlaceOrder.leanfm")
    , ("Ride (examples)", "examples/sessions/Ride.leanfm"), ("BoundedRide (examples)", "examples/sessions/BoundedRide.leanfm")
    , ("UserLookup (examples)", "examples/sessions/UserLookup.leanfm"), ("OAuth sign-in", "examples/oauth/SessionType.leanfm")
    , ("LeanFM's own MCP protocol", "LeanFM/LLMGenerated/LeanFM.leanfm"), ("IslandUploads Socket", "reports/ctl-translation/faithful/islanduploads.leanfm")
    , ("Maqam audio period", "projects/Maqam/spec/Maqam.leanfm"), ("GoServer", "projects/GoServer/source/cmd/demo/static/session/goserver.leanfm") ]
  let mut rows : Array String := #[]
  for (name, path) in corpus do
    let text ← IO.FS.readFile path
    let (_, t) ← typestatesOf text
    -- each thread its own machine (selfhost.session.threads), as session_ctl counts them; the last
    -- column is what the interleaved product of every thread would have
    let p ← IO.ofExcept (parseProtocol (Json.mkObj [("lean", Json.str text)]))
    let threads := LeanFM.SessionCtl.Threads.threads p.name p.global
    let per ← threads.mapM fun th => do pure (← IO.ofExcept (th.typestates LeanFM.SessionCtl.sessionBounds))
    let nodes := per.foldl (fun n x => n + x.graph.size) 0
    let count := per.foldl (fun n x => n + x.count) 0
    let look := per.foldl (fun n x => max n x.lookahead) 0
    let ruleN := per.foldl (fun n x => n + (rules x).length) 0
    let det := per.all (·.deterministic)
    -- the counts the prose quotes, so they change with the protocol
    if name == "GoServer" || path == "LeanFM/LLMGenerated/LeanFM.leanfm" then
      let short := if name == "GoServer" then "goserver" else "leanfm"
      write s!"ctl-{short}-threads.tex" s!"{count} typestates in {threads.length} machines\\unskip"
      write s!"ctl-{short}-product.tex" s!"{t.count} typestates and lookahead ${t.lookahead}$\\unskip"
    rows := rows.push s!"{tex name} & {threads.length} & {nodes} & {count} & {look} & {ruleN} & {if det then "yes" else "no"} & {t.count} \\\\"
  -- eight columns fit the text width only small and with narrower gaps (scripts/book_overfull_check.py)
  write "ctl-corpus.tex" ("{\\small\\setlength{\\tabcolsep}{3.5pt}\\begin{tabular}{@{}lrrrrrlr@{}}\n\\toprule\nProtocol & Threads & Nodes & Typestates & Lookahead & Rules & Deterministic & Interleaved \\\\\n\\midrule\n" ++ "\n".intercalate rows.toList ++ "\n\\bottomrule\n\\end{tabular}}\n")
  -- faithfulness: a candidate that never answers 404, and the two branches that choose at different steps
  let no404 := images.replace "  choice {\n    i: Image from Server to Browser cause g status 200 media \"image/png\" where i.imageId = g.id;\n  } or {\n    NotFound from Server to Browser cause g status 404;\n  }" "  i: Image from Server to Browser cause g status 200 media \"image/png\" where i.imageId = g.id;"
  let fc ← tool "session_ctl" (ctl (withLean images [("faithful", Json.mkObj [("lean", Json.str no404)])]))
  write "ctl-images-no404.tex" (listing (str fc "reading"))
  let selfc ← tool "session_ctl" (ctl (withLean leanfm [("faithful", Json.mkObj [("lean", Json.str leanfm)])]))
  write "ctl-leanfm-self.tex" (listing (str selfc "reading"))
  -- the broken copy keeps a person refused another room in the lobby; the protocol ends their part
  let refusal := "RequestRejected from Server to Person cause r status 200;"
  let gsm := goserver.replace refusal (refusal ++ "\n                continue Lobby;")
  let gsc ← tool "session_ctl" (ctl (withLean goserver [("faithful", Json.mkObj [("lean", Json.str gsm)]), ("limits", Json.mkObj [("states", toJson (100000 : Nat))])]))
  -- the book shows this copy as unfaithful, so a change to GoServer that leaves it faithful stops here
  unless str gsc "verdict" == "unfaithful" do
    throw <| IO.userError s!"ctl-goserver-mutant: the broken GoServer is {str gsc "verdict"}, not unfaithful; change the copy"
  write "ctl-goserver-mutant.tex" (listing (str gsc "reading"))
  let draftOf := fun (s : String) => (Json.parse s).toOption.getD Json.null
  let two := draftOf "{\"id\": \"x\", \"states\": [\"s0\", \"s1\", \"s2\", \"s3\"], \"initial\": \"s0\", \"terminals\": [\"s3\"], \"transitions\": [{\"src\": \"s0\", \"dst\": \"s1\", \"message\": \"a\"}, {\"src\": \"s0\", \"dst\": \"s2\", \"message\": \"a\"}, {\"src\": \"s1\", \"dst\": \"s3\", \"message\": \"b\"}, {\"src\": \"s2\", \"dst\": \"s3\", \"message\": \"c\"}]}"
  let one := draftOf "{\"id\": \"y\", \"states\": [\"t0\", \"t1\", \"t3\"], \"initial\": \"t0\", \"terminals\": [\"t3\"], \"transitions\": [{\"src\": \"t0\", \"dst\": \"t1\", \"message\": \"a\"}, {\"src\": \"t1\", \"dst\": \"t3\", \"message\": \"b\"}, {\"src\": \"t1\", \"dst\": \"t3\", \"message\": \"c\"}]}"
  let vt := compare ((modelOfDraft two).toOption.getD default) ((modelOfDraft one).toOption.getD default)
  write "ctl-branching.tex" (listing s!"faithful: {vt.faithful}\nmethod: {vt.method}\npath: {vt.path}\nprotocol next: {vt.protocolNext}\ncandidate next: {vt.candidateNext}\nnote: {vt.note}")

  /- Part III: the MCP server -/
  let imgCheckArgs := withLean images
  write "ctl-mcp-check.tex" (transcript "session_check" (Json.mkObj [("lean", Json.str "protocol Images (Browser, Server) { ... }")])
    (← tool "session_check" (check imgCheckArgs)) ["verdict", "reading", "issues"])
  let sexpr := "(always (implies (on GetImage) (inevitably (or (on Image) (on NotFound)))))"
  write "ctl-mcp-ctl.tex" (transcript "session_ctl" (Json.mkObj [("lean", Json.str "protocol Images ..."), ("formula", Json.str sexpr)])
    (← tool "session_ctl" (ctl (withLean images [("formula", Json.str sexpr)]))) ["verdict", "notation", "reading", "report", "states"])
  let bad := "(not (someUntil (not (on GetImage)) (on NotFound)))"
  write "ctl-mcp-ctl-order.tex" (transcript "session_ctl" (Json.mkObj [("lean", Json.str "protocol Images ..."), ("formula", Json.str bad)])
    (← tool "session_ctl" (ctl (withLean images [("formula", Json.str bad)]))) ["verdict", "notation", "report"])
  let ev := "(always (implies (on GetImage) (possibly (on NotFound))))"
  let disp ← tool "session_ctl" (ctl (withLean images [("formula", Json.str "(always (implies (on GetImage) (allNext (on Image))))")]))
  write "ctl-mcp-ctl-disproved.tex" (transcript "session_ctl" (Json.mkObj [("lean", Json.str "protocol Images ..."), ("formula", Json.str "(always (implies (on GetImage) (allNext (on Image))))")])
    disp ["verdict", "notation", "report"])
  let _ := ev
  let sug ← tool "session_ctl" (ctl (withLean order))
  let sugRows := (match sug.getObjValD "suggestions" with | .arr a => a.toList | _ => []).map fun s =>
    s!"{str s "verdict"}: {str s "name"}\n  {str s "notation"}"
  write "ctl-mcp-suggest.tex" (listing (str sug "reading" ++ "\n\n" ++ "\n\n".intercalate sugRows))
  let rulesAns ← tool "session_ctl" (ctl (withLean images [("faithful", Json.str "rules")]))
  write "ctl-mcp-rules.tex" (transcript "session_ctl" (Json.mkObj [("lean", Json.str "protocol Images ..."), ("faithful", Json.str "rules")])
    rulesAns ["verdict", "typestates", "lookahead", "deterministic", "ruleCount", "rules"] 400)
  write "ctl-mcp-faithful.tex" (transcript "session_ctl" (Json.mkObj [("lean", Json.str "protocol Images ..."), ("faithful", Json.mkObj [("lean", Json.str "protocol Images ... (no NotFound branch)")])])
    fc ["verdict", "method", "path", "protocolNext", "candidateNext", "reading"] 300)
  -- limits: a warning, not a wall (selfhost.mcp.limits), through the MCP dispatcher as a client calls it
  let viaMcp := fun (args : Json) => do
    let r ← LeanFM.MCP.dispatchJson (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", toJson (1 : Nat)), ("method", Json.str "tools/call"),
      ("params", Json.mkObj [("name", Json.str "session_ctl"), ("arguments", args)])])
    let j ← IO.ofExcept (Json.parse r.body)
    pure ((j.getObjValD "result").getObjValD "structuredContent")
  let everyEnd := Json.mkObj [("inevitably", Json.str "stop")]
  let lowArgs := Json.mkObj [("lean", Json.str "protocol PlaceOrder ..."), ("formula", everyEnd), ("limits", Json.mkObj [("states", toJson (5 : Nat))])]
  let low ← viaMcp ((withLean order [("formula", everyEnd), ("limits", Json.mkObj [("states", toJson (5 : Nat))])]))
  let highArgs := Json.mkObj [("lean", Json.str "protocol PlaceOrder ..."), ("formula", everyEnd), ("limits", Json.mkObj [("states", toJson (40000 : Nat))])]
  let high ← viaMcp ((withLean order [("formula", everyEnd), ("limits", Json.mkObj [("states", toJson (40000 : Nat))])]))
  write "ctl-mcp-limits-low.tex" (transcript "session_ctl" lowArgs low ["verdict", "reason"] 400)
  write "ctl-mcp-limits-high.tex" (transcript "session_ctl" highArgs high ["verdict", "limitsApplied"] 300)
  let nx ← tool "session_next" (next (withLean order [("events", json% [{id: "e1", «from»: "Client", to: "Shop", label: "CreateOrder"}])]))
  write "ctl-mcp-next.tex" (transcript "session_next" (Json.mkObj [("lean", Json.str "protocol PlaceOrder ..."), ("events", json% [{id: "e1", «from»: "Client", to: "Shop", label: "CreateOrder"}])])
    nx ["verdict", "reading", "next", "mayEnd"])
  let loopy := draftOf "{\"id\": \"loopy\", \"states\": [\"s0\", \"s1\", \"s2\"], \"initial\": \"s0\", \"terminals\": [\"s2\"], \"transitions\": [{\"src\": \"s0\", \"dst\": \"s1\", \"message\": \"a\"}, {\"src\": \"s1\", \"dst\": \"s0\", \"message\": \"b\"}, {\"src\": \"s1\", \"dst\": \"s2\", \"message\": \"c\"}]}"
  let shared := "(and #1=(possibly (on c)) (always (implies (on a) #1#)))"
  let cc ← tool "check_ctl" ((LeanFM.Logic.run LeanFM.LLMGenerated.Catalog.canonical "check_ctl" (Json.mkObj [("task", loopy), ("formula", Json.str shared)])).getD (.error "no tool"))
  write "ctl-mcp-checkctl.tex" (transcript "check_ctl" (Json.mkObj [("task", loopy), ("formula", Json.str shared)]) cc ["verdict", "notation", "reading", "reachableNodes"])
  write "ctl-mcp-conform.tex" (transcript "session_conform" (Json.mkObj [("lean", Json.str "protocol Images ..."), ("events", interleaved)])
    ic ["verdict", "reading", "derivedSessions"] 200)
  let api ← tool "session_openapi" (openapi (withLean images [("role", "Server")]))
  write "ctl-mcp-openapi.tex" (transcript "session_openapi" (Json.mkObj [("lean", Json.str "protocol Images ..."), ("role", Json.str "Server")])
    (api.setObjVal! "code" (Json.str ("\n".intercalate ((((str api "code").splitOn "\n").take 6) ++ ["..."])))) ["verdict", "reading", "language", "unrouted", "code"] 400)
  -- every tool leanfm-mcp lists, the project tools included (served only where ServerLogs.enabled is on)
  let wasEnabled ← LeanFM.ServerLogs.enabled.get
  LeanFM.ServerLogs.enabled.set true
  let listed ← LeanFM.MCP.listedTools
  LeanFM.ServerLogs.enabled.set wasEnabled
  let rowsT := listed.toList.map fun t =>
    let req := match (t.getObjValD "inputSchema").getObjValD "required" with
      | .arr a => a.toList.filterMap fun (x : Json) => x.getStr?.toOption | _ => []
    let args := match (t.getObjValD "inputSchema").getObjValD "properties" with
      | .obj kvs => kvs.toList.map fun (k, _) => if req.contains k then k ++ "*" else k | _ => []
    s!"\\texttt\{{(tex (str t "name")).replace "\\_" "\\_\\allowbreak{}"}} & {tex (str t "title")} & \\texttt\{{tex (", ".intercalate args)}} \\\\"
  -- the list is longer than a page, and a longtable that breaks across pages stops pdflatex in this
  -- book, so it is several tabulars of 12 tools, each with the header, and pages break between them
  let toolTable := fun (rs : List String) => "\n".intercalate
    (["\\noindent\\begin{tabular}{@{}p{.25\\textwidth}p{.33\\textwidth}p{.36\\textwidth}@{}}",
      "\\toprule", "Tool & What it does & Arguments (* required) \\\\", "\\midrule"] ++ rs ++ ["\\bottomrule", "\\end{tabular}"])
  let chunks := (List.range ((rowsT.length + 11) / 12)).map fun k => toolTable ((rowsT.drop (12 * k)).take 12)
  write "ctl-mcp-tools.tex" ("{\\footnotesize\n" ++ "\n\n\\medskip\n".intercalate chunks ++ "\\par}\n")
  write "ctl-provenance.txt" <| "\n".intercalate
    [ "prompt: completely rewrite the book: a much deeper focus on multiparty session types, reducing them to pure CTL, easily diagrammed, with proofs; less repetition; deep on the protocol language, how it reduces to CTL and fits with where clauses; detailed examples of the MCP server."
    , "question: what does a LeanFM protocol say, what CTL does it reduce to, and how does an agent use the MCP server to ask?"
    , "eventSource: examples/sessions/*.leanfm, LeanFM/LLMGenerated/LeanFM.leanfm, projects/GoServer (protocol and events/two-persons.json), reports/ctl-translation/faithful/islanduploads.leanfm, projects/Maqam/spec/Maqam.leanfm, and the small protocols and logs written in CtlBookExample.lean"
    , "reducer: LeanFM.SessionTools (check, diagram, conform, ctl with formula and faithful, next, openapi), LeanFM.Logic (check_ctl), LeanFM.SessionCtl.Faithful (typestates, rules, compare)"
    , "unit: checker nodes, typestates (bisimulation classes), rounds of refinement (lookahead), rules, events"
    , "boundary: one session of each protocol"
    , "generator: CtlBookExample.lean, then scripts/svg_to_pdf.py for the diagrams" ] ++ "\n"
  IO.println s!"wrote {out}ctl-*: PlaceOrder {orderT.count} typestates; GoServer conform {str gc "verdict"}; images vs no404 {str fc "verdict"}"

end CtlBookExample

def main : IO Unit := CtlBookExample.main
