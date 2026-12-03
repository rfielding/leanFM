import LeanFMBook.BookListing
import LeanFM.ProjectView
import LeanFM.OpenSpecView
import LeanFM.KiroView
import LeanFM.ProjectInit
import LeanFM.KiroDiagram
import LeanFM.OpenSpecDecide
import LeanFM.Session.Coverage

/-!
Generates the listings, diagram and tables of the book's chapter on requirement and implementation
lists (book/chapters/requirement-lists.tex) through the functions project_view and the session tools
call. The example is examples/orders: a requirements file (PlaceOrder and its map) and a Go
implementation (ShopImpl, evidence, its own CTL and hints, and where ShopImpl runs); LeanFM's own lists are summarized at the
end. Every entry is converted to CTL and decided by ProjectView.checkRow, and every formula is
shown with the notation and plain reading session_ctl gives. Nothing in that chapter is typed by hand.

Run from the LeanFM root (compiled):
  lake -d book/lean build requirement-lists-example && book/lean/.lake/build/bin/requirement-lists-example
then: python3 scripts/svg_to_pdf.py book/generated/req-*.svg
-/

namespace RequirementListsExample
open Lean LeanFM.ProjectView

def out := "book/generated/"
def write (name body : String) : IO Unit := IO.FS.writeFile (out ++ name) body
def listing (body : String) : String :=
  LeanFMBook.BookListing.listingWith ",basicstyle=\\ttfamily\\footnotesize,breaklines=true" (body.trimAscii.toString)
def g (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def yes (j : Json) (k : String) : Bool := j.getObjValD k == Json.bool true

/-- The lines of `text` from the first that starts with `start`, up to (not including) the first
after it that starts with `stop` (or to the end). -/
def between (text start : String) (stop : Option String := none) : String :=
  let ls := (text.splitOn "\n").dropWhile (!·.startsWith start)
  let ls := match stop with
    | some s => (ls.take 1) ++ ((ls.drop 1).takeWhile (!·.startsWith s))
    | none => ls
  "\n".intercalate ls

/-- The protocol text up to `upto` (the protocols the session tools check). -/
def through (text upto : String) : String := (text.splitOn upto).headD text

def reqFile := "examples/orders/Requirements.leanfm"
def implFile := "examples/orders/Implementation.leanfm"

/-- What one checked entry requires, in CTL and in words, with its verdict. -/
def explain (proto : String) (r : Json) : String :=
  let name := g r "id"
  let kind := g r "kind"
  let verdict := if g r "status" != "" then g r "status" else g r "verdict"
  match kind with
  | "formula" =>
    let a := (LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str proto), ("formula", Json.str (g r "formula"))])).toOption.getD Json.null
    let reading := (g a "reading").splitOn ": " |>.drop 1 |> ": ".intercalate
    s!"\"{name}\"\n    {g a "notation"}\n    {reading}\n    -> {verdict}"
  | "protocol" =>
    let n := ((r.getObjValD "ctl").getObjValAs? Nat "ruleCount").toOption.getD 0
    s!"\"{name}\"\n    the conversation is exactly {g r "name"}'s: {n} faithful CTL rules, one per typestate and one for the start\n    -> {verdict}"
  | "sorry" => s!"\"{name}\"\n    sorry{if g r "text" != "" then s!": {g r "text"}" else ""}\n    -> {verdict}"
  | "conform" => s!"\"{name}\"\n    evidence: the log {g r "log"} conforms to the requirement's protocol\n    -> {verdict}"
  | "test" => s!"\"{name}\"\n    evidence: the test {g r "test"}\n    -> {verdict}"
  | "refines" => s!"refines {g r "from"} by {g r "by"}\n    every formula requirement over {g r "from"} decided again over {g r "by"}: {g r "reading"}\n    -> {verdict}"
  | "hint" => s!"{name}: {g r "text"}\n    claims no behaviour, converts to true\n    -> {verdict}"
  | _ => s!"\"{name}\" -> {verdict}"

def main : IO Unit := do
  let ps ← projects
  let some p := ps.find? (·.isLeanFM) | throw (IO.userError "no LeanFM project")
  let (listed, _) ← protocolFiles p
  -- the example, checked as `make requirements-check --files` checks it
  let exFiles := listed.filter ([reqFile, implFile].contains ·)
  unless exFiles.size == 2 do throw (IO.userError "examples/orders is not listed")
  let (files, errs) ← readMapFiles p exFiles
  unless errs.isEmpty do throw (IO.userError s!"example files that do not read: {errs.size}")
  let reqText ← IO.FS.readFile reqFile
  let implText ← IO.FS.readFile implFile
  -- every listing passes the checker as printed, or says which file it is an excerpt of (selfhost.book.listings)
  write "req-orders-protocol.tex" (listing (between reqText "/-- What the client orders. -/" (some "requirements {")))
  write "req-orders-map.tex" (listing (s!"-- from {reqFile}\n" ++ between reqText "requirements {"))
  write "req-shopimpl.tex" (listing (between implText "protocol ShopImpl" (some "implementation ")))
  write "req-orders-impl.tex" (listing (s!"-- from {implFile}\n" ++ between implText "implementation " (some "-- Where ShopImpl runs")))
  -- where ShopImpl runs: the deployment block, its view and a refused variant (selfhost.session.deployment)
  write "req-orders-deployment.tex" (listing (s!"-- from {implFile}\n" ++ between implText "deployment Production"))
  for theme in ["light", "dark"] do
    let d ← IO.ofExcept (LeanFM.SessionTools.deployment (Json.mkObj [("lean", Json.str implText), ("theme", Json.str theme)]))
    unless g d "verdict" == "placed" do throw (IO.userError s!"the Orders deployment is not placed: {g d "reading"}")
    write s!"req-deployment-{theme}.svg" (g d "svg")
  -- each link with the interface it uses and the conditions it adds, as the view's legend lists them
  let placed ← IO.ofExcept (LeanFM.SessionTools.deployment (Json.mkObj [("lean", Json.str implText)]))
  let strs (j : Json) (k : String) : List String := ((j.getObjValD k).getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
  let linkLine (l : Json) : String :=
    let via := match (l.getObjValAs? String "via").toOption with | some v => v | none => "no interface declared"
    let via := if (g l "note").startsWith "replies" then s!"{via} (replies)" else via
    let cs := strs l "conditions"
    s!"{g l "from"} -> {g l "to"} ({", ".intercalate (strs l "labels")})\n    {via}; {if cs.isEmpty then "adds nothing" else s!"adds {", ".intercalate cs}"}"
  write "req-deployment-links.tex" (listing ("\n".intercalate (((placed.getObjValD "links").getArr?.toOption.getD #[]).toList.map linkLine)))
  let bankLine := "      Bank { peering api : api; internal admin : api; }"
  let narrowed := "      Bank { internal admin : api; }"
  unless (implText.splitOn bankLine).length == 2 do throw (IO.userError "the Orders deployment no longer has the Bank line the book narrows")
  let refused ← IO.ofExcept (LeanFM.SessionTools.deployment (Json.mkObj [("lean", Json.str (implText.replace bankLine narrowed))]))
  let issues := ((refused.getObjValD "issues").getArr?.toOption.getD #[]).toList.map (g · "issue")
  write "req-deployment-refused.tex" (listing s!"{narrowed.trimAscii}\n\nsession_deployment: {g refused "verdict"}\n{"\n".intercalate (issues.map ("  " ++ ·))}")
  for theme in ["light", "dark"] do
    let d ← IO.ofExcept (LeanFM.SessionTools.diagram (Json.mkObj [("lean", Json.str (through implText "implementation ")), ("theme", Json.str theme)]))
    write s!"req-shopimpl-{theme}.svg" (g d "svg")
  let rrows ← (requirementRows p files errs (withClauses := false)).mapM (checkRow p exFiles files)
  let irows ← (implementationRows files).mapM (checkRow p exFiles files)
  let reqProto := through reqText "requirements {"
  let shopProto := through implText "implementation "
  write "req-orders-explained.tex" (listing ("\n\n".intercalate (rrows.toList.map (explain reqProto))))
  write "req-orders-impl-explained.tex" (listing ("\n\n".intercalate (irows.toList.map fun r =>
    explain (if g r "kind" == "formula" then shopProto else reqProto) r)))
  let (_, implsJ) ← listSummariesOf p exFiles (withClauses := false)
  let st := ((implsJ.getObjValD "implementations").getArr?.toOption.getD #[])[0]?.getD Json.null
  let n (k : String) := ((st.getObjValD "status").getObjValAs? Nat k).toOption.getD 0
  write "req-orders-summary.tex" (listing s!"examples/orders: {rrows.size + irows.size} entries; {(rrows ++ irows).toList.filter (yes · "failing") |>.length} failing; {(rrows ++ irows).toList.filter (yes · "sorry") |>.length} use sorry\nrequirements: {(rrows.toList.filter (g · "kind" != "sorry")).length} convert to CTL, {(rrows.toList.filter (yes · "met")).length} met\nimplementation Go: {n "proved"} proved, {n "tested"} tested, {n "sorry"} sorry, {n "failing"} failing")
  -- LeanFM's own lists, from its specification directory
  let spec := specProtocols p listed
  let (sfiles, serrs) ← readMapFiles p spec
  -- an entry no protocol states but a Lean theorem proves is proved in Lean, not sorry
  let sproved ← leanProved p spec sfiles
  let srows := (← (requirementRows p sfiles serrs).mapM (checkRow p spec sfiles)).map (asLeanProved sproved)
  let sirows ← (implementationRows sfiles).mapM (checkRow p spec sfiles)
  let (_, simpls) ← listSummaries p listed
  let sst := ((simpls.getObjValD "implementations").getArr?.toOption.getD #[])[0]?.getD Json.null
  let sn (k : String) := ((sst.getObjValD "status").getObjValAs? Nat k).toOption.getD 0
  let formal := srows.toList.filter (g · "kind" != "sorry")
  write "req-leanfm-summary.tex" (listing s!"LeanFM: {srows.size + sirows.size} entries; {(srows ++ sirows).toList.filter (yes · "failing") |>.length} failing; {(srows ++ sirows).toList.filter (yes · "sorry") |>.length} use sorry\nrequirements (LeanFM/LLMGenerated/LeanFM.leanfm): {formal.length} convert to CTL, {(formal.filter (yes · "met")).length} met; {sproved.length} proved in Lean; {(srows.toList.filter (yes · "sorry")).length} use sorry (the clauses of SelfHosting.lean)\nimplementation Lean (LeanFM/LLMGenerated/LeanFMImplementation.leanfm): {sn "proved"} proved, {sn "tested"} tested, {sn "sorry"} sorry, {sn "failing"} failing")
  -- the requirements table (selfhost.requirements.table): one row per entry of LeanFM.leanfm, a mark
  -- for each kind of evidence that passes, and the standing its implementation gives it
  let own := srows.toList.filter fun r => g r "file" == "LeanFM/LLMGenerated/LeanFM.leanfm"
  -- each row is ProjectView.tableRow, the row project_view's section table answers, so the book and
  -- the viewer show the same marks and standings
  let mark (b : Bool) := if b then "$\\checkmark$" else ""
  let tex := fun (t : String) => t.replace "\\" "\\textbackslash{}" |>.replace "&" "\\&" |>.replace "%" "\\%" |>.replace "_" "\\_" |>.replace "#" "\\#"
  let rows := own.map fun r0 =>
    let r := tableRow r0 sirows
    let m (k : String) := (r.getObjValD "marks").getObjValD k == Json.bool true
    let name := if g r "short" == "" then tex (g r "id") else s!"\\textbf\{{tex (g r "short")}}: {tex (g r "id")}"
    s!"{name} & {g r "kind"} & {mark (m "ctl")} & {mark (m "run")} & {mark (m "lean")} & {g r "standing"} \\\\"
  -- a tabular, not a longtable: in this book a longtable that breaks across pages stops pdflatex
  write "req-leanfm-table.tex" ("\\begin{center}\\footnotesize\n\\begin{tabular}{@{}>{\\raggedright\\arraybackslash}p{.52\\textwidth}p{.08\\textwidth}p{.05\\textwidth}p{.05\\textwidth}p{.05\\textwidth}p{.09\\textwidth}@{}}\n\\toprule\nrequirement & kind & CTL & run & Lean & standing \\\\\n\\midrule\n" ++
    "\n".intercalate rows ++ "\n\\bottomrule\n\\end{tabular}\n\\end{center}\n")
  -- openspec_check over the example OpenSpec directory, as an MCP client calls it
  match ← LeanFM.OpenSpecView.answer (Json.mkObj [("dir", "examples/openspec-shop/openspec")]) with
  | .ok (text, _) => write "openspec-check.tex" (listing ("tools/call openspec_check\n{\"dir\": \"examples/openspec-shop/openspec\"}\n\nanswer\n" ++ text))
  | .error e => throw <| IO.userError s!"openspec_check: {e}"
  -- kiro_check over LeanFM's own Kiro spec (dogfooding) and over the planted example
  for (out, args) in [("kiro-check-own.tex", Json.mkObj [("file", "LeanFM/LLMGenerated/LeanFM.leanfm"), ("protocolName", "McpCall")]),
      ("kiro-check-shop.tex", Json.mkObj [("dir", "examples/kiro-shop/.kiro/specs"), ("file", "examples/sessions/PlaceOrder.leanfm")])] do
    match ← LeanFM.KiroView.answer args with
    | .ok (text, _) => write out (listing ("tools/call kiro_check\n" ++ args.compress ++ "\n\nanswer\n" ++ text))
    | .error e => throw <| IO.userError s!"kiro_check: {e}"
  -- kiro_diagram over the checkout example: criteria on the protocol, one counterexample boxed, and the trace
  for (fig, extra, caption) in [
      ("req-kiro-criteria", [("view", Json.str "criteria")], "The checkout spec's criteria on PlaceOrder, drawn by \\texttt{kiro\\_diagram}: each tag is a criterion's trigger (when) or response (then), coloured by its verdict, which the legend also writes in words."),
      ("req-kiro-cx", [("criterion", Json.str "2.1")], "The counterexample to criterion 2.1, boxed and numbered on the protocol: after a payment the bank may decline, so a receipt never follows."),
      ("req-kiro-trace", [("view", Json.str "trace")], "The checkout spec's trace: requirements, criteria with their verdicts, and tasks. Dashed edges are ticked tasks with nothing proved behind them; the dashed box is a criterion a task names that does not exist.")] do
    let mut alt := ""
    for theme in ["light", "dark"] do
      match ← LeanFM.KiroDiagram.answer (Json.mkObj ([("dir", Json.str "examples/kiro-shop/.kiro/specs"), ("file", Json.str "examples/sessions/PlaceOrder.leanfm"), ("theme", Json.str theme)] ++ extra)) with
      | .ok (_, b) =>
        IO.FS.writeFile s!"book/generated/{fig}-{theme}.svg" ((b.getObjValAs? String "svg").toOption.getD "")
        alt := (b.getObjValAs? String "alt").toOption.getD ""
      | .error e => throw <| IO.userError s!"kiro_diagram {fig}: {e}"
    write s!"{fig}.tex" ("\\begin{figure}[H]\n\\centering\n\\AccessibleFigure{" ++ alt ++ "}{\\ThemedDiagram{width=\\textwidth}{" ++ fig ++
      "}}\n\\caption{" ++ caption ++ "}\n\\end{figure}\n")
  -- the game (selfhost.requirements.game): the stock example with the Shop as the system
  let gArgs := Json.mkObj [("dir", "examples/kiro-game/.kiro/specs"), ("file", "examples/sessions/PlaceOrder.leanfm"), ("system", toJson ["Shop"])]
  match ← LeanFM.KiroView.answer gArgs with
  | .ok (text, _) => write "kiro-game.tex" (listing ("tools/call kiro_check\n" ++ gArgs.compress ++ "\n\nanswer\n" ++ text))
  | .error e => throw <| IO.userError s!"kiro_check with system: {e}"
  -- the game drawn: 1.1's own fix struck beside its counterexample, and the trace with its cores badged
  for (fig, extra, caption) in [
      ("req-game-fix", [("criterion", Json.str "1.1")], "The stock spec's game with the Shop as the system: the counterexample to 1.1 is boxed, and the one message the Shop would drop to make 1.1 hold alone, SoldOut, is struck through."),
      ("req-game-trace", [("view", Json.str "trace")], "The stock spec's game traced: the conflict's two criteria carry the badge core 1, and the receipt criterion, which the Bank defeats whatever the Shop keeps, the badge environment.")] do
    let mut alt := ""
    for theme in ["light", "dark"] do
      match ← LeanFM.KiroDiagram.answer (Json.mkObj ([("dir", Json.str "examples/kiro-game/.kiro/specs"), ("file", Json.str "examples/sessions/PlaceOrder.leanfm"),
          ("system", toJson ["Shop"]), ("theme", Json.str theme)] ++ extra)) with
      | .ok (_, b) =>
        IO.FS.writeFile s!"book/generated/{fig}-{theme}.svg" ((b.getObjValAs? String "svg").toOption.getD "")
        alt := (b.getObjValAs? String "alt").toOption.getD ""
      | .error e => throw <| IO.userError s!"kiro_diagram {fig}: {e}"
    write s!"{fig}.tex" ("\\begin{figure}[H]\n\\centering\n\\AccessibleFigure{" ++ alt ++ "}{\\ThemedDiagram{width=\\textwidth}{" ++ fig ++
      "}}\n\\caption{" ++ caption ++ "}\n\\end{figure}\n")
  -- dogfood: LeanFM's own Kiro spec judged with Server as the system
  let ownGame := Json.mkObj [("file", "LeanFM/LLMGenerated/LeanFM.leanfm"), ("protocolName", "McpCall"), ("system", toJson ["Server"])]
  match ← LeanFM.KiroView.answer ownGame with
  | .ok (text, _) =>
    let keep := (text.splitOn "\n").filter fun l => l.startsWith "LeanFM " || l.contains " game: "
    write "kiro-game-own.tex" (listing ("tools/call kiro_check\n" ++ ownGame.compress ++ "\n\nanswer (its first line and its game)\n" ++ "\n".intercalate keep))
  | .error e => throw <| IO.userError s!"kiro_check own game: {e}"
  -- openspec_check with file over the planted orders, and openspec_diagram of one counterexample and a change's trace
  let osArgs : List (String × Json) := [("dir", Json.str "examples/openspec-orders/openspec"), ("file", Json.str "examples/sessions/PlaceOrder.leanfm")]
  match ← LeanFM.OpenSpecDecide.answer (Json.mkObj osArgs) with
  | .ok (text, _) => write "openspec-scenarios.tex" (listing ("tools/call openspec_check\n" ++ (Json.mkObj osArgs).compress ++ "\n\nanswer\n" ++ text))
  | .error e => throw <| IO.userError s!"openspec_check with file: {e}"
  for (fig, extra, caption) in [
      ("req-openspec-cx", [("criterion", Json.str "4.1")], "The orders spec's scenarios on PlaceOrder, drawn by \\texttt{openspec\\_diagram}, with the counterexample to scenario 4.1 boxed: after a payment the bank may decline, so no receipt follows."),
      ("req-openspec-change", [("change", Json.str "add-refunds"), ("view", Json.str "trace")], "The open change add-refunds traced: its modified Receipts scenario is proved, its refund scenario names a message the protocol does not have, and the ticked task over it is a dashed finding.")] do
    let mut alt := ""
    for theme in ["light", "dark"] do
      match ← LeanFM.KiroDiagram.openspecAnswer (Json.mkObj (osArgs ++ [("theme", Json.str theme)] ++ extra)) with
      | .ok (_, b) =>
        IO.FS.writeFile s!"book/generated/{fig}-{theme}.svg" ((b.getObjValAs? String "svg").toOption.getD "")
        alt := (b.getObjValAs? String "alt").toOption.getD ""
      | .error e => throw <| IO.userError s!"openspec_diagram {fig}: {e}"
    write s!"{fig}.tex" ("\\begin{figure}[H]\n\\centering\n\\AccessibleFigure{" ++ alt ++ "}{\\ThemedDiagram{width=\\textwidth}{" ++ fig ++
      "}}\n\\caption{" ++ caption ++ "}\n\\end{figure}\n")
  -- project_init: the script run in a fresh root, then kiro_check over the fresh project
  let checkout := (← IO.FS.realPath ".").toString
  match LeanFM.ProjectInit.answer checkout (Json.mkObj [("name", "Fresh")]) with
  | .error e => throw <| IO.userError s!"project_init: {e}"
  | .ok (_, body) =>
    let tmp : System.FilePath := s!"/tmp/leanfm-book-init-{← IO.monoNanosNow}"
    IO.FS.writeFile (tmp.toString ++ ".sh") ((body.getObjValAs? String "script").toOption.getD "")
    let run ← IO.Process.output { cmd := "bash", args := #[tmp.toString ++ ".sh", tmp.toString] }
    let again ← IO.Process.output { cmd := "bash", args := #[tmp.toString ++ ".sh", tmp.toString] }
    let real ← IO.FS.realPath tmp
    let checked ← LeanFM.KiroView.check { name := "Fresh", root := real, real := real, manifest := Json.mkObj [], isLeanFM := false }
      (Json.mkObj [("file", "spec/Fresh.leanfm")])
    IO.FS.removeDirAll tmp
    IO.FS.removeFile (tmp.toString ++ ".sh")
    if (again.stdout.splitOn "wrote ").length > 1 || run.exitCode != 0 then throw <| IO.userError s!"project_init's script is not idempotent: {again.stdout}"
    let kept := (again.stdout.splitOn "\n").filter (·.startsWith "kept ") |>.length
    let clean := fun (t : String) => (t.splitOn "\n").filter (fun l => !l.startsWith "git init" && !l.isEmpty) |> "\n".intercalate
    match checked with
    | .ok (text, _) => write "project-init.tex" (listing ("tools/call project_init\n{\"name\":\"Fresh\"}\n\nbash leanfm-init.sh Fresh\n" ++
        clean run.stdout ++ s!"\n\nbash leanfm-init.sh Fresh   (again: {kept} kept, none written)\n\ntools/call kiro_check\n" ++
        "{\"project\":\"Fresh\",\"file\":\"spec/Fresh.leanfm\"}\n\nanswer\n" ++ text))
    | .error e => throw <| IO.userError s!"kiro_check on the fresh project: {e}"
  write "req-provenance.txt" <| "\n".intercalate
    [ "prompt: every requirements file ends in a map from requirement names to pointers; implementations import requirements, add their own CTL and hints; requirements and implementations are things that convert to CTL, and sorry is what does not yet; the book's examples must say what is required"
    , "question: what does each requirement of a small shop require, in CTL and in words, what does an implementation of it add, and which entries are met, sorry or failing?"
    , "eventSource: examples/orders/Requirements.leanfm, examples/orders/Implementation.leanfm (with its deployment block), examples/orders/logs/order-1.json; LeanFM/LLMGenerated/LeanFM.leanfm and LeanFMImplementation.leanfm for LeanFM's own summary"
    , "reducer: LeanFM.ProjectView.readMapFiles, requirementRows, implementationRows, checkRow, listSummaries; LeanFM.SessionTools.ctl (notation, reading), diagram and deployment"
    , "unit: entries; verdicts proved, ok, sorry, true, tested, conforms; statuses met, specified, tested, sorry, failing"
    , "boundary: the two example files; LeanFM's specification directory"
    , "generator: RequirementListsExample.lean, then scripts/svg_to_pdf.py book/generated/req-*.svg" ] ++ "\n"
  -- possible should mean handled (selfhost.requirements.handled): the gate's warnings over LeanFM's own file
  let own := "LeanFM/LLMGenerated/LeanFM.leanfm"
  match LeanFM.Session.Coverage.ofText (← IO.FS.readFile own) with
  | .ok rows =>
    write "req-handled.tex" (listing ("the requirements gate, its coverage of " ++ own ++ "\n\n" ++ "\n".intercalate (rows.map fun r =>
      if r.unnamed.isEmpty then s!"{r.name}: requirements name all {r.labels.length} of its labels"
      else s!"warning: {r.name}: requirements name {r.named.length} of its {r.labels.length} labels; possible, named by none: {", ".intercalate r.unnamed}")))
  | .error e => throw <| IO.userError s!"coverage of {own}: {e}"
  IO.println s!"wrote {out}req-*: orders {rrows.size} requirements, {irows.size} implementation entries"

end RequirementListsExample

def main : IO Unit := RequirementListsExample.main
