import LeanFM.Logic
import LeanFM.LLMGenerated.Catalog
import LeanFM.CTL
import LeanFM.SignalTests
import Lean.Data.Json.Elab

/-! Conformance tests for LeanFM.Logic (decisions logic-* in McpLogicImplementation). -/

open Lean
open LeanFM.Logic

def parseJ (s : String) : Json := (Json.parse s).toOption.getD Json.null

def expect (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"FAILED: {label}"

def verdictOf (o : ToolOutcome) : String :=
  match o with
  | .ok j => (j.getObjValD "verdict").getStr?.toOption.getD "?"
  | .error _ => "rejected"

def has (s part : String) : Bool := (s.splitOn part).length > 1

def reasonOf (o : ToolOutcome) : String := match o with | .error r => r | .ok _ => ""

def call (tool args : String) : ToolOutcome := (run LeanFM.LLMGenerated.Catalog.canonical tool (parseJ args)).getD (.error "no tool")

def lastStep (o : ToolOutcome) : Json :=
  match o with
  | .ok j => match (j.getObjValD "evidence").getObjValD "path" with
    | .arr steps => steps.back?.getD Json.null
    | _ => Json.null
  | .error _ => Json.null

instance : Inhabited (LeanFM.CTL Nat) := ⟨.atom fun _ => true⟩

/-- Translate an observable formula to the reference evaluator LeanFM.CTL over model nodes. -/
partial def toCTL (m : Model) : Formula → LeanFM.CTL Nat
  | .tt => .atom fun _ => true
  | .ff => .atom fun _ => false
  | .atState s => .atom fun i => (m.nodes[i]?.map (·.state == s)).getD false
  | .after msg => .atom fun i => (m.nodes[i]?.map (·.message == some msg)).getD false
  | .terminal => .atom fun i => (m.nodes[i]?.map (fun n => m.task.terminals.contains n.state)).getD false
  | .not f => .neg (toCTL m f)
  | .and fs => fs.foldl (fun acc f => .and acc (toCTL m f)) (.atom fun _ => true)
  | .or fs => fs.foldl (fun acc f => .or acc (toCTL m f)) (.atom fun _ => false)
  | .implies a b => LeanFM.CTL.implies (toCTL m a) (toCTL m b)
  | .ex f => .ex (toCTL m f) | .ax f => .ax (toCTL m f)
  | .ef f => .ef (toCTL m f) | .af f => .af (toCTL m f)
  | .eg f => .eg (toCTL m f) | .ag f => .ag (toCTL m f)
  | .eu a b => .eu (toCTL m a) (toCTL m b) | .au a b => .au (toCTL m a) (toCTL m b)
  | .ew a b => .ew (toCTL m a) (toCTL m b) | .aw a b => .aw (toCTL m a) (toCTL m b)
  | _ => .atom fun _ => false

def notationOf (j : String) : String := ((parseBounded (parseJ j)).toOption.map Formula.symbols).getD "?"

/-- explain_formula's answer for a formula given as JSON (an s-expression is a JSON string). -/
def explainOf (formula : Json) : Json :=
  match run LeanFM.LLMGenerated.Catalog.canonical "explain_formula" (Json.mkObj [("formula", formula)]) with
  | some (.ok j) => j | _ => Json.null
def sexprOf (formula : Json) (k : String := "sexpr") : String :=
  ((explainOf formula).getObjValAs? String k).toOption.getD "?"
/-- The formula a text reads back to, as JSON, to compare two readings. -/
def readsAs (t : String) : Json := ((parseBounded (Json.str t)).toOption.map Formula.toJson).getD Json.null

def main : IO Unit := do
  -- logic-formula-ast
  -- CTL notation: one legible line, parentheses only around binary operands
  for (j, want) in [
      ("{\"AG\": {\"implies\": [{\"on\": \"Pay\"}, {\"AF\": {\"on\": \"Receipt\"}}]}}", "always (Pay → inevitably Receipt)"),
      ("{\"AG\": {\"not\": {\"on\": \"Pay\"}}}", "always ¬Pay"),
      ("{\"not\": {\"EU\": [{\"not\": {\"on\": \"A\"}}, {\"on\": \"B\"}]}}", "¬(¬A someUntil B)"),
      ("{\"AW\": [{\"at\": \"s\"}, \"stop\"]}", "@s allUnless stop"),
      ("{\"EF\": {\"and\": [{\"on\": \"A\"}, {\"or\": [{\"on\": \"B\"}, {\"on\": \"C\"}]}]}}", "possibly (A ∧ (B ∨ C))"),
      ("{\"never\": {\"on\": \"Charge\"}}", "never Charge")] do
    let got := notationOf j
    expect s!"notation {want}" (got == want)
  expect "explain_formula answers the notation"
    (match call "explain_formula" "{\"formula\": {\"AG\": {\"not\": {\"on\": \"Pay\"}}}}" with
     | .ok j => (j.getObjValD "notation") == Json.str "always ¬Pay" | .error _ => false)
  -- explain_formula parses and formats an s-expression (selfhost.mcp.logic.explain)
  let canon := "(always (implies (on CreateOrder) (inevitably (or (on Receipt) (on SoldOut)))))"
  let spaced := Json.str "(always   (implies (on CreateOrder)\n   (inevitably (or (on Receipt) (on SoldOut)))))"
  let asJson := parseJ "{\"AG\": {\"implies\": [{\"on\": \"CreateOrder\"}, {\"AF\": {\"or\": [{\"on\": \"Receipt\"}, {\"on\": \"SoldOut\"}]}}]}}"
  expect "sexpr normalizes spacing" (sexprOf spaced == canon)
  expect "sexpr of the JSON form is the same text" (sexprOf asJson == canon)
  expect "a short formula's sexprPretty is its sexpr" (sexprOf (Json.str "(always  (implies (on Pay) (inevitably (on Receipt))))") "sexprPretty" == "(always (implies (on Pay) (inevitably (on Receipt))))")
  expect "sexpr reads back to the same formula" (readsAs canon == readsAs "(always (implies (on CreateOrder) (inevitably (or (on Receipt) (on SoldOut)))))" && readsAs canon != Json.null)
  let twice := sexprOf (Json.str "(and (inevitably (on A)) (inevitably (on A)))")
  expect "a part written twice is written once with a label" (twice == "(and #0=(inevitably (on A)) #0#)")
  expect "a labelled part gives the same text" (sexprOf (Json.str "(and #7=(inevitably (on A)) #7#)") == twice)
  let long := Json.str "(always (implies (and (on CreateOrder) (on Quote) (on Pay)) (inevitably (or (on Receipt) (on PaymentDeclined) (on SoldOut) (on Refunded)))))"
  let pretty := sexprOf long "sexprPretty"
  expect "a long formula breaks one argument per line"
    ((pretty.splitOn "\n").length > 1 && (pretty.splitOn "\n").all (·.length ≤ 72))
  expect "sexprPretty reads back to the same formula" (readsAs pretty == readsAs (sexprOf long) && readsAs pretty != Json.null)
  -- the last argument fits in 72 columns only without the closing parentheses after it
  let tight := Json.str s!"(always (inevitably (possibly (allNext (on {"".pushn 'N' 50})))))"
  let tightPretty := sexprOf tight "sexprPretty"
  expect "closing parentheses count toward the 72 columns"
    ((tightPretty.splitOn "\n").length > 2 && (tightPretty.splitOn "\n").all (·.length ≤ 72) &&
     readsAs tightPretty == readsAs (sexprOf tight) && readsAs tightPretty != Json.null)
  let sharedLong := Json.str "(and #0=(inevitably (or (on Receipt) (on PaymentDeclined) (on SoldOut) (on Refunded))) (always (implies (on CreateOrder) #0#)))"
  expect "a labelled long formula's sexprPretty reads back"
    (readsAs (sexprOf sharedLong "sexprPretty") == readsAs (sexprOf sharedLong) && readsAs (sexprOf sharedLong) != Json.null)
  expect "a name that needs quotes stays quoted" (sexprOf (parseJ "{\"EF\": {\"on\": \"Pay now\"}}") == "(possibly (on \"Pay now\"))")
  -- readingIndented: the English as an outline (selfhost.mcp.logic.explain)
  let short := sexprOf (Json.str "(always (not (on Pay)))") "readingIndented"
  expect "a short formula's readingIndented is one line" ((short.splitOn "\n").length == 1 && has short "Pay")
  let outline := sexprOf long "readingIndented"
  let olines := outline.splitOn "\n"
  expect "a long formula's readingIndented is an outline within 72 columns naming every atom"
    (olines.length > 3 && olines.all (·.length ≤ 72) &&
     ["CreateOrder", "Quote", "Pay", "Receipt", "PaymentDeclined", "SoldOut", "Refunded"].all (has outline ·) &&
     has outline "if:" && has outline "  - ")
  let sharedRead := sexprOf sharedLong "readingIndented"
  expect "a shared part is read once and referred to after"
    (has sharedRead "(#0) " && has sharedRead "the formula marked #0" && (sharedRead.splitOn "Refunded").length == 2)
  expect "readingIndented works where the s-expression form does not"
    (has (sexprOf (parseJ "{\"AG\": {\"predicate\": \"cache is consistent\"}}") "readingIndented") "cache is consistent")
  expect "check_ctl answers carry readingIndented"
    (match call "check_ctl" "{\"task\": {\"states\": [\"a\", \"yes\", \"no\"], \"initial\": \"a\", \"terminals\": [\"yes\", \"no\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"yes\", \"message\": \"Yes\"}, {\"src\": \"a\", \"dst\": \"no\", \"message\": \"No\"}]}, \"formula\": \"(outcomes (on Yes) (on No))\"}" with
     | .ok j => has ((j.getObjValAs? String "readingIndented").toOption.getD "") "Yes" | _ => false)
  -- every CTL answer states its assumptions (selfhost.mcp.logic.assumptions-stated)
  let yesNo := call "check_ctl" "{\"task\": {\"states\": [\"a\", \"yes\", \"no\"], \"initial\": \"a\", \"terminals\": [\"yes\", \"no\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"yes\", \"message\": \"Yes\"}, {\"src\": \"a\", \"dst\": \"no\", \"message\": \"No\"}]}, \"formula\": \"(possibly (on Yes))\"}"
  expect "a check_ctl reading begins with the assumptions it was checked under"
    (match yesNo with
     | .ok j => ((j.getObjValAs? String "reading").toOption.getD "").startsWith "Assuming no message is lost and no role crashes: " &&
         j.getObjValD "assumptions" == Json.arr #["no message is lost", "no role crashes"]
     | _ => false)
  expect "no reading assumes message order"
    (match yesNo with | .ok j => !has ((j.getObjValAs? String "reading").toOption.getD "") "in order" | _ => false)
  let pred := explainOf (parseJ "{\"AG\": {\"predicate\": \"cache is consistent\"}}")
  expect "a predicate atom has no s-expression"
    (pred.getObjValD "sexpr" == Json.null && pred.getObjValD "sexprPretty" == Json.null &&
     ((pred.getObjValAs? String "sexprNote").toOption.getD "").contains "predicate")
  for op in ["EX", "AX", "EF", "AF", "EG", "AG", "never", "not"] do
    expect s!"parses {op}" ((parseBounded (parseJ s!"\{\"{op}\": \"stop\"}")).toOption.isSome)
  for op in ["EU", "AU", "EW", "AW", "implies", "stronglyImplies"] do
    expect s!"parses {op}" ((parseBounded (parseJ s!"\{\"{op}\": [\"stop\", \{\"at\": \"s\"}]}")).toOption.isSome)
  expect "bare F is a typing error naming AF/EF"
    ((reasonOf (call "explain_formula" "{\"formula\": {\"F\": \"stop\"}}")).contains "inevitably (AF, on every path) or possibly (EF")
  expect "unknown operator rejected" (verdictOf (call "explain_formula" "{\"formula\": {\"exec\": \"rm -rf /\"}}") == "rejected")
  expect "code-shaped text stays an inert predicate atom"
    (match parseBounded (parseJ "{\"predicate\": \"$(rm -rf /)\"}") with | .ok (.predicate _) => true | _ => false)
  let deep := (List.range 80).foldl (fun acc _ => "{\"not\": " ++ acc ++ "}") "\"stop\""
  expect "depth bound rejects" ((reasonOf (call "explain_formula" ("{\"formula\": " ++ deep ++ "}"))).contains "depth")
  let wide := "{\"and\": [" ++ ",".intercalate ((List.range 300).map fun _ => "\"stop\"") ++ "]}"
  expect "node bound rejects" ((reasonOf (call "explain_formula" ("{\"formula\": " ++ wide ++ "}"))).contains "nodes")
  let long := String.ofList (List.replicate 300 'x')
  expect "string bound rejects" ((reasonOf (call "explain_formula" ("{\"formula\": {\"at\": \"" ++ long ++ "\"}}"))).contains "longer")
  -- logic-ctl-model: agreement with LeanFM.CTL on canonical tasks
  let formulas := [
    "{\"AG\": {\"implies\": [{\"on\": \"LogicConsultRequested\"}, {\"AF\": \"stop\"}]}}",
    "{\"EF\": \"stop\"}", "{\"AF\": \"stop\"}", "{\"EG\": {\"not\": \"stop\"}}",
    "{\"AU\": [{\"not\": \"stop\"}, \"stop\"]}", "{\"EU\": [true, \"stop\"]}",
    "{\"AW\": [{\"not\": \"stop\"}, \"stop\"]}", "{\"EW\": [{\"not\": \"stop\"}, false]}",
    "{\"AX\": {\"not\": \"stop\"}}", "{\"EX\": \"stop\"}"]
  let mut compared := 0
  for t in LeanFM.LLMGenerated.Catalog.canonical.tasks do
    match buildModel (ofRequirement t) with
    | none => pure ()
    | some m =>
      for fs in formulas do
        let f := (parseBounded (parseJ fs)).toOption.getD .tt
        let mine := Model.get (Model.sat m f) 0
        let succ := fun (i : Nat) => (m.succ[i]?.getD #[]).toList
        let ref := LeanFM.CTL.holds succ 0 (toCTL m f)
        if mine != ref then throw <| IO.userError s!"disagreement on {t.id}: {fs}"
        compared := compared + 1
  expect s!"fixpoint labelling agrees with LeanFM.CTL ({compared} checks)" (compared > 0)
  -- the derivation atom is derives; its earlier name knows is refused naming derives and knowsThat
  expect "knows is refused naming derives" ((reasonOf (call "check_ctl" "{\"task\": \"mcp_logic_consult\", \"formula\": {\"EF\": {\"knows\": {\"actor\": \"Agent\", \"term\": {\"atom\": \"x_secr\"}}}}}")).contains "knows is now derives")
  expect "(knows ...) is refused naming derives" (match parseSexpr "(knows Agent x)" with | .error e => e.contains "knowsThat" | .ok _ => false)
  -- selfhost.logic.knows-that: A asks B, B tells C yes or no, C tells A; A sees neither Yes nor No.
  -- The union-find classes agree with a search over silent steps at every node
  let relay := parseJ "{\"states\": [\"s0\", \"s1\", \"s2\", \"s3\", \"s4\", \"s5\"], \"initial\": \"s0\", \"terminals\": [\"s4\", \"s5\"], \"transitions\": [{\"src\": \"s0\", \"dst\": \"s1\", \"message\": \"Ask\", \"from\": \"A\", \"to\": \"B\"}, {\"src\": \"s1\", \"dst\": \"s2\", \"message\": \"Yes\", \"from\": \"B\", \"to\": \"C\"}, {\"src\": \"s1\", \"dst\": \"s3\", \"message\": \"No\", \"from\": \"B\", \"to\": \"C\"}, {\"src\": \"s2\", \"dst\": \"s4\", \"message\": \"Tell\", \"from\": \"C\", \"to\": \"A\"}, {\"src\": \"s3\", \"dst\": \"s5\", \"message\": \"Tell2\", \"from\": \"C\", \"to\": \"A\"}]}"
  match (parseDraft relay).toOption.bind (buildModel ·) with
  | none => throw <| IO.userError "the relay builds no model"
  | some m =>
    let cases : List (String × Bool) := [
      ("(always (implies (on Yes) (knowsThat A (on Yes))))", false), ("(always (implies (on Yes) (knowsThat C (on Yes))))", true),
      ("(always (implies (on Tell) (knowsThat A (on Tell))))", true), ("(always (implies (on Ask) (knowsThat B (on Ask))))", true),
      ("(knowsThat A (possibly (on Tell)))", true), ("(always (implies (on Ask) (knowsThat A (possibly (on Tell)))))", false)]
    for (fs, want) in cases do
      let f := (parseSexpr fs).toOption.getD .ff
      let lin := Model.sat m f
      if lin != Model.satTree m f then throw <| IO.userError s!"knowsThat disagrees with the search on {fs}"
      expect s!"{fs} reads back from JSON" ((parseFormula f.toJson).toOption == some f)
      expect s!"{fs} is {want}" (Model.get lin 0 == want)
      expect s!"{fs} reads back" ((parseSexpr (Dag.ofFormula f).toSexpr).toOption == some f)
  -- selfhost.logic.atl: the linear coalition evaluation (satE) agrees with the fixpoint labelling
  -- (satTree) at every node of a game where A and B each own choices and one state is both's
  let game := parseJ "{\"states\": [\"s0\", \"s1\", \"s2\", \"done\", \"bad\"], \"initial\": \"s0\", \"terminals\": [\"done\", \"bad\"], \"transitions\": [{\"src\": \"s0\", \"dst\": \"s1\", \"message\": \"Left\", \"from\": \"A\", \"to\": \"B\"}, {\"src\": \"s0\", \"dst\": \"s2\", \"message\": \"Right\", \"from\": \"A\", \"to\": \"B\"}, {\"src\": \"s1\", \"dst\": \"done\", \"message\": \"Win\", \"from\": \"B\", \"to\": \"A\"}, {\"src\": \"s1\", \"dst\": \"s0\", \"message\": \"Back\", \"from\": \"B\", \"to\": \"A\"}, {\"src\": \"s2\", \"dst\": \"done\", \"message\": \"Win2\", \"from\": \"A\", \"to\": \"B\"}, {\"src\": \"s2\", \"dst\": \"bad\", \"message\": \"Lose\", \"from\": \"B\", \"to\": \"A\"}]}"
  match (parseDraft game).toOption.bind (buildModel ·) with
  | none => throw <| IO.userError "the coalition game builds no model"
  | some m =>
    let cases : List (String × Bool) := [
      ("(can (A) (eventually (or (on Win) (on Win2))))", false), ("(can (A B) (eventually (on Win)))", true),
      ("(can (B) (never (on Win2)))", false), ("(can (A) (never (on Lose)))", true),
      ("(can (A) (next (on Left)))", true), ("(can (B) (next (on Left)))", false),
      ("(can (A) (until (not (on Lose)) stop))", true), ("(can (A) (until (not (on Lose)) (on Win2)))", false), ("(can (B) (always (not stop)))", false),
      -- at s2 A may wait: B can move there, and some role always moves, so B sends Lose
      ("(can (A) (eventually (on Lose)))", true), ("(can (A) (next (on Right)))", true)]
    for (fs, want) in cases do
      let f := (parseSexpr fs).toOption.getD .ff
      let lin := Model.sat m f
      let ref := Model.satTree m f
      if lin != ref then throw <| IO.userError s!"coalition evaluation disagrees with the labelling on {fs}"
      expect s!"{fs} reads back from JSON" ((parseFormula f.toJson).toOption == some f)
      expect s!"{fs} is {want}" (Model.get lin 0 == want)
      -- written back as the reader reads it
      expect s!"{fs} reads back" ((parseSexpr (Dag.ofFormula f).toSexpr).toOption == some f)
  let draftChain := fun (n : Nat) =>
    let states := (List.range n).map (fun i => "\"s" ++ toString i ++ "\"")
    let trs := (List.range (n - 1)).map fun i =>
      "{\"src\": \"s" ++ toString i ++ "\", \"dst\": \"s" ++ toString (i + 1) ++ "\", \"message\": \"M" ++ toString i ++ "\"}"
    "{\"states\": [" ++ ",".intercalate states ++ "], \"initial\": \"s0\", \"terminals\": [\"s" ++ toString (n - 1) ++
      "\"], \"transitions\": [" ++ ",".intercalate trs ++ "]}"
  let big := checkCtl {} (parseJ ("{\"task\": " ++ draftChain 5000 ++ ", \"formula\": {\"AF\": \"stop\"}}"))
  expect "5000-state draft yields resource-limit, never proved" (verdictOf big == "resource-limit")
  expect "predicate atom yields unknown, never proved"
    (verdictOf (call "check_ctl" "{\"task\": \"mcp_logic_consult\", \"formula\": {\"AG\": {\"predicate\": \"cache is consistent\"}}}") == "unknown")
  -- logic-bounds-honest: a model cut short is refused, a bound hit in the vacuity check is reported
  match (LeanFM.LLMGenerated.Catalog.canonical.tasks.head?.map ofRequirement).bind (buildModel ·) with
  | none => throw <| IO.userError "the first canonical task builds no model"
  | some m =>
    expect "a built model is closed" m.closedB
    expect "a model missing a successor list is not closed" (!({ m with succ := m.succ.pop }).closedB)
    expect "a model with a successor outside it is not closed"
      (!({ m with succ := m.succ.set! 0 #[m.nodes.size] }).closedB)
    let cond := (parseBounded (parseJ "{\"on\": \"LogicConsultRequested\"}")).toOption.getD .tt
    expect "unreached stops at the truth-set bound, deciding nothing"
      (match unreached m [cond] { bounds with maxTruthBytes := 0 } with | .error _ => true | .ok _ => false)
    expect "unreached under the default bounds decides" (match unreached m [cond] bounds with | .ok _ => true | .error _ => false)
  for (t, fs) in (LeanFM.LLMGenerated.Catalog.canonical.tasks.take 1).flatMap (fun t => formulas.map (t, ·)) do
    let f := (parseBounded (parseJ fs)).toOption.getD .tt
    let o := ctlOutcome (ofRequirement t) f { bounds with maxTruthBytes := 0 }
    expect s!"with no room for truth sets {fs} is resource-limit" (o.verdict == "resource-limit")
  let task := (resolveTask LeanFM.LLMGenerated.Catalog.canonical (Json.str "mcp_logic_consult")).toOption
  let atoms : List Formula := [.atState "answered", .after "LogicVerdict", .after "Nope", .terminal, .field "LogicVerdict" "verdict" "proved",
    .derived "consistent", .predicate "the cache is consistent", .predicate "LogicVerdict count stays below 10", .claimed "x", .unsupported "K"]
  expect "classify_requirement's class is atomClass for every kind of atom"
    (atoms.all fun a => (classifyAtom LeanFM.LLMGenerated.Catalog.canonical task a).getObjValD "class" == Json.str (atomClass LeanFM.LLMGenerated.Catalog.canonical task a))
  expect "no predicate or derived atom is classed observable"
    (atoms.all fun a => match a with | .predicate _ | .derived _ => atomClass LeanFM.LLMGenerated.Catalog.canonical task a != "observable" | _ => true)
  expect "K yields unsupported"
    (verdictOf (call "check_ctl" "{\"task\": \"mcp_logic_consult\", \"formula\": {\"K\": \"stop\"}}") == "unsupported")
  expect "misspelled message is rejected, not false"
    (verdictOf (call "check_ctl" "{\"task\": \"mcp_logic_consult\", \"formula\": {\"EF\": {\"on\": \"LogicVerdikt\"}}}") == "rejected")
  -- logic-evidence
  let cex := call "check_ctl" "{\"task\": \"mcp_logic_consult\", \"formula\": {\"never\": {\"on\": \"LogicInputRejected\"}}}"
  expect "never-claim disproved" (verdictOf cex == "disproved")
  expect "counterexample ends with LogicInputRejected"
    ((lastStep cex).getObjValD "message" == Json.str "LogicInputRejected")
  let wit := call "check_ctl" "{\"task\": \"mcp_logic_consult\", \"formula\": {\"EF\": {\"at\": \"answered\"}}}"
  expect "possibly proved with witness reaching answered" (verdictOf wit == "proved" && (lastStep wit).getObjValD "state" == Json.str "answered")
  let cyc := "{\"states\": [\"a\", \"b\", \"done\"], \"initial\": \"a\", \"terminals\": [\"done\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"b\", \"message\": \"Ping\"}, {\"src\": \"b\", \"dst\": \"a\", \"message\": \"Pong\"}, {\"src\": \"b\", \"dst\": \"done\", \"message\": \"Stop\"}]}"
  let lassoOut := call "check_ctl" ("{\"task\": " ++ cyc ++ ", \"formula\": {\"AF\": \"stop\"}}")
  expect "inevitably disproved on a ping-pong cycle with a lasso"
    (verdictOf lassoOut == "disproved" && match lassoOut with
      | .ok j => ((j.getObjValD "evidence").getObjValD "loopsBackTo").getNat?.toOption.isSome
      | _ => false)
  let vac := call "check_ctl" ("{\"task\": " ++ cyc ++ ", \"formula\": {\"stronglyImplies\": [{\"on\": \"Never\"}, \"stop\"]}}")
  expect "unknown message in stronglyImplies rejected" (verdictOf vac == "rejected")
  -- outcomes: each possible, and on every path one of them (selfhost.mcp.logic.outcomes)
  let outJ := parseJ "{\"outcomes\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}"
  expect "outcomes reads the same from JSON and from an s-expression"
    (readsAs "(outcomes (on A) (on B))" == (((parseBounded outJ).toOption.map Formula.toJson).getD Json.null) && readsAs "(outcomes (on A) (on B))" != Json.null)
  expect "outcomes of one formula is refused, in both forms"
    ((parseBounded (Json.str "(outcomes (on A))")).toOption.isNone && (parseBounded (parseJ "{\"outcomes\": [{\"on\": \"A\"}]}")).toOption.isNone)
  expect "outcomes notation" (notationOf "{\"outcomes\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}" == "outcomes(A, B)")
  let outF := (parseBounded outJ).toOption.getD .tt
  expect "outcomes reading states both halves" (has outF.reading "can happen, and on every path one of them eventually happens")
  expect "outcomes negation through the duals" (outF.negate.symbols == "always ¬A ∨ always ¬B ∨ someAlways (¬A ∧ ¬B)")
  expect "outcomes is written back as outcomes" (sexprOf (Json.str "(outcomes   (on A) (on B))") == "(outcomes (on A) (on B))")
  let ends := "{\"states\": [\"a\", \"yes\", \"no\", \"z\"], \"initial\": \"a\", \"terminals\": [\"yes\", \"no\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"yes\", \"message\": \"Yes\"}, {\"src\": \"a\", \"dst\": \"no\", \"message\": \"No\"}, {\"src\": \"z\", \"dst\": \"no\", \"message\": \"Ghost\"}]}"
  let ctlOn (task f : String) := call "check_ctl" ("{\"task\": " ++ task ++ ", \"formula\": " ++ f ++ "}")
  expect "outcomes of a choice's two ends is proved"
    (verdictOf (ctlOn ends "\"(outcomes (on Yes) (on No))\"") == "proved")
  expect "while the disjunction of AFs is disproved"
    (verdictOf (ctlOn ends "\"(or (inevitably (on Yes)) (inevitably (on No)))\"") == "disproved")
  let ghost := ctlOn ends "\"(outcomes (on Yes) (on Ghost))\""
  expect "an outcome no path reaches is named"
    (verdictOf ghost == "disproved" && match ghost with | .ok j => has j.compress "Ghost can never happen" | _ => false)
  let circling := "{\"states\": [\"a\", \"b\", \"done\"], \"initial\": \"a\", \"terminals\": [\"done\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"b\", \"message\": \"Ping\"}, {\"src\": \"b\", \"dst\": \"a\", \"message\": \"Pong\"}, {\"src\": \"a\", \"dst\": \"done\", \"message\": \"Stop\"}, {\"src\": \"b\", \"dst\": \"done\", \"message\": \"Quit\"}]}"
  let around := ctlOn circling "\"(outcomes (on Stop) (on Quit))\""
  expect "a path reaching no outcome is shown as a loop"
    (verdictOf around == "disproved" && match around with
      | .ok j => ((j.getObjValD "evidence").getObjValD "loopsBackTo").getNat?.toOption.isSome
      | _ => false)
  -- follows, leadsTo, precedes (selfhost.mcp.logic.functions)
  for (sx, js, note) in [
      ("(follows (on A) (on B) (on C))", "{\"follows\": [{\"on\": \"A\"}, {\"on\": \"B\"}, {\"on\": \"C\"}]}", "follows(A, B, C)"),
      ("(leadsTo (on A) (on B))", "{\"leadsTo\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}", "leadsTo(A, B)"),
      ("(precedes (on A) (on B))", "{\"precedes\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}", "precedes(A, B)")] do
    expect s!"{note} reads the same from JSON and from an s-expression"
      (readsAs sx == (((parseBounded (parseJ js)).toOption.map Formula.toJson).getD Json.null) && readsAs sx != Json.null)
    expect s!"{note} notation" (notationOf js == note)
    expect s!"{note} is written back as the call" (sexprOf (Json.str sx) == sx)
  expect "functions are refused below their arity"
    (["(follows (on A))", "(leadsTo (on A))", "(precedes (on A) (on B) (on C))"].all fun t => (parseBounded (Json.str t)).toOption.isNone)
  expect "precedes negates to an EU"
    ((((parseBounded (Json.str "(precedes (on A) (on B))")).toOption.map (·.negate.symbols)).getD "") == "¬A someUntil B")
  let shop := "{\"states\": [\"s0\", \"s1\", \"s2\", \"s3\", \"done\", \"sold\", \"z\"], \"initial\": \"s0\", \"terminals\": [\"done\", \"sold\"], \"transitions\": [{\"src\": \"s0\", \"dst\": \"s1\", \"message\": \"Order\"}, {\"src\": \"s1\", \"dst\": \"s2\", \"message\": \"Quote\"}, {\"src\": \"s1\", \"dst\": \"sold\", \"message\": \"SoldOut\"}, {\"src\": \"s2\", \"dst\": \"s3\", \"message\": \"Pay\"}, {\"src\": \"s3\", \"dst\": \"done\", \"message\": \"Receipt\"}, {\"src\": \"z\", \"dst\": \"done\", \"message\": \"Ghost\"}]}"
  let onShop (f : String) := verdictOf (ctlOn shop ("\"" ++ f ++ "\""))
  expect "follows of a typestate's next steps is proved" (onShop "(follows (on Order) (on Quote) (on SoldOut))" == "proved")
  expect "follows missing a next step is disproved" (onShop "(follows (on Order) (on Quote))" == "disproved")
  expect "leadsTo is proved where every Pay gets a Receipt" (onShop "(leadsTo (on Pay) (on Receipt))" == "proved")
  expect "leadsTo from a message that cannot happen is disproved, and the same claim with implies is vacuous, not proved (selfhost.mcp.logic.vacuity)"
    (onShop "(leadsTo (on Ghost) (on Receipt))" == "disproved" && onShop "(always (implies (on Ghost) (inevitably (on Receipt))))" == "vacuous")
  expect "with ifEver, a Ghost that never happens is allowed: proved"
    (onShop "(always (ifEver (on Ghost) (inevitably (on Receipt))))" == "proved")
  -- features with strong implication, security guarantees with weak (selfhost.mcp.logic.implication)
  expect "eventually reads as inevitably, from an s-expression and from JSON"
    (readsAs "(eventually (on A))" == readsAs "(inevitably (on A))" && readsAs "(eventually (on A))" != Json.null &&
     ((parseBounded (parseJ "{\"eventually\": {\"on\": \"A\"}}")).toOption.map Formula.toJson) == some (readsAs "(inevitably (on A))"))
  expect "weaklyImplies reads as always over ifEver, from an s-expression and from JSON"
    (readsAs "(weaklyImplies (on A) (on B))" == readsAs "(always (ifEver (on A) (on B)))" && readsAs "(weaklyImplies (on A) (on B))" != Json.null &&
     ((parseBounded (parseJ "{\"weaklyImplies\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}")).toOption.map Formula.toJson) == some (readsAs "(always (ifEver (on A) (on B)))"))
  expect "a Ghost that cannot happen: the guarantee (weak) is proved, the feature (strong) is disproved, plain always-implies is vacuous"
    (onShop "(weaklyImplies (on Ghost) (eventually (on Receipt)))" == "proved" &&
     onShop "(stronglyImplies (on Ghost) (eventually (on Receipt)))" == "disproved" &&
     onShop "(leadsTo (on Ghost) (on Receipt))" == "disproved" &&
     onShop "(always (implies (on Ghost) (eventually (on Receipt))))" == "vacuous")
  expect "a Pay that can happen: strong and weak implication agree, both proved"
    (onShop "(leadsTo (on Pay) (on Receipt))" == "proved" && onShop "(weaklyImplies (on Pay) (eventually (on Receipt)))" == "proved")
  expect "the logic reference opens with the rule"
    (has (reference.take 1200).toString "strong implication" && has (reference.take 1200).toString "weak implication" &&
     has (reference.take 1200).toString "LTL")
  expect "precedes is proved for an order the draft keeps" (onShop "(precedes (on Quote) (on Pay))" == "proved")
  let early := ctlOn shop "\"(precedes (on Pay) (on Quote))\""
  expect "precedes is disproved with the path where the second comes first"
    (verdictOf early == "disproved" && match early with | .ok j => has j.compress "Quote" | _ => false)
  let orphan := "{\"states\": [\"a\", \"done\", \"z\"], \"initial\": \"a\", \"terminals\": [\"done\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"done\", \"message\": \"Finish\"}, {\"src\": \"z\", \"dst\": \"done\", \"message\": \"Ghost\"}]}"
  let vacOut := call "check_ctl" ("{\"task\": " ++ orphan ++ ", \"formula\": {\"stronglyImplies\": [{\"on\": \"Ghost\"}, \"stop\"]}}")
  expect "unreachable antecedent: stronglyImplies disproved as vacuous" (verdictOf vacOut == "disproved" && match vacOut with
    | .ok j => (j.getObjValD "evidence").getObjValD "kind" == Json.str "vacuous" | _ => false)
  expect "always implies with a false consequent is a negation (Ghost never happens), so an unreachable Ghost proves it, not vacuously"
    (verdictOf (call "check_ctl" ("{\"task\": " ++ orphan ++ ", \"formula\": {\"AG\": {\"implies\": [{\"on\": \"Ghost\"}, false]}}}")) == "proved")
  let dead := "{\"states\": [\"a\", \"stuck\", \"done\"], \"initial\": \"a\", \"terminals\": [\"done\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"stuck\", \"message\": \"Go\"}, {\"src\": \"a\", \"dst\": \"done\", \"message\": \"Finish\"}]}"
  let deadOut := call "check_ctl" ("{\"task\": " ++ dead ++ ", \"formula\": {\"AF\": \"stop\"}}")
  expect "deadlock reported and inevitably disproved"
    (verdictOf deadOut == "disproved" && match deadOut with
      | .ok j => (j.getObjValD "deadlocks").compress.contains "stuck" | _ => false)
  -- logic-explain
  let ex := call "explain_formula" "{\"formula\": {\"AG\": {\"implies\": [{\"on\": \"LogicConsultRequested\"}, {\"AF\": \"stop\"}]}}, \"sentence\": \"every consultation ends\"}"
  let exs := match ex with | .ok j => j.compress | _ => ""
  expect "reading is English" (exs.contains "on every path, always (if LogicConsultRequested was just delivered then (on every path, eventually the conversation may stop))")
  expect "negation pushed through duals" (exs.contains "\"EF\":{\"and\":[{\"on\":\"LogicConsultRequested\"},{\"EG\"")
  expect "stronglyImplies lint" (exs.contains "stronglyImplies(a, b)")
  expect "mode is always" (exs.contains "\"mode\":\"always\"")
  let mis := call "explain_formula" "{\"formula\": {\"EF\": \"stop\"}, \"sentence\": \"the task must always end\"}"
  expect "quantifier mismatch lint" (match mis with | .ok j => j.compress.contains "sounds universal" | _ => false)
  -- logic-trace
  let good := "{\"events\": [{\"id\": \"e1\", \"task\": \"mcp_logic_consult\", \"src\": \"Agent\", \"dst\": \"LeanFMServer\", \"message\": \"LogicConsultRequested\"}, {\"id\": \"e2\", \"prevIds\": [\"e1\"], \"causeIds\": [\"e1\"], \"task\": \"mcp_logic_consult\", \"src\": \"LeanFMServer\", \"dst\": \"Agent\", \"message\": \"LogicVerdict\"}]}"
  let goodOut := call "check_trace" good
  expect "valid consultation trace admissible" (verdictOf goodOut == "admissible")
  expect "trace yields a sequence diagram" (match goodOut with
    | .ok j => ((j.getObjValD "sequenceDiagram").getStr?.toOption.getD "").contains "LeanFMServer->>Agent: e2 LogicVerdict" | _ => false)
  let bad := "{\"events\": [{\"id\": \"e1\", \"causeIds\": [\"e3\"], \"task\": \"mcp_logic_consult\", \"src\": \"LeanFMServer\", \"dst\": \"Agent\", \"message\": \"LogicConsultRequested\"}, {\"id\": \"e1\", \"prevIds\": [\"ghost\"], \"task\": \"mcp_logic_consult\", \"src\": \"LeanFMServer\", \"dst\": \"Agent\", \"message\": \"LogicVerdict\"}, {\"id\": \"e3\", \"task\": \"mcp_logic_consult\", \"src\": \"LeanFMServer\", \"dst\": \"Agent\", \"message\": \"LogicVerdict\"}]}"
  let badS := match call "check_trace" bad with | .ok j => j.compress | _ => ""
  expect "duplicate id reported" (badS.contains "duplicate id e1")
  expect "dangling reference reported" (badS.contains "ghost does not exist")
  expect "forward cause reported" (badS.contains "e3 does not precede")
  expect "wrong src reported" (badS.contains "declared Agent -> LeanFMServer")
  expect "out-of-grammar event reported" (badS.contains "firstRejected")
  let conc := "{\"events\": [{\"id\": \"a1\", \"task\": \"mcp_logic_consult\", \"src\": \"Agent\", \"dst\": \"LeanFMServer\", \"message\": \"LogicConsultRequested\"}, {\"id\": \"b1\", \"task\": \"other\", \"src\": \"Agent\", \"dst\": \"LeanFMServer\", \"message\": \"LogicConsultRequested\"}], \"drafts\": [{\"id\": \"other\", \"states\": [\"x\", \"y\"], \"initial\": \"x\", \"terminals\": [\"y\"], \"transitions\": [{\"src\": \"x\", \"dst\": \"y\", \"message\": \"LogicConsultRequested\"}]}]}"
  expect "independent requests are concurrent" (match call "check_trace" conc with
    | .ok j => j.getObjValD "concurrentCount" == toJson (1 : Nat) | _ => false)
  let backwards := "{\"events\": [{\"id\": \"e1\", \"timeAt\": 50, \"task\": \"mcp_logic_consult\", \"src\": \"Agent\", \"dst\": \"LeanFMServer\", \"message\": \"LogicConsultRequested\"}, {\"id\": \"e2\", \"timeAt\": 10, \"causeIds\": [\"e1\"], \"task\": \"mcp_logic_consult\", \"src\": \"LeanFMServer\", \"dst\": \"Agent\", \"message\": \"LogicVerdict\"}]}"
  expect "an edge that runs backwards in time is reported" (match call "check_trace" backwards with
    | .ok j => j.compress.contains "later timeAt" | _ => false)
  -- logic-observability
  let cls := match call "classify_requirement" "{\"predicates\": [\"the cache is consistent\", \"LogicVerdict count stays below 10\"], \"task\": \"mcp_logic_consult\"}" with
    | .ok j => j.compress | _ => ""
  expect "hidden predicate is implementation-only with a proposed event" (cls.contains "implementation-only" && cls.contains "CacheConsistentObserved")
  expect "event-mentioning predicate is derived" (cls.contains "\"class\":\"derived\"")
  expect "no predicate text is observable" (!cls.contains "\"class\":\"observable\"")
  let mixed := match call "classify_requirement" "{\"formula\": {\"AG\": {\"implies\": [{\"on\": \"LogicVerdict\"}, {\"predicate\": \"evidence is complete\"}]}}, \"task\": \"mcp_logic_consult\"}" with
    | .ok j => j.compress | _ => ""
  expect "formula atoms classified separately" (mixed.contains "\"class\":\"observable\"" && mixed.contains "implementation-only")
  -- logic-knows: Lowe's attack on Needham-Schroeder, as the network (Ivo) sees it
  let pkT := fun (a : String) => json% {pk: $(a)}
  let at_ := fun (n : String) => json% {atom: $(n)}
  let enc := fun (k b : Json) => json% {enc: {key: $(k), body: $(b)}}
  let ev := fun (id src dst : String) (causes : List String) (t : Json) =>
    json% {id: $(id), src: $(src), dst: $(dst), causeIds: $(causes), term: $(t)}
  let lowe := [
    ev "e1" "Alice" "Ivo" [] (enc (pkT "I") (json% {tuple: [$(at_ "na"), $(at_ "A")]})),
    ev "e2" "Ivo" "Bob" ["e1"] (enc (pkT "B") (json% {tuple: [$(at_ "na"), $(at_ "A")]})),
    ev "e3" "Bob" "Ivo" ["e2"] (enc (pkT "A") (json% {tuple: [$(at_ "na"), $(at_ "nb")]})),
    ev "e4" "Ivo" "Alice" ["e3"] (enc (pkT "A") (json% {tuple: [$(at_ "na"), $(at_ "nb")]})),
    ev "e5" "Alice" "Ivo" ["e4"] (enc (pkT "I") (at_ "nb")),
    ev "e6" "Ivo" "Bob" ["e5"] (enc (pkT "B") (at_ "nb")) ]
  let ivo := [json% {sk: "I"}, pkT "A", pkT "B", pkT "I", at_ "ni"]
  let ask := fun (evs : List Json) (atEv : String) (q : Option Json) =>
    let base := [("events", Json.arr evs.toArray), ("actor", Json.str "Ivo"), ("at", Json.str atEv),
      ("initial", Json.arr ivo.toArray)]
    (run LeanFM.LLMGenerated.Catalog.canonical "derives" (Json.mkObj (base ++ (match q with | some j => [("query", j)] | none => [])))).getD (.error "no tool")
  expect "derives: before Alice answers, Ivo cannot derive nb" (verdictOf (ask lowe "e3" (some (at_ "nb"))) == "disproved")
  let leaked := ask lowe "e5" (some (at_ "nb"))
  expect "derives: after Alice answers, Ivo can derive nb" (verdictOf leaked == "proved")
  expect "derives: the derivation names the delivering event and the key used" (match leaked with
    | .ok j => let d := ((j.getObjValD "evidence").getObjValD "derivation").compress
               d.contains "\"held\":\"e5\"" && d.contains "opened {nb}pk(I) with sk(I)"
    | _ => false)
  expect "derives: Ivo learns na from Alice's first message" (match ask lowe "e5" none with
    | .ok j => verdictOf (.ok j) == "derived" && (j.getObjValD "holds").compress.contains "{\"from\":\"e1\",\"how\":\"first part of na, A\",\"term\":\"na\"}"
    | _ => false)
  -- an event outside the causal past never contributes; the same event inside it does
  let leak := ev "z" "Mallory" "Ivo" [] (json% {sk: "A"})
  expect "derives: a concurrent leak of sk(A) does not count" (verdictOf (ask (leak :: lowe) "e3" (some (at_ "nb"))) == "disproved")
  let linked := leak :: lowe.map (fun e => if (e.getObjValD "id") == Json.str "e3" then e.setObjVal! "causeIds" (json% ["e2", "z"]) else e)
  expect "derives: the same leak in the causal past opens Bob's reply" (verdictOf (ask linked "e3" (some (at_ "nb"))) == "proved")
  let one := fun (t q : Json) (init : List Json) =>
    -- knows, the tool's earlier name, is still answered
    (run LeanFM.LLMGenerated.Catalog.canonical "knows" (Json.mkObj [("events", Json.arr #[ev "m" "Bob" "Ivo" [] t]), ("actor", Json.str "Ivo"),
      ("at", Json.str "m"), ("initial", Json.arr init.toArray), ("query", q)])).getD (.error "no tool")
  expect "derives: a signature opens with the public key" (verdictOf (one (enc (json% {sk: "B"}) (at_ "m")) (at_ "m") [pkT "B"]) == "proved")
  expect "derives: a public-key ciphertext stays closed without the private key" (verdictOf (one (enc (pkT "B") (at_ "m")) (at_ "m") [pkT "B"]) == "disproved")
  expect "derives: a hash is never inverted" (verdictOf (one (json% {hash: $(at_ "pw")}) (at_ "pw") []) == "disproved")
  expect "derives: a hash can be recomputed from its input" (verdictOf (one (at_ "pw") (json% {hash: $(at_ "pw")}) []) == "proved")
  expect "derives: a malformed term is rejected" (verdictOf (one (json% {atom: 3}) (at_ "m") []) == "rejected")
  expect "derives: a term with two constructors is rejected" (verdictOf (one (json% {atom: "a", key: "k"}) (at_ "m") []) == "rejected")
  expect "derives: an unknown event is rejected" (verdictOf (ask lowe "e9" none) == "rejected")
  -- logic-knows-atom: derivability as a state label inside check_ctl (the derives atom)
  let nsDraft := fun (lowe : Bool) =>
    let m2 := if lowe then json% {tuple: [$(at_ "na"), $(at_ "nb_secr"), $(at_ "B")]} else json% {tuple: [$(at_ "na"), $(at_ "nb_secr")]}
    let tr := fun (src dst msg frm to_ : String) (t : Json) =>
      json% {src: $(src), dst: $(dst), message: $(msg), «from»: $(frm), to: $(to_), term: $(t)}
    -- Alice talks to Ivo; Ivo replays her message to Bob. With Lowe's fix Alice refuses Bob's
    -- reply, because it names Bob and she chose Ivo.
    let toAlice := if lowe then [tr "s3" "refused" "AliceRefuses" "Alice" "Alice" (at_ "refused"),
        -- Bob's last step is still declared; nothing reaches it
        tr "s4" "done" "BobFinishes" "Ivo" "Bob" (enc (pkT "B") (at_ "nb_secr"))]
      else [tr "s3" "s4" "AliceAnswers" "Alice" "Ivo" (enc (pkT "I") (at_ "nb_secr")),
            tr "s4" "done" "BobFinishes" "Ivo" "Bob" (enc (pkT "B") (at_ "nb_secr"))]
    json% {id: "ns", states: ["s0", "s1", "s2", "s3", "s4", "done", "refused"], initial: "s0",
           terminals: ["done", "refused"],
           transitions: $([tr "s0" "s1" "AliceToIvo" "Alice" "Ivo" (enc (pkT "I") (json% {tuple: [$(at_ "na"), $(at_ "A")]})),
                           tr "s1" "s2" "IvoAsAlice" "Ivo" "Bob" (enc (pkT "B") (json% {tuple: [$(at_ "na"), $(at_ "A")]})),
                           tr "s2" "s3" "BobReplies" "Bob" "Alice" (enc (pkT "A") m2)] ++ toAlice),
           knowledge: {Net: {initial: $(ivo), seesAll: true}}}
  let breach := json% {never: {and: [{on: "BobFinishes"}, {derives: {actor: "Net", term: {atom: "nb_secr"}}}]}}
  let nsRes := call "check_ctl" ((Json.mkObj [("task", nsDraft false), ("formula", breach)]).compress)
  expect "derives atom: the 1978 protocol leaks Bob's nonce" (verdictOf nsRes == "disproved")
  expect "derives atom: the counterexample shows the network holding nb" (match nsRes with
    | .ok j => ((lastStep (.ok j)).getObjValD "holds").compress.contains "\"nb_secr\"" | _ => false)
  expect "derives atom: with Lowe's fix the leak is gone"
    (verdictOf (call "check_ctl" ((Json.mkObj [("task", nsDraft true), ("formula", breach)]).compress)) == "proved")
  -- one state, two histories: reached with and without a leak, it is two nodes of the model
  let fork := json% {id: "fork", states: ["s0", "s1", "s2"], initial: "s0", terminals: ["s2"],
    transitions: [{src: "s0", dst: "s1", message: "Leak", «from»: "X", to: "Eve", term: {key: "k"}},
                  {src: "s0", dst: "s1", message: "Quiet", «from»: "X", to: "Y", term: {key: "k"}},
                  {src: "s1", dst: "s2", message: "Sealed", «from»: "X", to: "Eve", term: {enc: {key: {key: "k"}, body: {atom: "s_secr"}}}}],
    knowledge: {Eve: {initial: []}}}
  let at2 := fun (f : Json) => verdictOf (call "check_ctl" ((Json.mkObj [("task", fork), ("formula", f)]).compress))
  expect "derives atom: some history reaches the end knowing s"
    (at2 (json% {EF: {and: [{"at": "s2"}, {derives: {actor: "Eve", term: {atom: "s_secr"}}}]}}) == "proved")
  expect "derives atom: another reaches it without knowing s"
    (at2 (json% {EF: {and: [{"at": "s2"}, {not: {derives: {actor: "Eve", term: {atom: "s_secr"}}}}]}}) == "proved")
  expect "derives atom: so it is not true on every path"
    (at2 (json% {AG: {implies: [{"at": "s2"}, {derives: {actor: "Eve", term: {atom: "s_secr"}}}]}}) == "disproved")
  -- asking whether an actor can derive a term is a secrecy question: the term must be marked first
  let unmarked := fun (f : Json) => call "check_ctl" ((Json.mkObj [("task", fork), ("formula", f)]).compress)
  expect "derives atom: a term not named _secr is rejected, naming the _secr name to give it"
    (verdictOf (unmarked (json% {EF: {derives: {actor: "Eve", term: {key: "k"}}}})) == "rejected" &&
     has (reasonOf (unmarked (json% {EF: {derives: {actor: "Eve", term: {key: "k"}}}}))) "k, which is not marked secret: name it with _secr (k_secr)")
  expect "derives atom: a name ending in _secr is marked, inside a compound term too"
    (verdictOf (unmarked (json% {EF: {derives: {actor: "Eve", term: {hash: {atom: "pw_secr"}}}}})) == "disproved" &&
     at2 (json% {EF: {derives: {actor: "Eve", term: {pair: [{atom: "s_secr"}, {key: "k"}]}}}}) == "proved")
  expect "derives atom: a draft cannot mark secrets in a list; naming is the only mark"
    (has (reasonOf (call "check_ctl" ((Json.mkObj [("task", fork.setObjVal! "secrets" (json% [{atom: "s_secr"}])), ("formula", json% {EF: "stop"})]).compress))) "name each secret with _secr")
  expect "derives atom: an undeclared actor is rejected"
    (at2 (json% {EF: {derives: {actor: "Mallory", term: {atom: "s_secr"}}}}) == "rejected")
  expect "derives atom: canonical tasks declare no knowledge"
    (verdictOf (call "check_ctl" "{\"task\": \"mcp_logic_consult\", \"formula\": {\"EF\": {\"derives\": {\"actor\": \"Agent\", \"term\": {\"atom\": \"x\"}}}}}") == "rejected")
  -- logic-protocol: Needham-Schroeder declared as data, the attacker generated
  let v := fun (x : String) => json% {var: $(x)}
  let encP := fun (k b : Json) => json% {enc: {key: $(k), body: $(b)}}
  let nsRoles := fun (lowe : Bool) =>
    let reply := if lowe then json% {tuple: [$(v "m"), $(at_ "nb_secr"), $(at_ "B")]} else json% {tuple: [$(v "m"), $(at_ "nb_secr")]}
    let expect2 := if lowe then json% {tuple: [$(at_ "na"), $(v "n"), $(v "peer")]} else json% {tuple: [$(at_ "na"), $(v "n")]}
    json% [
      {name: "Alice", steps: [
        {choose: {var: "peer", values: [$(at_ "B"), $(at_ "I")]}},
        {claim: {name: "running", args: [$(at_ "A"), $(v "peer")]}},
        {send: {to: $(v "peer"), message: $(encP (json% {pk: $(v "peer")}) (json% {tuple: [$(at_ "na"), $(at_ "A")]}))}},
        {recv: $(encP (pkT "A") expect2)},
        {send: {to: $(v "peer"), message: $(encP (json% {pk: $(v "peer")}) (v "n"))}},
        {claim: {name: "finished", args: [$(at_ "A"), $(v "peer")]}}]},
      {name: "Bob", steps: [
        {recv: $(encP (pkT "B") (json% {tuple: [$(v "m"), $(v "x")]}))},
        {send: {to: $(v "x"), message: $(encP (json% {pk: $(v "x")}) reply)}},
        {recv: $(encP (pkT "B") (at_ "nb_secr"))},
        {claim: {name: "commit", args: [$(at_ "B"), $(v "x")]}}]}]
  let nsArgs := fun (lowe : Bool) (f : Json) => Json.mkObj
    [ ("roles", nsRoles lowe)
    , ("attacker", json% {name: "Ivo", knows: [$(at_ "A"), $(at_ "B"), $(at_ "I"), $(pkT "A"), $(pkT "B"), $(pkT "I"), {sk: "I"}, $(at_ "ni")]})
    , ("domain", json% [$(at_ "na"), $(at_ "nb_secr"), $(at_ "ni")])
    , ("domains", json% {x: [$(at_ "A"), $(at_ "B"), $(at_ "I")]})
    , ("formula", f) ]
  let secrecy := json% {never: {and: [{claimed: "commit(B, A)"}, {derives: {actor: "Ivo", term: {atom: "nb_secr"}}}]}}
  let agreement := json% {never: {and: [{claimed: "commit(B, A)"}, {not: {claimed: "running(A, B)"}}]}}
  let proto := fun (lowe : Bool) (f : Json) => (run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" (nsArgs lowe f)).getD (.error "no tool")
  let attack := proto false secrecy
  -- logic-bounds-honest: the generated model is closed under its moves, and without its edges it is not
  match parseProtocol (nsArgs false secrecy) with
  | .error e => throw <| IO.userError s!"the 1978 protocol does not parse: {e}"
  | .ok np =>
    let nm := np.explore
    expect "an explored protocol model is closed under its moves" (!nm.truncated && nm.closedUnder np)
    expect "a protocol model without its edges is not closed" (!({ nm with edges := [] }).closedUnder np)
  let rc : LeanFM.Session.Reassembly.Config := { signature := "EVIL" }
  let rm := rc.explore
  expect "an explored reassembly model is closed under its steps" (!rm.truncated && rm.closedUnder rc)
  expect "a reassembly model without its edges is not closed" (!({ rm with edges := [] }).closedUnder rc)
  expect "secretVerdict: a cut model keeps and leaks nothing"
    (secretVerdict true (.error "x") == "resource-limit" && secretVerdict false (.error "x") == "resource-limit")
  expect "secretsVerdict: proved only when all were kept, disproved when one leaked"
    (secretsVerdict ["kept", "kept"] == "proved" && secretsVerdict ["kept", "resource-limit"] == "resource-limit" &&
     secretsVerdict ["resource-limit", "leaked"] == "disproved" && secretsVerdict ["kept", "unknown"] == "resource-limit")
  expect "check_protocol: the 1978 protocol leaks Bob's nonce" (verdictOf attack == "disproved")
  expect "check_protocol: the attack is Lowe's, through Ivo" (match attack with
    | .ok j => let w := (j.getObjValD "wire").compress
               w.contains "{\"event\":\"send\",\"from\":\"Alice\",\"term\":\"{na, A}pk(I)\",\"to\":\"I\",\"via\":\"Ivo\"}" &&
               w.contains "{\"event\":\"recv\",\"from\":\"Ivo\",\"term\":\"{na, A}pk(B)\",\"to\":\"Bob\"}" &&
               w.contains "{\"event\":\"send\",\"from\":\"Alice\",\"term\":\"{nb_secr}pk(I)\",\"to\":\"I\",\"via\":\"Ivo\"}"
    | _ => false)
  expect "check_protocol: every wire hop agrees with its evidence event" (match attack with
    | .ok j =>
      let events := match (j.getObjValD "evidence").getObjValD "path" with
        | .arr ps => ps.toList.filterMap fun (s : Json) => (s.getObjValD "message").getStr?.toOption
        | _ => []
      let hops := match j.getObjValD "wire" with | .arr hs => hs.toList | _ => []
      let str := fun (h : Json) (k : String) => ((h.getObjValD k).getStr?.toOption).getD "?"
      let said := hops.map fun h => if str h "event" == "send"
        then s!"{str h "from"} -> {str h "to"}: {str h "term"}" else s!"{str h "to"} <- {str h "term"}"
      -- the hops, read back as events, are exactly the message events of the path, in order
      !hops.isEmpty && said == events.filter (fun e => (e.splitOn " -> ").length > 1 || (e.splitOn " <- ").length > 1) &&
      -- a send is never addressed to the network itself
      hops.all fun h => str h "event" != "send" || (str h "via" == "Ivo" && str h "to" != "Ivo")
    | _ => false)
  expect "check_protocol: authentication fails in 1978" (verdictOf (proto false agreement) == "disproved")
  expect "check_protocol: Lowe's fix keeps the nonce secret" (verdictOf (proto true secrecy) == "proved")
  expect "check_protocol: Lowe's fix keeps agreement" (verdictOf (proto true agreement) == "proved")
  -- secrets (decision logic-secrets): nb_secr marked by name, no formula
  let secretNs := fun (lowe : Bool) =>
    let j := nsArgs lowe (json% {EF: true})
    (run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" (match j with | .obj kvs => Json.obj (kvs.erase "formula") | o => o)).getD (.error "no tool")
  let leakedNb := fun (o : ToolOutcome) => match o with
    | .ok j => (j.getObjValD "secrets").compress.contains "\"term\":\"nb_secr\"" && (j.getObjValD "secrets").compress.contains "\"verdict\":\"leaked\""
    | _ => false
  expect "secrets: nb_secr leaks in 1978" (verdictOf (secretNs false) == "disproved" && leakedNb (secretNs false))
  -- unconditional secrecy fails even with Lowe's fix: Bob may run with Ivo and tell him nb; that is why conditional secrecy stays a formula
  expect "secrets: nb_secr is told to Ivo when Bob runs with him, even with Lowe's fix" (leakedNb (secretNs true))
  expect "secrets: the leak shows what crossed the wire" (match secretNs false with
    | .ok j => (j.getObjValD "secrets").compress.contains "\"wire\":[{"
    | _ => false)
  expect "check_protocol: an honest run can still complete"
    (verdictOf (proto true (json% {EF: {and: [{claimed: "commit(B, A)"}, {claimed: "finished(A, B)"}]}})) == "proved")
  expect "check_protocol: sending an unbound variable is rejected"
    (reasonOf ((run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" (Json.mkObj [("roles", json% [{name: "R", steps: [{send: {to: {atom: "S"}, message: {var: "y"}}}]}]),
      ("attacker", json% {name: "Ivo"}), ("formula", json% true)])).getD (.error "")) |>.contains "sends y before anything binds it")
  expect "check_protocol: the attacker cannot be an honest role"
    (verdictOf ((run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" (Json.mkObj [("roles", json% [{name: "Ivo", steps: []}]),
      ("attacker", json% {name: "Ivo"}), ("formula", json% true)])).getD (.error "")) == "rejected")
  expect "check_protocol: a claim no role makes is an unknown name"
    (verdictOf (proto false (json% {EF: {claimed: "commit(B, Z)"}})) == "rejected")
  -- Sessions: a challenge-response protocol with one shared key falls to reflection, which needs
  -- a second session of Bob to answer his own challenge.
  let reflArgs := fun (bob : Json) (f : Json) => json% {
    roles: [
      {name: "Alice", steps: [
        {fresh: "na"},
        {claim: {name: "running", args: [{atom: "A"}, {atom: "B"}]}},
        {send: {to: {atom: "B"}, message: {var: "na"}}},
        {recv: {pair: [{enc: {key: {key: "kAB"}, body: {var: "na"}}}, {var: "m"}]}},
        {send: {to: {atom: "B"}, message: {enc: {key: {key: "kAB"}, body: {var: "m"}}}}},
        {claim: {name: "finished", args: [{atom: "A"}, {atom: "B"}]}}]},
      $(bob)],
    attacker: {name: "Ivo", knows: [{atom: "A"}, {atom: "B"}, {atom: "ni"}]},
    domain: [{atom: "na"}, {atom: "nb"}, {atom: "ni"}],
    formula: $(f) }
  let bobSteps := json% [
    {recv: {var: "c"}},
    {fresh: "nb"},
    {send: {to: {atom: "A"}, message: {pair: [{enc: {key: {key: "kAB"}, body: {var: "c"}}}, {var: "nb"}]}}},
    {recv: {enc: {key: {key: "kAB"}, body: {var: "nb"}}}},
    {claim: {name: "commit", args: [{atom: "B"}, {atom: "A"}]}}]
  let bobWith := fun (n : Nat) => Json.mkObj [("name", "Bob"), ("sessions", toJson n), ("steps", bobSteps)]
  let impersonation := json% {never: {and: [{claimed: "commit(B, A)"}, {not: {claimed: "running(A, B)"}}]}}
  let refl := fun (n : Nat) (f : Json) => (run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" (reflArgs (bobWith n) f)).getD (.error "no tool")
  expect "check_protocol: with one session of Bob, reflection is impossible" (verdictOf (refl 1 impersonation) == "proved")
  let reflected := refl 2 impersonation
  expect "check_protocol: with two sessions of Bob, Ivo impersonates Alice" (verdictOf reflected == "disproved")
  expect "check_protocol: Bob's second session answers his first session's challenge" (match reflected with
    | .ok j => let w := (j.getObjValD "wire").compress
               w.contains "{\"event\":\"recv\",\"from\":\"Ivo\",\"term\":\"nb\",\"to\":\"Bob#2\"}" &&
               w.contains "{\"event\":\"send\",\"from\":\"Bob#2\",\"term\":\"{nb}kAB, nb#2\",\"to\":\"A\",\"via\":\"Ivo\"}" &&
               w.contains "{\"event\":\"recv\",\"from\":\"Ivo\",\"term\":\"{nb}kAB\",\"to\":\"Bob\"}" &&
               !w.contains "\"from\":\"Alice\""
    | _ => false)
  expect "check_protocol: an honest run still completes with two sessions"
    (verdictOf (refl 2 (json% {EF: {and: [{claimed: "commit(B, A)"}, {claimed: "finished(A, B)"}]}})) == "proved")
  let rejects := fun (label : String) (args : Json) (needle : String) =>
    expect label (match run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" args with
      | some (.error e) => e.contains needle
      | _ => false)
  rejects "check_protocol: more sessions than the bound are rejected"
    (reflArgs (bobWith 5) (json% true)) "sessions is 1 to 4"
  rejects "check_protocol: sessions adding up past the thread bound are rejected"
    (reflArgs (Json.mkObj [("name", "Bob"), ("sessions", toJson (4 : Nat)), ("steps", bobSteps)]) (json% true) |>.setObjVal! "roles"
      (json% [{name: "P", sessions: 4, steps: []}, {name: "Q", sessions: 4, steps: []}, {name: "R", steps: []}]))
    "add up to 9 threads"
  rejects "check_protocol: a role name with # is rejected, since sessions use it"
    (reflArgs (Json.mkObj [("name", "Bob#2"), ("steps", bobSteps)]) (json% true)) "may not contain #"
  rejects "check_protocol: two roles making the same fresh variable are rejected"
    (reflArgs (Json.mkObj [("name", "Bob"), ("steps", json% [{fresh: "na"}])]) (json% true)) "made by one step of one role"
  rejects "check_protocol: a fresh value the attacker already knows is rejected"
    ((reflArgs (bobWith 1) (json% true)).setObjVal! "attacker" (json% {name: "Ivo", knows: [{atom: "nb"}]}))
    "which the attacker already knows"
  rejects "check_protocol: sending a fresh variable before making it is rejected"
    (reflArgs (Json.mkObj [("name", "Bob"), ("steps", json% [{send: {to: {atom: "A"}, message: {var: "nb"}}}, {fresh: "nb"}])]) (json% true))
    "sends nb before anything binds it"
  -- A defender on the path: what it can see decides what it can stop.
  let guarded := fun (bobRecv : Json) (defender : Json) (f : Json) =>
    let a := json% {
      roles: [{name: "Bob", steps: [{recv: $(bobRecv)}, {claim: {name: "accept", args: [{atom: "B"}, {var: "x"}]}}]}],
      attacker: {name: "Ivo", knows: [{atom: "B"}, {atom: "good"}, {atom: "bad"}, {pk: "B"}]},
      domain: [{atom: "good"}, {atom: "bad"}],
      formula: $(f) }
    (run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" (if defender.isNull then a else a.setObjVal! "defender" defender)).getD (.error "no tool")
  let neverBad := json% {never: {claimed: "accept(B, bad)"}}
  let goodGets := json% {EF: {claimed: "accept(B, good)"}}
  let plain := json% {var: "x"}
  let sealed := json% {enc: {key: {pk: "B"}, body: {var: "x"}}}
  let ips := json% {name: "Guard", protects: ["Bob"], drop: [{atom: "bad"}]}
  let tls := json% {name: "Guard", protects: ["Bob"], knows: [{sk: "B"}], drop: [{atom: "bad"}]}
  let scrub := json% {name: "Guard", protects: ["Bob"], rewrite: [{"match": {atom: "bad"}, replace: {atom: "good"}}]}
  expect "check_protocol: with no defender, Bob accepts bad" (verdictOf (guarded plain Json.null neverBad) == "disproved")
  expect "check_protocol: a defender that drops bad stops it in plaintext" (verdictOf (guarded plain ips neverBad) == "proved")
  expect "check_protocol: the defender still lets good through" (verdictOf (guarded plain ips goodGets) == "proved")
  let evaded := guarded sealed ips neverBad
  expect "check_protocol: bad sealed for Bob goes past a defender without the key" (verdictOf evaded == "disproved")
  expect "check_protocol: the evasion is delivered by the defender, sealed" (match evaded with
    | .ok j => (j.getObjValD "wire").compress.contains "{\"event\":\"recv\",\"from\":\"Guard\",\"term\":\"{bad}pk(B)\",\"to\":\"Bob\"}"
    | _ => false)
  expect "check_protocol: a defender holding Bob's key sees inside and drops it" (verdictOf (guarded sealed tls neverBad) == "proved")
  expect "check_protocol: and still delivers sealed good" (verdictOf (guarded sealed tls goodGets) == "proved")
  expect "check_protocol: a rewriting defender turns bad into good" (verdictOf (guarded plain scrub neverBad) == "proved")
  let scrubOnly := json% {
    roles: [{name: "Bob", steps: [{recv: {var: "x"}}, {claim: {name: "accept", args: [{atom: "B"}, {var: "x"}]}}]}],
    attacker: {name: "Ivo", knows: [{atom: "bad"}]}, domain: [{atom: "good"}, {atom: "bad"}],
    defender: $(scrub), formula: {EF: {claimed: "accept(B, good)"}}}
  expect "check_protocol: the rewrite shows in the evidence" (match (run LeanFM.LLMGenerated.Catalog.canonical "check_protocol" scrubOnly).getD (.error "") with
    | .ok j => (j.getObjValD "evidence").compress.contains "Bob <- good (Guard rewrote bad)"
    | _ => false)
  expect "check_protocol: the defender's link is not the attacker's" (match guarded sealed tls goodGets with
    | .ok j => (j.getObjValD "note").compress.contains "except Guard's links to the roles it protects"
    | _ => false)
  let withDefender := fun (d : Json) => (json% {
      roles: [{name: "Bob", steps: [{recv: {var: "x"}}]}], attacker: {name: "Ivo"}, domain: [{atom: "a"}], formula: true}).setObjVal! "defender" d
  rejects "check_protocol: a defender protecting an undeclared role is rejected"
    (withDefender (json% {name: "Guard", protects: ["Carol"]})) "not a declared role"
  rejects "check_protocol: a defender named like the attacker is rejected"
    (withDefender (json% {name: "Ivo", protects: ["Bob"]})) "neither an honest role nor the attacker"
  rejects "check_protocol: a rewrite inventing a variable is rejected"
    (withDefender (json% {name: "Guard", protects: ["Bob"], rewrite: [{"match": {atom: "a"}, replace: {var: "y"}}]})) "its match does not bind"
  -- Stream reassembly: the defender and the host must agree on overlaps, or segmentation evades.
  let reasm := fun (a : Json) => (run LeanFM.LLMGenerated.Catalog.canonical "check_reassembly" a).getD (.error "no tool")
  let segsOf := fun (r : ToolOutcome) => match r with | .ok j => (j.getObjValD "segments").compress | _ => ""
  let firstLast := reasm (json% {})
  expect "check_reassembly: first-wins defender, last-wins host: evaded" (verdictOf firstLast == "disproved")
  expect "check_reassembly: the evasion writes a decoy byte, then the signature over it"
    (segsOf firstLast == "[{\"data\":\".\",\"offset\":\"0\"},{\"data\":\"EVIL\",\"offset\":\"0\"}]")
  let lastFirst := reasm (json% {box: "last", host: "first"})
  expect "check_reassembly: last-wins defender, first-wins host: evaded" (verdictOf lastFirst == "disproved")
  expect "check_reassembly: that evasion sends the signature's first byte, then a decoy over it"
    (segsOf lastFirst == "[{\"data\":\"E\",\"offset\":\"0\"},{\"data\":\".VIL\",\"offset\":\"0\"}]")
  expect "check_reassembly: the same policy on both sides cannot be evaded (first)" (verdictOf (reasm (json% {box: "first", host: "first"})) == "proved")
  expect "check_reassembly: the same policy on both sides cannot be evaded (last)" (verdictOf (reasm (json% {box: "last", host: "last"})) == "proved")
  expect "check_reassembly: a matched policy still lets the signature through to be caught"
    (verdictOf (reasm (json% {box: "first", host: "first", formula: {EF: {claimed: "alerted(EVIL)"}}})) == "proved")
  expect "check_reassembly: a passive defender is evaded the same way, without an alert" (verdictOf (reasm (json% {mode: "passive"})) == "disproved")
  let rReject := fun (label : String) (a : Json) (needle : String) =>
    expect label (match run LeanFM.LLMGenerated.Catalog.canonical "check_reassembly" a with | some (.error e) => e.contains needle | _ => false)
  rReject "check_reassembly: a long signature is rejected" (json% {signature: "LONGER"}) "1 to 4 characters"
  rReject "check_reassembly: a signature with the decoy mark is rejected" (json% {signature: "A.B"}) "may not contain ."
  rReject "check_reassembly: an unknown policy is rejected" (json% {box: "middle"}) "\"first\""
  rReject "check_reassembly: an unknown mode is rejected" (json% {mode: "loud"}) "blocking"
  expect "derives: a dangling reference is rejected" (verdictOf (ask [ev "e1" "A" "Ivo" ["e0"] (at_ "x")] "e1" none) == "rejected")
  expect "oversized arguments rejected"
    (verdictOf ((run LeanFM.LLMGenerated.Catalog.canonical "explain_formula" (Json.mkObj [("formula", Json.str (String.ofList (List.replicate 70000 'x')))])).getD (.error "")) == "rejected")
  -- the secret atom over a draft (decision logic-ctl-model): a transition carries secret field paths
  let secretDraft := json% {states: ["s0", "s1", "s2", "s3"], initial: "s0", terminals: ["s3"],
    transitions: [{src: "s0", dst: "s1", message: "Login", "from": "App", to: "Idp", secrets: ["password_secr"]},
                  {src: "s1", dst: "s2", message: "Token", "from": "Idp", to: "App", secrets: ["grant.token_secr"]},
                  {src: "s2", dst: "s3", message: "Audit", "from": "App", to: "Log"}]}
  let sec := fun (f : Json) => (run LeanFM.LLMGenerated.Catalog.canonical "check_ctl" (Json.mkObj [("task", secretDraft), ("formula", f)])).getD (.error "no tool")
  expect "secret: possibly secret is proved" (verdictOf (sec (json% {EF: {secret: {}}})) == "proved")
  expect "secret: always not secret is disproved at the first step that carries one"
    (verdictOf (sec (json% {AG: {not: {secret: {}}}})) == "disproved" && (lastStep (sec (json% {AG: {not: {secret: {}}}}))).getObjValD "message" == "Login")
  expect "secret: no secret ever reaches Log" (verdictOf (sec (json% {AG: {not: {secret: {to: "Log"}}}})) == "proved")
  expect "secret: from and to tell the steps apart"
    (verdictOf (sec (json% {EF: {secret: {"from": "Idp", to: "App"}}})) == "proved" &&
     verdictOf (sec (json% {EF: {secret: {"from": "Idp", to: "App", field: "password_secr"}}})) == "disproved")
  expect "secret: a field matches the whole path or its last segment"
    (verdictOf (sec (json% {EF: {secret: {field: "token_secr"}}})) == "proved" &&
     verdictOf (sec (json% {EF: {secret: {field: "grant.token_secr"}}})) == "proved")
  expect "secret: the notation shows field and roles" (notationOf "{\"AG\": {\"not\": {\"secret\": {\"field\": \"password_secr\", \"to\": \"Idp\"}}}}" == "always ¬secret(password_secr) →Idp")
  expect "secret: an absent field is rejected" (has (reasonOf (sec (json% {EF: {secret: {field: "pin_secr"}}}))) "carries a secret field pin_secr")
  expect "secret: an unknown role is rejected" (has (reasonOf (sec (json% {EF: {secret: {to: "Bank"}}}))) "has no role Bank")
  expect "secret: a draft without secrets rejects any secret atom"
    (has (reasonOf ((run LeanFM.LLMGenerated.Catalog.canonical "check_ctl" (json% {task: {states: ["a", "b"], initial: "a", terminals: ["b"], transitions: [{src: "a", dst: "b", message: "M"}]},
      formula: {EF: {secret: {}}}})).getD (.error ""))) "carries a secret field")
  expect "secret: an unknown key is rejected" (verdictOf (sec (json% {EF: {secret: {who: "x"}}})) == "rejected")
  -- the atoms are on M and stop; after and terminal are refused naming them (selfhost.mcp.logic.on)
  expect "(on A) and stop read the same in both forms"
    (readsAs "(possibly (and (on A) stop))" != Json.null &&
     (((parseBounded (parseJ "{\"EF\": {\"and\": [{\"on\": \"A\"}, \"stop\"]}}")).toOption.map Formula.toJson).getD Json.null) == readsAs "(possibly (and (on A) stop))")
  expect "on and stop are written back as written" (sexprOf (Json.str "(always (implies (on A) (possibly stop)))") == "(always (implies (on A) (possibly stop)))")
  expect "after is refused naming on, in both forms"
    (has (reasonOf (call "explain_formula" "{\"formula\": \"(possibly (after A))\"}")) "after is now on" &&
     has (reasonOf (call "explain_formula" "{\"formula\": {\"EF\": {\"after\": \"A\"}}}")) "after is now on")
  expect "terminal is refused naming stop, in both forms"
    (has (reasonOf (call "explain_formula" "{\"formula\": \"(inevitably terminal)\"}")) "terminal is now stop" &&
     has (reasonOf (call "explain_formula" "{\"formula\": {\"AF\": \"terminal\"}}")) "terminal is now stop")
  expect "toJson writes on and stop" ((Formula.and [.after "A", .terminal]).toJson.compress == "{\"and\":[{\"on\":\"A\"},\"stop\"]}")
  expect "the readings say on delivery and may stop" ((Formula.after "A").reading == "A was just delivered" && Formula.terminal.reading == "the conversation may stop")
  -- a conversation state is one term: (state M) must go on, (state M stop) may stop (selfhost.mcp.logic.state)
  expect "(state A) and (state A stop) read the same in both forms"
    (readsAs "(and (state A) (state B stop))" != Json.null &&
     (((parseBounded (parseJ "{\"and\": [{\"state\": \"A\"}, {\"state\": [\"B\", \"stop\"]}]}")).toOption.map Formula.toJson).getD Json.null) == readsAs "(and (state A) (state B stop))")
  expect "state is written back as written" (sexprOf (Json.str "(follows (state A) (state B stop))") == "(follows (state A) (state B stop))")
  expect "state notation" (notationOf "{\"follows\": [{\"state\": \"A\"}, {\"state\": [\"B\", \"stop\"]}]}" == "follows(state A, state B stop)")
  expect "(state A go) and (state) are refused"
    ((parseBounded (Json.str "(state A go)")).toOption.isNone && (parseBounded (Json.str "(state)")).toOption.isNone &&
     (parseBounded (parseJ "{\"state\": [\"A\", \"go\"]}")).toOption.isNone)
  let st := "{\"states\": [\"a\", \"b\", \"c\"], \"initial\": \"a\", \"terminals\": [\"c\"], \"transitions\": [{\"src\": \"a\", \"dst\": \"b\", \"message\": \"A\"}, {\"src\": \"b\", \"dst\": \"c\", \"message\": \"B\"}]}"
  let onSt (f : String) := verdictOf (call "check_ctl" ("{\"task\": " ++ st ++ ", \"formula\": \"" ++ f ++ "\"}"))
  expect "state decides as on with stop or not stop"
    (onSt "(follows (state A) (state B stop))" == "proved" && onSt "(follows (state A) (state B))" == "disproved" &&
     onSt "(possibly (state A))" == onSt "(possibly (and (on A) (not stop)))" && onSt "(possibly (state A stop))" == "disproved")
  expect "a state naming an unknown message is refused" (onSt "(possibly (state Nope))" == "rejected")
  -- the table form: transition over states, final, start (selfhost.mcp.logic.state)
  expect "transition, final and start are written back in table form"
    (sexprOf (Json.str "(transition start A)") == "(transition start A)" &&
     sexprOf (Json.str "(transition A (B stop))") == "(transition A (B stop))" && sexprOf (Json.str "(final B)") == "(final B)")
  expect "transition reads the same from JSON"
    ((((parseBounded (parseJ "{\"transition\": [{\"state\": \"A\"}, {\"state\": [\"B\", \"stop\"]}]}")).toOption.map Formula.toJson).getD Json.null) == readsAs "(transition A (B stop))")
  expect "transition notation" (notationOf "{\"transition\": [\"start\", {\"state\": \"A\"}]}" == "transition(start, A)")
  expect "transition, final and start decide as follows over states"
    (onSt "(transition start A)" == "proved" && onSt "(transition A (B stop))" == "proved" && onSt "(final B)" == "proved" &&
     onSt "(transition A B)" == "disproved" && onSt "(transition start (A stop))" == "disproved" &&
     onSt "(transition A (B stop))" == onSt "(follows (state A) (state B stop))")
  expect "transition and final unfold to follows over states"
    ((((parseBounded (Json.str "(final B)")).toOption.map (·.unfold)).getD .tt) ==
       ((Formula.follows (.state "B" true) [.state "B" true]).unfold))
  expect "a malformed transition, final or start is refused"
    (["(transition A)", "(final)", "(final (B stop))", "(transition A (B go))", "(start go)"].all fun t => (parseBounded (Json.str t)).toOption.isNone)
  -- words that read as English and unfold to one primitive each (selfhost.mcp.logic.words)
  for (sx, js, note, prim) in [
      ("(possibly (on A))", "{\"possibly\": {\"on\": \"A\"}}", "possibly A", "(EF (on A))"),
      ("(inevitably (on A))", "{\"inevitably\": {\"on\": \"A\"}}", "inevitably A", "(AF (on A))"),
      ("(always (on A))", "{\"always\": {\"on\": \"A\"}}", "always A", "(AG (on A))"),
      ("(someAlways (on A))", "{\"someAlways\": {\"on\": \"A\"}}", "someAlways A", "(EG (on A))"),
      ("(allNext (on A))", "{\"allNext\": {\"on\": \"A\"}}", "allNext A", "(AX (on A))"),
      ("(someNext (on A))", "{\"someNext\": {\"on\": \"A\"}}", "someNext A", "(EX (on A))"),
      ("(allUntil (on A) (on B))", "{\"allUntil\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}", "A allUntil B", "(AU (on A) (on B))"),
      ("(someUntil (on A) (on B))", "{\"someUntil\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}", "A someUntil B", "(EU (on A) (on B))"),
      ("(allUnless (on A) (on B))", "{\"allUnless\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}", "A allUnless B", "(AW (on A) (on B))"),
      ("(someUnless (on A) (on B))", "{\"someUnless\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}", "A someUnless B", "(EW (on A) (on B))")] do
    expect s!"{note} reads the same from JSON and from an s-expression"
      (readsAs sx == (((parseBounded (parseJ js)).toOption.map Formula.toJson).getD Json.null) && readsAs sx != Json.null)
    expect s!"{note}: notation" (notationOf js == note)
    expect s!"{note} is written back as written" (sexprOf (Json.str sx) == sx)
    let w := (parseBounded (Json.str sx)).toOption.getD .tt
    let p := (parseBounded (Json.str prim)).toOption.getD .ff
    expect s!"{note} reads and negates as {prim}" (w.reading == p.reading && w.negate.symbols == p.negate.symbols)
  expect "a word with the wrong number of formulas is refused, in both forms"
    (["(inevitably (on A) (on B))", "(allUntil (on A))", "(allNext)"].all (fun t => (parseBounded (Json.str t)).toOption.isNone) &&
     (parseBounded (parseJ "{\"allUntil\": [{\"on\": \"A\"}]}")).toOption.isNone)
  expect "a two-place word is parenthesized as an operand" (notationOf "{\"always\": {\"allUntil\": [{\"on\": \"A\"}, {\"on\": \"B\"}]}}" == "always (A allUntil B)")
  for (wf, pf) in [("(always (implies (on Order) (inevitably (or (on Receipt) (on SoldOut)))))", "(AG (implies (on Order) (AF (or (on Receipt) (on SoldOut)))))"),
      ("(possibly (on SoldOut))", "(EF (on SoldOut))"), ("(allNext (on Quote))", "(AX (on Quote))"),
      ("(someNext (on Order))", "(EX (on Order))"), ("(inevitably (on Receipt))", "(AF (on Receipt))"),
      ("(allUntil (not (on Pay)) (on Quote))", "(AU (not (on Pay)) (on Quote))"),
      ("(allUnless (not (on Pay)) (on Quote))", "(AW (not (on Pay)) (on Quote))"),
      ("(someUnless (not (on Pay)) (on Quote))", "(EW (not (on Pay)) (on Quote))"),
      ("(someUntil (not (on Quote)) (on SoldOut))", "(EU (not (on Quote)) (on SoldOut))"),
      ("(someAlways (not stop))", "(EG (not stop))")] do
    expect s!"{wf} has its primitive's verdict ({onShop wf})" (onShop wf == onShop pf && onShop wf != "rejected")
  -- unfold: the plain CTL under words and functions
  let mixed := "(always (implies (on Order) (inevitably (outcomes (on Receipt) (on SoldOut)))))"
  let unfolded := match call "explain_formula" ("{\"formula\": \"" ++ mixed ++ "\"}") with
    | .ok j => ((j.getObjValD "unfolded").getObjValAs? String "sexpr").toOption.getD "" | _ => ""
  let flat := (unfolded.replace "\n" " ").splitOn " " |>.filter (· != "") |> " ".intercalate
  expect s!"explain_formula's unfolded has no word or function left: {flat}"
    (flat != "" && ["always", "inevitably", "outcomes", "possibly", "never", "stronglyImplies"].all (fun w => !has flat ("(" ++ w ++ " ")) && has flat "(AG ")
  expect "the unfolded formula is decided the same" (onShop flat == onShop mixed && onShop mixed != "rejected")
  expect "unfold expands stronglyImplies and never too"
    ((((parseBounded (Json.str "(stronglyImplies (on A) (never (on B)))")).toOption.map (·.unfold.symbols)).getD "") == "possibly A ∧ always (A → always ¬B)")
  -- logic-signal: the sliding-window margin agrees with the evaluator that recomputes every branch at
  -- each sample, over SignalTests' random claims and runs; compiled here, as a #guard took 48 s
  expect "check_signal's margin agrees with the reference on 3000 random claims and runs"
    (LeanFM.SignalTests.disagreements 3000 == 0)
  IO.println "ok: all LeanFM.Logic tests passed"
