import LeanFM.RequirementCtl

/-! Tests for selfhost.requirements.map and selfhost.implementations.map (decision requirement-maps):
the maps read as written, every forbidden shape is refused, and each kind converts to CTL. -/
namespace LeanFM.Session.RequirementMapsTests
open Lean LeanFM.Session LeanFM.RequirementCtl

def order := include_str "../../examples/sessions/PlaceOrder.leanfm"
def withMap (body : String) : String := order ++ "\nrequirements {\n" ++ body ++ "}\n"
def mapOf (t : String) : Except String (List (String × Text.Pointer)) :=
  (Text.readText t).map fun (_, a) => (a.reqMap.getD #[]).toList
def refused (t part : String) : Bool := match Text.readText t with
  | .error e => (e.splitOn part).length > 1 | .ok _ => false

-- a map with each pointer kind
#guard (mapOf (withMap "  \"placed\" => PlaceOrder;\n  \"pay\" => PlaceOrder satisfies (AG (implies (on Pay) (AX (on Charge))));\n  \"refunds\" => sorry \"later\";\n  \"bare\" => sorry;\n")).toOption ==
  some [("placed", .protocol "PlaceOrder"), ("pay", .formula "PlaceOrder" "(AG (implies (on Pay) (AX (on Charge))))"),
       ("refunds", .sorry_ "later"), ("bare", .sorry_ "")]
-- refused: an unknown protocol (an error, not a sorry), a duplicate, an empty or long name, an
-- unbalanced formula, a second map, an item after the map
#guard refused (withMap "  \"x\" => placeOrder;\n") "no protocol placeOrder is defined in this file"
#guard refused (withMap "  \"x\" => sorry;\n  \"x\" => sorry;\n") "is in the map twice"
#guard refused (withMap "  \"\" => sorry;\n") "must not be empty"
#guard refused (withMap ("  \"" ++ "".pushn 'n' 201 ++ "\" => sorry;\n")) "at most 200 characters"
#guard refused (withMap "  \"x\" => PlaceOrder satisfies (AG (on Pay);\n") "parentheses close"
-- the double turnstile is retired: refused where it stands, naming satisfies (selfhost.session.keywords)
#guard refused (withMap "  \"x\" => PlaceOrder ⊨ (AG (on Pay));\n") "write satisfies, not ⊨"
#guard refused (withMap "  \"x\" => sorry;\n" ++ "requirements {\n}\n") "the requirements map is the file's last item"
#guard refused (withMap "  \"x\" => sorry;\n" ++ "protocol Q (A, B) { M from A to B; }\n") "the requirements map is the file's last item"

-- an implementation block: refinements, evidence, own CTL and hints
def impl := "import LeanFM.Session.Syntax\nimplementation Go of Orders.Requirements {\n  refines PlaceOrder by ShopImpl;\n  \"placed\" => conform \"logs/o.jsonl\";\n  \"pay\" => test \"PayTests.ok\";\n  \"refunds\" => sorry;\n  \"own\" => ShopImpl satisfies (AG (EF stop));\n  hint \"Implement as Go\";\n}\n"
#guard match Text.readMaps impl with
  | .ok (_, a) => match a.impls.toList with
    | [d] => d.name == "Go" && d.of == "Orders.Requirements" && d.refines == [("PlaceOrder", "ShopImpl")] &&
        d.entries == [("placed", .conform "logs/o.jsonl"), ("pay", .test "PayTests.ok"), ("refunds", .pointer (.sorry_ "")),
          ("own", .pointer (.formula "ShopImpl" "(AG (EF stop))"))] && d.hints == ["Implement as Go"]
    | _ => false
  | .error _ => false
-- a file of only an implementation reads for its maps, never as a protocol for the session tools
#guard (Text.readText impl).toOption.isNone
#guard match Text.readMaps (impl.replace "  \"refunds\" => sorry;\n" "  \"pay\" => sorry;\n") with
  | .error e => (e.splitOn "is in implementation Go twice").length > 1 | .ok _ => false
#guard match Text.readMaps (impl.replace "hint \"Implement as Go\"" "hint \"  \"") with
  | .error e => (e.splitOn "a hint must say something").length > 1 | .ok _ => false

-- textThrough cuts after the named protocol, so the session tools check that one
def two := order ++ "\nprotocol Ping (A, B) { M from A to B; }\nrequirements {\n  \"x\" => PlaceOrder;\n}\n"
#guard match Text.textThrough two "PlaceOrder" with
  | .ok t => (t.splitOn "protocol Ping").length == 1 && (t.splitOn "requirements {").length == 1 | .error _ => false
#guard (Text.textThrough two "Nope").toOption.isNone

-- each kind converts to CTL and is decided over the protocol it names
#guard (checkPointer two (.protocol "PlaceOrder")).met
#guard (checkPointer two (.formula "PlaceOrder" "(AG (EF stop))")).met
#guard let c := checkPointer two (.formula "PlaceOrder" "(AG (not (on Pay)))"); !c.met && c.failing && c.verdict == "disproved"
#guard (checkPointer two (.formula "PlaceOrder" "(AG (bogus")).failing
#guard let c := checkPointer two (.sorry_ "why"); c.usesSorry && !c.met && !c.failing
#guard (checkPointer two (.protocol "Nope")).failing
#guard let h := hintChecked; !h.met && !h.failing && !h.usesSorry && h.verdict == "true"
-- conform: a run that keeps the protocol meets it, one that breaks a where clause fails
def ev (i l s d : String) (c : Option String) (body : List (String × Json)) : Json :=
  Json.mkObj ([("id", Json.str i), ("label", Json.str l), ("from", Json.str s), ("to", Json.str d), ("body", Json.mkObj body)] ++
    (match c with | some x => [("cause", Json.str x)] | none => []))
def run (amount : Nat) : Json := Json.arr #[ev "o1" "CreateOrder" "Client" "Shop" none [("item", "tea"), ("quantity", (1 : Nat))],
  ev "q1" "Quote" "Shop" "Client" (some "o1") [("price", (10 : Nat))], ev "p1" "Pay" "Client" "Shop" (some "q1") [("amount", amount)],
  ev "c1" "Charge" "Shop" "Bank" (some "p1") [("amount", amount)], ev "d1" "Charged" "Bank" "Shop" (some "c1") [],
  ev "r1" "Receipt" "Shop" "Client" (some "d1") [("amount", amount)]]
#guard (checkConform two (.protocol "PlaceOrder") (.ok (run 10))).met
#guard (checkConform two (.protocol "PlaceOrder") (.ok (run 12))).failing
#guard (checkConform two (.sorry_ "") (.ok (run 10))).failing
-- a formula requirement judged on the run: tested, pending (not shown yet) or refuted with its counterexample
#guard let c := checkConform two (.formula "PlaceOrder" "(stronglyImplies (on Pay) (inevitably (on Receipt)))") (.ok (run 10))
  c.met && c.verdict == "tested" && c.standing == "tested"
#guard let c := checkConform two (.formula "PlaceOrder" "(possibly (on Refund))") (.ok (run 10))
  !c.met && !c.failing && c.verdict == "pending"
#guard let c := checkConform two (.formula "PlaceOrder" "(never (on Charge))") (.ok (run 10))
  c.failing && c.verdict == "refuted" && (c.reading.splitOn "counterexample: the first 4 events").length > 1 && (c.reading.splitOn "c1").length > 1
#guard let c := checkConform two (.formula "PlaceOrder" "(always (at s1))") (.ok (run 10))
  c.usesSorry && c.verdict == "unjudged"

-- the computed standing: proved, tested, sorry, failing; a bare test name is sorry
#guard status (checkPointer two (.protocol "PlaceOrder")) (some (checkConform two (.protocol "PlaceOrder") (.ok (run 10)))) == "proved"
#guard status (checkPointer two (.protocol "PlaceOrder")) (some (testChecked "t")) == "sorry"
#guard (testChecked "t").usesSorry && !(testChecked "t").met
#guard status (checkPointer two (.protocol "PlaceOrder")) none == "sorry"
#guard status (sorryChecked "") (some (checkConform two (.protocol "PlaceOrder") (.ok (run 10)))) == "tested"
#guard status (sorryChecked "") none == "sorry"
#guard status (checkPointer two (.formula "PlaceOrder" "(AG (not (on Pay)))")) (some (sorryChecked "")) == "failing"
#guard (checkPointer two (.protocol "PlaceOrder")).standing == "proved"
#guard (sorryChecked "").standing == "sorry"

-- proof evidence, judged from proofs.json (selfhost.requirements.proofs)
def proofs : Json := Json.mkObj [
  ("Good", Json.mkObj [("exists", true), ("axioms", Json.arr #["propext"]), ("sorryFree", true)]),
  ("Bad", Json.mkObj [("exists", true), ("axioms", Json.arr #["sorryAx"]), ("sorryFree", false)]),
  ("Gone", Json.mkObj [("exists", false), ("axioms", Json.arr #[]), ("sorryFree", false)])]
#guard let c := proofChecked "Good" (some proofs); c.met && c.verdict == "proof" && c.standing == "proved"
#guard let c := proofChecked "Bad" (some proofs); c.failing && (c.reading.splitOn "rests on sorry").length > 1
#guard (proofChecked "Gone" (some proofs)).failing
#guard let c := proofChecked "Unlisted" (some proofs); c.usesSorry && !c.met && !c.failing
#guard (proofChecked "Good" none).usesSorry
-- pure evidence: a walk with no problem is proved and names its exceptions; a problem is failing
def purity : Lean.Json := Lean.Json.mkObj
  [("pure A.f", Lean.Json.mkObj [("exists", true), ("reached", (12 : Nat)), ("problems", Lean.Json.arr #[]), ("exceptions", Lean.Json.arr #["X: a cache"])]),
   ("pure A.g", Lean.Json.mkObj [("exists", true), ("reached", (3 : Nat)), ("problems", Lean.Json.arr #["A.h has IO in its type"]), ("exceptions", Lean.Json.arr #[])])]
#guard let c := pureChecked "A.f" (some purity); c.met && c.standing == "proved" && (c.reading.splitOn "X: a cache").length > 1
#guard let c := pureChecked "A.g" (some purity); c.failing && (c.reading.splitOn "has IO in its type").length > 1
#guard (pureChecked "A.k" (some purity)).usesSorry
-- readonly evidence reads its own lines
def ro : Lean.Json := Lean.Json.mkObj
  [("readonly A.f", Lean.Json.mkObj [("exists", true), ("reached", (9 : Nat)), ("problems", Lean.Json.arr #["reaches IO.FS.writeFile"]), ("exceptions", Lean.Json.arr #[])])]
#guard let c := pureChecked "A.f" (some ro) (kind := "readonly"); c.failing && (c.reading.splitOn "IO.FS.writeFile").length > 1
#guard (pureChecked "A.f" (some purity) (kind := "readonly")).usesSorry
#guard status (sorryChecked "") (some (proofChecked "Good" (some proofs))) == "proved"
#guard status (sorryChecked "") (some (proofChecked "Bad" (some proofs))) == "failing"
#guard match Text.readMaps "import LeanFM.Session.Syntax\nimplementation Go of Orders.Requirements {\n  \"pay\" => proof \"Orders.payProof\";\n}\n" with
  | .ok (_, a) => a.impls.toList.any fun d => d.entries == [("pay", .proof "Orders.payProof")]
  | .error _ => false

-- conjectures (selfhost.requirements.conjectures): argued from a named assumption, neither proved nor tested
def withAxiom : Json := Json.mkObj [
  ("Dlog", Json.mkObj [("exists", true), ("axioms", Json.arr #["propext", "Crypto.dlogHard"]), ("sorryFree", true)]),
  ("Native", Json.mkObj [("exists", true), ("axioms", Json.arr #["propext", "Lean.ofReduceBool"]), ("sorryFree", true)])]
-- a theorem resting on the project's own axiom stands conjectured, naming the axiom; native_decide's trust too
#guard let c := proofChecked "Dlog" (some withAxiom); !c.met && !c.failing && c.standing == "conjectured" && (c.reading.splitOn "Crypto.dlogHard").length > 1
#guard (proofChecked "Native" (some withAxiom)).standing == "conjectured"
#guard status (sorryChecked "") (some (proofChecked "Dlog" (some withAxiom))) == "conjectured"
-- a conjecture entry names its statement; it never hides a failing requirement, and is weaker than a run
#guard let c := conjectureChecked "discrete log is hard"; c.standing == "conjectured" && (c.reading.splitOn "discrete log is hard").length > 1
#guard status (sorryChecked "") (some (conjectureChecked "x")) == "conjectured"
#guard status (checkPointer two (.formula "PlaceOrder" "(AG (not (on Pay)))")) (some (conjectureChecked "x")) == "failing"
#guard standings == ["proved", "tested", "conjectured", "assumed", "sorry", "failing"]
#guard match Text.readMaps "import LeanFM.Session.Syntax\nimplementation Go of Orders.Requirements {\n  \"pay\" => conjecture \"HMAC-SHA256 cannot be forged without the key\";\n}\n" with
  | .ok (_, a) => a.impls.toList.any fun d => d.entries == [("pay", .conjecture "HMAC-SHA256 cannot be forged without the key")]
  | .error _ => false
-- an empty conjecture is refused where it is written
#guard match Text.readMaps "import LeanFM.Session.Syntax\nimplementation Go of Orders.Requirements {\n  \"pay\" => conjecture \"  \";\n}\n" with
  | .ok _ => false
  | .error e => (e.splitOn "a conjecture must say what it assumes").length > 1

-- short names: an identifier before the sentence, unique in the map
#guard match Text.readText (withMap "  Placed \"placed\" => PlaceOrder;\n  \"pay\" => PlaceOrder satisfies (AG (EF stop));\n") with
  | .ok (_, a) => a.reqShort.toList == [("Placed", "placed")] && (a.reqMap.getD #[]).size == 2
  | .error _ => false
#guard refused (withMap "  A \"x\" => sorry;\n  A \"y\" => sorry;\n") "the short name A is in the map twice"

-- a nested session is judged with the session around it (selfhost.requirements.standing)
def nest := "protocol Nest (A, B) {\n  i: Init from A to B;\n  sessions {\n    q: Q from A to B;\n    R from B to A cause q;\n  }\n}\n"
def nested : Json := Json.arr #[
  Json.mkObj [("id", "i1"), ("session", "s"), ("from", "A"), ("to", "B"), ("label", "Init")],
  Json.mkObj [("id", "q1"), ("session", "s-1"), ("from", "A"), ("to", "B"), ("label", "Q"), ("prev", Json.arr #["i1"])],
  Json.mkObj [("id", "r1"), ("session", "s-1"), ("from", "B"), ("to", "A"), ("label", "R"), ("cause", "q1")]]
#guard let c := checkConform nest (.formula "Nest" "(precedes (on Init) (on Q))") (.ok nested)
  c.met && c.verdict == "tested" && (c.reading.splitOn "1 run of the log").length > 1
-- signal requirements (selfhost.requirements.signal): an STL claim in check_signal's words, sorry until
-- samples answer it; tested when it holds over them, failing when it fails or they cannot be read
#guard (mapOf (withMap "  \"sla\" => signal (always (above total 15000));\n  \"busy\" => signal (throughout 8 (above total 25000)) from \"6.5\";\n")).toOption ==
  some [("sla", .signal "(always (above total 15000))" ""), ("busy", .signal "(throughout 8 (above total 25000))" "6.5")]
#guard refused (withMap "  \"sla\" => signal (always (sideways total 1));\n") "the signal claim does not read"
#guard refused (withMap "  \"sla\" => signal (always (above total 1)) from \"soon\";\n") "a time is a number"
#guard let c := checkPointer "" (.signal "(always (above total 15000))" ""); c.usesSorry && !c.met && !c.failing && c.standing == "sorry"
def curve : Json := (Json.parse "[{\"t\": 2.5, \"total\": 19000}, {\"t\": 6.5, \"total\": 27000}, {\"t\": 10.5, \"total\": 37000}]").toOption.getD Json.null
#guard let c := signalChecked "(always (above total 15000))" "" (.ok ("samples", curve)); c.met && c.standing == "tested" && status (checkPointer "" (.signal "" "")) (some c) == "tested"
#guard let c := signalChecked "(always (above total 20000))" "" (.ok ("samples", curve)); c.failing && c.standing == "failing"
#guard (signalChecked "(throughout 4 (above total 25000))" "6.5" (.ok ("samples", curve))).met
#guard (signalChecked "(throughout 4 (above total 25000))" "" (.ok ("samples", curve))).failing
#guard (signalChecked "(always (above total 1))" "" (.error "samples x: no such file inside the project root")).failing
-- a signal requirement is never proved: passing samples give tested
#guard status (checkPointer "" (.signal "(always (above total 1))" "")) (some (signalChecked "(always (above total 1))" "" (.ok ("samples", curve)))) != "proved"
-- an implementation answers it with samples
#guard match Text.readMaps "import LeanFM.Session.Syntax\nimplementation M of A.B {\n  \"sla\" => samples \"reports/curve.json\";\n}\n" with
  | .ok (_, a) => a.impls.toList.map (·.entries) == [[("sla", .samples "reports/curve.json")]]
  | .error _ => false
-- or with a reduce program over a log (selfhost.requirements.signal-reduced)
#guard match Text.readMaps "import LeanFM.Session.Syntax\nimplementation M of A.B {\n  \"sla\" => reduced \"spec/fit.reduce\" over \"logs/run.jsonl\";\n}\n" with
  | .ok (_, a) => a.impls.toList.map (·.entries) == [[("sla", .reduced "spec/fit.reduce" "logs/run.jsonl")]]
  | .error _ => false
#guard (Text.readMaps "import LeanFM.Session.Syntax\nimplementation M of A.B {\n  \"sla\" => reduced \"spec/fit.reduce\";\n}\n").toOption.isNone

/-! An entry may drop assumptions (selfhost.mcp.logic.assumptions): `allowing (crashed R) (lost M)`.
It is decided over the model with those steps added (selfhost.mcp.logic.assumptions-dropped); where
that model cannot be built, a default verdict carries only where it must: an all-existential part
proved, an all-universal part disproved; anything else is sorry with its CTL. -/

#guard (mapOf (withMap "  \"r\" => PlaceOrder satisfies (possibly (on Receipt)) allowing (crashed Bank) (lost Charge);\n")).toOption ==
  some [("r", .allowing "PlaceOrder" "(possibly (on Receipt))" ["(crashed Bank)", "(lost Charge)"] "")]
-- negative: a drop of no known kind is refused where it stands
#guard refused (withMap "  \"r\" => PlaceOrder satisfies (possibly (on Receipt)) allowing (sleeps Bank);\n") "write (crashed R) for a role R or (lost M)"
-- a drop is exactly one parenthesized pair; stray or nested parentheses are refused
#guard Text.Pointer.dropOf "(crashed Bank)" == some ("crashed", "Bank") && Text.Pointer.dropOf " (lost Charge) " == some ("lost", "Charge")
#guard Text.Pointer.dropOf "crashed Bank)" == none && Text.Pointer.dropOf "((crashed Bank))" == none &&
  Text.Pointer.dropOf "(crashed (Bank))" == none && Text.Pointer.dropOf "crashed Bank" == none
def allowing (φ : String) (drops : List String) : Checked := checkPointer (withMap "") (.allowing "PlaceOrder" φ drops "")
def has (s part : String) : Bool := (s.splitOn part).length > 1
-- a run that exists by default still exists when the bank may crash: proved, saying what it allows
#guard (allowing "(possibly (on Receipt))" ["(crashed Bank)"]).verdict == "proved"
#guard (allowing "(possibly (on Receipt))" ["(crashed Bank)"]).reading.startsWith "Assuming no message is lost; Bank may crash: "
-- a default counterexample to an every-run claim that is a finite prefix is still a run: disproved
#guard (allowing "(never (on Receipt))" ["(crashed Bank)"]).verdict == "disproved"
-- decided over the model with the crash steps: a declined payment never reaches Receipt
#guard (allowing "(inevitably (on Receipt))" ["(crashed Bank)"]).verdict == "disproved"
#guard (LeanFM.Logic.Formula.quantifiers true (.af (.after "A"))) == (true, true)
#guard (LeanFM.Logic.Formula.quantifiers true (.eg (.after "A"))) == (true, true)
#guard (LeanFM.Logic.Formula.quantifiers true (.ef (.after "A"))) == (true, false)
-- an every-run claim proved by default is disproved once the bank may crash, with the run that crashes
#guard let c := allowing "(always (implies (on Pay) (inevitably (or (on Receipt) (on PaymentDeclined)))))" ["(crashed Bank)"]
  c.verdict == "disproved" && c.failing && c.ctl.isSome && has c.reading "Charge -> crashed Bank (and stays there)"
-- naming the crash as an outcome is no plan: the bank may crash before the payment, and the client waits
#guard (allowing "(always (implies (on Pay) (inevitably (or (on Receipt) (on PaymentDeclined) (crashed Bank)))))" ["(crashed Bank)"]).verdict == "disproved"
-- a lost Charge leaves the client waiting: the guarantee is disproved by the run that loses it
#guard let c := allowing "(stronglyImplies (on Pay) (inevitably (or (on Receipt) (on PaymentDeclined))))" ["(lost Charge)"]
  c.verdict == "disproved" && has c.reading "Assuming no role crashes; Charge may be lost: " && has c.reading "Pay -> lost Charge"
#guard (allowing "(possibly (lost Charge))" ["(lost Charge)"]).verdict == "proved"
-- a cut is no clean end: stop never holds where the run was cut, and nothing follows a crash
#guard (allowing "(never (and (crashed Bank) stop))" ["(crashed Bank)"]).verdict == "proved"
#guard (allowing "(always (possibly stop))" ["(crashed Bank)"]).verdict == "disproved"
-- a crash stops one role: the bank sends nothing after it, the others go on, a Charge to it is lost
#guard (allowing "(always (implies (crashed Bank) (never (or (on Charged) (on Declined)))))" ["(crashed Bank)"]).verdict == "proved"
#guard (allowing "(possibly (and (crashed Bank) (possibly (on SoldOut))))" ["(crashed Bank)"]).verdict == "proved"
#guard has (allowing "(possibly (lost Charge))" ["(crashed Bank)"]).reading "crashed Bank -> lost Charge"
-- negative: a message to the crashed bank is never received
#guard (allowing "(never (and (crashed Bank) (possibly (on Charge))))" ["(crashed Bank)"]).verdict == "proved"
-- crashes compose: the bank and then the shop
#guard (allowing "(possibly (and (crashed Bank) (possibly (crashed Shop))))" ["(crashed Bank)", "(crashed Shop)"]).verdict == "proved"
-- a survivor's plan for the crash is its own branch: a timeout at the shop makes the guarantee hold
def planned := order.replace "      x: Declined from Bank to Shop cause c;\n      PaymentDeclined from Shop to Client cause x status 402;\n    }"
  "      x: Declined from Bank to Shop cause c;\n      PaymentDeclined from Shop to Client cause x status 402;\n    } or {\n      NoAnswer at Shop;\n      Unknown from Shop to Client cause p after 5000 ms;\n    }"
def answered := "(always (implies (on Pay) (inevitably (or (on Receipt) (on PaymentDeclined) (on Unknown)))))"
#guard planned != order
#guard (checkPointer planned (.allowing "PlaceOrder" answered ["(crashed Bank)"] "")).verdict == "proved"
-- negative: the plan covers the bank, not the shop: a shop crash still leaves the client waiting
#guard has (checkPointer planned (.allowing "PlaceOrder" answered ["(crashed Shop)"] "")).reading "crashed Shop (and stays there)"
-- negative: a crash step only where the role still takes part: after Receipt, the bank has nothing left
#guard (allowing "(never (and (on Receipt) (someNext (crashed Bank))))" ["(crashed Bank)"]).verdict == "proved"
-- negative: (crashed R) without the allowing that adds the step is refused, naming the allowing to write
#guard has (allowing "(possibly (crashed Bank))" ["(lost Charge)"]).reading "write allowing (crashed Bank)"
#guard has (checkPointer (withMap "") (.formula "PlaceOrder" "(possibly (crashed Bank))")).reading "write allowing (crashed Bank)"
-- negative: no role owns a crash, so the shop cannot use one to its ends
#guard (allowing "(can (Shop) (eventually (crashed Bank)))" ["(crashed Bank)"]).verdict == "disproved"
-- and the shop and the bank together cannot make sure of a receipt once the bank may crash
#guard (allowing "(can (Shop Bank) (eventually (on Receipt)))" ["(crashed Bank)"]).verdict == "disproved"
#guard (checkPointer (withMap "") (.formula "PlaceOrder" "(can (Shop Bank) (eventually (on Receipt)))")).verdict == "proved"
-- a loss stalls only its own thread: after Answer is lost the parallel block can never finish, yet
-- the other branch still runs, and a join 1 of finishes on its other branch
def both := "protocol Both (A, B, C) {\n  parallel {\n    q: Ask from A to B;\n    Answer from B to A cause q;\n  } and {\n    r: Ask2 from A to C;\n    Answer2 from C to A cause r;\n  }\n}"
def either := "protocol Either (A, B, C) {\n  join 1 of {\n    q: Ask from A to B;\n    Answer from B to A cause q;\n  } and {\n    r: Ask2 from A to C;\n    Answer2 from C to A cause r;\n  }\n  Done from A to B;\n}"
#guard (checkPointer both (.allowing "Both" "(always (possibly stop))" ["(lost Answer)"] "")).verdict == "disproved"
#guard (checkPointer both (.allowing "Both" "(possibly (on Answer2))" ["(lost Answer)"] "")).verdict == "proved"
#guard (checkPointer both (.allowing "Both" "(possibly (and (lost Answer) (possibly (on Answer2))))" ["(lost Answer)"] "")).verdict == "proved"
#guard (checkPointer both (.allowing "Both" "(never (and (lost Answer) (possibly (on Answer))))" ["(lost Answer)"] "")).verdict == "proved"
#guard (checkPointer either (.allowing "Either" "(inevitably (on Done))" ["(lost Answer)"] "")).verdict == "proved"
#guard (checkPointer either (.allowing "Either" "(inevitably (on Done))" ["(lost Answer)", "(lost Answer2)"] "")).verdict == "disproved"
-- negative: a loss inside a join is seen by a formula about the messages around the join, which a
-- thread's own machine (the join as one step) would hide: with both answers lost, Done never comes
def eitherWrapped := "protocol Wrapped (A, B, C) {\n  s: Start from C to A;\n  join 1 of {\n    q: Ask from A to B;\n    Answer from B to A cause q;\n  } and {\n    r: Ask2 from A to C;\n    Answer2 from C to A cause r;\n  }\n  Done from A to C cause s;\n}"
#guard (checkPointer eitherWrapped (.allowing "Wrapped" "(stronglyImplies (on Start) (inevitably (on Done)))" ["(lost Answer)", "(lost Answer2)"] "")).verdict == "disproved"
#guard (checkPointer eitherWrapped (.allowing "Wrapped" "(stronglyImplies (on Start) (inevitably (on Done)))" ["(lost Answer)"] "")).verdict == "proved"
-- one message by its own name: losing q alone leaves the other branch, losing every Ask does not
#guard (checkPointer eitherWrapped (.allowing "Wrapped" "(stronglyImplies (on Start) (inevitably (on Done)))" ["(lost q)", "(lost r)"] "")).verdict == "disproved"
#guard (checkPointer eitherWrapped (.allowing "Wrapped" "(stronglyImplies (on Start) (inevitably (on Done)))" ["(lost q)"] "")).verdict == "proved"
#guard (checkPointer eitherWrapped (.allowing "Wrapped" "(possibly (lost Ask))" ["(lost q)"] "")).verdict == "proved"
#guard has (checkPointer eitherWrapped (.allowing "Wrapped" "(possibly stop)" ["(lost z9)"] "")).reading "has no message z9"
-- a Kubernetes-style app: Web and Db heartbeat to SupA, and two supervisors keep each other alive; a
-- watcher's timeout branch is its plan, and a formula one thread owns is decided on that thread's machine
-- the file with its requirement list, and its protocol alone (the text before the list)
def supervisedFile := include_str "../../examples/sessions/Supervised.leanfm"
def supervised := (supervisedFile.splitOn "\nrequirements {").head!
def sup (φ : String) (ds : List String) : Checked := checkPointer supervised (.allowing "Supervised" φ ds "")
#guard (sup "(always (implies (crashed Web) (inevitably (or (on RestartWeb) (lost StopWeb)))))" ["(crashed Web)"]).verdict == "proved"
#guard (sup "(always (implies (crashed SupA) (possibly (on RestartA))))" ["(crashed SupA)"]).verdict == "proved"
-- negative: while SupA is down nobody restarts Web; the counterexample is the crash itself
#guard let c := sup "(always (implies (crashed SupA) (possibly (on RestartWeb))))" ["(crashed SupA)"]
  c.verdict == "disproved" && has c.reading "counterexample: crashed SupA"
#guard (sup "(always (implies (crashed Web) (never (on WebAlive))))" ["(crashed Web)"]).verdict == "proved"
-- an assumption adds back a weaker one: one supervisor is always up (selfhost.mcp.logic.assumptions-dropped)
def bothSup : List String := ["(crashed SupA)", "(crashed SupB)"]
def oneUp := "(never (and (down SupA) (down SupB)))"
def restartsA := "(always (implies (crashed SupA) (possibly (on RestartA))))"
-- without it SupB may be down too, and nobody restarts SupA
#guard (sup restartsA bothSup).verdict == "disproved"
#guard let c := checkPointer supervised (.allowing "Supervised" restartsA bothSup oneUp)
  c.verdict == "proved" && c.reading.startsWith "Assuming no message is lost; SupA may crash and SupB may crash; on every path, never (SupA is down and SupB is down): "
#guard (checkPointer supervised (.allowing "Supervised" "(possibly (and (down SupA) (down SupB)))" bothSup oneUp)).verdict == "disproved"
#guard (sup "(possibly (and (down SupA) (down SupB)))" bothSup).verdict == "proved"
-- (down R) holds after the crash step too, where (crashed R) holds only on it
#guard (sup "(always (implies (crashed Web) (allNext (down Web))))" ["(crashed Web)"]).verdict == "proved"
-- negative: an assumption is an always or never over down atoms of roles the entry lets crash
#guard has (checkPointer supervised (.allowing "Supervised" restartsA bothSup "(possibly (down SupA))")).reading "an assumption is an always or a never"
#guard has (checkPointer supervised (.allowing "Supervised" restartsA bothSup "(never (on RestartA))")).reading "reads only down atoms"
#guard has (checkPointer supervised (.allowing "Supervised" restartsA ["(crashed SupA)"] oneUp)).reading "(down SupB) names a role the entry does not let crash"
-- an assumption can be an entry of the list: every Supervised satisfies entry is checked under it
-- the list ending examples/sessions/Supervised.leanfm, which the book prints as an excerpt
def supEntries := "requirements {\n  \"One supervisor is always up\" => Supervised allows (crashed SupA) (crashed SupB)
    assuming (never (and (down SupA) (down SupB)));
  \"SupB restarts SupA\" => Supervised satisfies
    (always (implies (crashed SupA) (possibly (on RestartA))));
}
"
def supList := supervised ++ "\n" ++ supEntries
#guard supList == supervisedFile
#guard (mapOf supList).toOption.map (·.map (·.2)) == some [.allows "Supervised" bothSup oneUp, .formula "Supervised" restartsA]
#guard let c := checkPointer supList (.allows "Supervised" bothSup oneUp)
  c.verdict == "assumed" && c.standing == "assumed" && !c.met && !c.failing && !c.usesSorry && has c.reading "never (SupA is down and SupB is down)"
#guard let c := checkPointer supList (.formula "Supervised" restartsA)
  c.verdict == "proved" && has c.reading "SupA may crash and SupB may crash"
-- negative: the same formula in a list with no assumption names a crash its model never takes
#guard has (checkPointer supervised (.formula "Supervised" restartsA)).reading "write allowing (crashed SupA)"
-- negative: an allows entry naming a role the protocol lacks is refused where it is checked
#guard has (checkPointer supList (.allows "Supervised" ["(crashed Cache)"] "")).reading "Cache is not a role of Supervised"

-- the heartbeat races the watcher's deadline, and session_check says so: an alive but slow sender looks down
#guard match LeanFM.SessionTools.check (Json.mkObj [("lean", Json.str supervised)]) with
  | .ok j => has (j.getObjValD "issues").compress "no single role decides a choice, so it is a race: Web starts WebAlive; SupA starts WebSilent or StopWeb"
  | .error _ => false

-- session_ctl takes the same drops as an argument, so a crash can be asked about without an entry
def ctlAllowing (φ : String) (ds : List String) (t : String := order) : Except String Json :=
  LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str t), ("formula", Json.str φ), ("allowing", Json.arr (ds.map Json.str).toArray)])
def verdictOf (r : Except String Json) : String := match r with | .ok j => (j.getObjValAs? String "verdict").toOption.getD "" | .error e => e
#guard verdictOf (ctlAllowing "(always (implies (on Pay) (inevitably (or (on Receipt) (on PaymentDeclined)))))" ["(crashed Bank)"]) == "disproved"
#guard match ctlAllowing "(possibly (lost Charge))" ["(lost Charge)"] with
  | .ok j => (j.getObjValAs? String "reading").toOption.getD "" |>.startsWith "Assuming no role crashes; Charge may be lost: " | .error _ => false
-- negative: the same refusals as an entry's; a loss across threads is decided, not refused
#guard has (verdictOf (ctlAllowing "(possibly stop)" ["(crashed Auditor)"])) "Auditor is not a role of PlaceOrder"
#guard has (verdictOf (ctlAllowing "(possibly stop)" ["(sleeps Bank)"])) "write (crashed R)"
#guard verdictOf (ctlAllowing "(possibly (on Answer2))" ["(lost Answer)"] both) == "proved"
#guard has (verdictOf (ctlAllowing "(possibly stop)" [])) "at least one drop"
-- session_ctl takes the same assumption: with it, both supervisors are never down together
def ctlAssuming (φ ψ : String) : Except String Json :=
  LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str supervised), ("formula", Json.str φ),
    ("allowing", Json.arr #["(crashed SupA)", "(crashed SupB)"]), ("assuming", Json.str ψ)])
#guard verdictOf (ctlAssuming "(possibly (and (down SupA) (down SupB)))" "") == "proved"
#guard verdictOf (ctlAssuming "(possibly (and (down SupA) (down SupB)))" oneUp) == "disproved"
-- negative: an assumption that is not an always or never over down atoms is refused
#guard has (verdictOf (ctlAssuming "(possibly stop)" "(possibly (down SupA))")) "an always or a never over down atoms"
-- a crash in that protocol is decided over the interleavings, every thread cut
#guard (checkPointer both (.allowing "Both" "(possibly (crashed C))" ["(crashed C)"] "")).verdict == "proved"
-- negative: a drop must name a role or message of the protocol
#guard has (allowing "(possibly (on Receipt))" ["(crashed Auditor)"]).reading "Auditor is not a role of PlaceOrder"
#guard (allowing "(possibly (on Receipt))" ["(lost Refund)"]).failing
-- the quantifiers counted under their polarity
#guard (LeanFM.Logic.Formula.quantifiers true (.ag (.ef .terminal))) == (true, true)
#guard (LeanFM.Logic.Formula.quantifiers true (.not (.ag (.after "A")))) == (true, false)

-- fairness (selfhost.logic.fairness): a seat plan that may change forever never finishes by default;
-- strong fairness of StartGame finishes it, weak fairness does not (StartGame is not possible while
-- the server answers), fairness of the wrong step does not, and no fairness makes an impossible goal
def lobby := "protocol Lobby (P, S) {\n  loop Plan {\n    choice {\n      SetSeatPlan from P to S;\n      SeatPlanSet from S to P;\n      continue Plan;\n    } or {\n      StartGame from P to S;\n      Finished from S to P;\n    }\n  }\n}"
#guard verdictOf (ctlAllowing "(inevitably (on Finished))" [] lobby) == "allowing names at least one drop: (crashed R) or (lost M)"
def ctlLobby (φ : String) : String :=
  verdictOf (LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str lobby), ("formula", Json.str φ)]))
#guard ctlLobby "(inevitably (on Finished))" == "disproved"
#guard ctlLobby "(stronglyFairly (StartGame) (inevitably (on Finished)))" == "proved"
#guard ctlLobby "(stronglyFairly (StartGame) (always (implies (on SetSeatPlan) (inevitably (on Finished)))))" == "proved"
#guard ctlLobby "(fairly (StartGame) (inevitably (on Finished)))" == "disproved"
#guard ctlLobby "(stronglyFairly (SetSeatPlan) (inevitably (on Finished)))" == "disproved"
#guard ctlLobby "(stronglyFairly (StartGame) (someAlways (not (on Finished))))" == "disproved"
#guard ctlLobby "(stronglyFairly (StartGame) (possibly (on SetSeatPlan)))" == "proved"
-- a counterexample under fairness is a fair lasso: with SetSeatPlan fair, the plan changes forever,
-- SetSeatPlan taken on the loop; fairly is refused inside a formula or over a message never taken
#guard match LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str lobby), ("formula", Json.str "(stronglyFairly (SetSeatPlan) (inevitably (on Finished)))")]) with
  | .ok j => let ev := (j.getObjValD "evidence").compress
      has ev "a fair path" && has ev "loopsBackTo" && has ev "SetSeatPlan" && !has ev "Finished" &&
      has ((j.getObjValAs? String "reading").toOption.getD "") "strong fairness of SetSeatPlan"
  | .error _ => false
#guard match LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str lobby), ("formula", Json.str "(always (fairly (StartGame) (inevitably (on Finished))))")]) with
  | .ok j => ctlLobby "(always (fairly (StartGame) (inevitably (on Finished))))" != "proved" && has ((j.getObjValD "evidence").compress) "around the whole formula"
  | .error e => has e "around the whole formula"
#guard match LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str lobby), ("formula", Json.str "(fairly (Ghost) (inevitably (on Finished)))")]) with
  | .ok j => has ((j.getObjValD "evidence").compress) "no step of this model takes"
  | .error e => has e "no step of this model takes" || has e "Ghost"

-- refines (selfhost.session.refines): a write handler that logs before answering refines request
-- and reply, its log steps hidden; one that answers early does not, unless the early answer is the reply
def kvAbs := "protocol Kv (C, S) {\n  loop Serve {\n    choice {\n      Put from C to S;\n      PutOk from S to C;\n      continue Serve;\n    } or {\n      Bye from C to S;\n    }\n  }\n}"
def kvLog := "protocol KvLog (C, S, L) {\n  loop Serve {\n    choice {\n      Put from C to S;\n      Append from S to L;\n      Appended from L to S;\n      PutOk from S to C;\n      continue Serve;\n    } or {\n      Bye from C to S;\n    }\n  }\n}"
def kvEarly := "protocol KvEarly (C, S, L) {\n  loop Serve {\n    choice {\n      Put from C to S;\n      Ack from S to C;\n      Append from S to L;\n      Appended from L to S;\n      continue Serve;\n    } or {\n      Bye from C to S;\n    }\n  }\n}"
def refines (c : String) (extra : List (String × Json) := []) : Except String Json :=
  LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str c), ("refines", Json.mkObj ([("lean", Json.str kvAbs)] ++ extra))])
def refVerdict (r : Except String Json) : String := match r with
  | .ok j => (j.getObjValAs? String "verdict").toOption.getD "" | .error e => e
#guard refVerdict (refines kvLog) == "refines"
#guard refVerdict (refines kvAbs) == "refines"
#guard match refines kvEarly with
  | .ok j => (j.getObjValAs? String "verdict").toOption == some "does not refine" &&
      (j.getObjValAs? String "step").toOption == some "Put" &&
      has ((j.getObjValAs? String "reading").toOption.getD "") "Ack (hidden)"
  | .error _ => false
#guard refVerdict (refines kvEarly [("rename", Json.mkObj [("Ack", Json.str "PutOk")])]) == "refines"
#guard refVerdict (refines kvEarly [("rename", Json.mkObj [("Ack", Json.str "Nope")])]) == "rename maps to Nope, which is no message of Kv"

end LeanFM.Session.RequirementMapsTests

-- the two block words stay identifiers in a module that imports the library, so a project's own
-- Project.Requirements.requirements and Project.Implementation.implementation still elaborate
namespace Project.Requirements
def requirements : Nat := 1
end Project.Requirements
namespace Project.Implementation
def implementation : Nat := 2
end Project.Implementation
#guard Project.Requirements.requirements + Project.Implementation.implementation == 3

