import LeanFM.Reduce

/-! Tests for selfhost.mcp.logic.reduce (decision logic-reduce) and the reduce.* hazards of
LeanFM/LLMGenerated/Hazards.lean: exact answers over a run, charts with their data, and every bound
named when it is hit. -/
namespace LeanFM.ReduceTests
open Lean LeanFM.Reduce

def ev (id label : String) (t : Nat) (body : List (String × Json)) (cause : Option String := none) : Json :=
  Json.mkObj ([("id", Json.str id), ("label", Json.str label), ("t", toJson t), ("body", Json.mkObj body)] ++
    (cause.map fun c => [("cause", Json.str c)]).getD [])

/-- A shop's run: three orders, two paid, one refunded. -/
def shop : Json := Json.arr #[
  ev "o1" "Order" 0 [("item", "tea")], ev "p1" "Pay" 1 [("amount", (10 : Nat))] (some "o1"),
  ev "r1" "Receipt" 2 [("amount", (10 : Nat))] (some "p1"),
  ev "o2" "Order" 3 [("item", "cake")], ev "p2" "Pay" 4 [("amount", (25 : Nat))] (some "o2"),
  ev "r2" "Receipt" 5 [("amount", (25 : Nat))] (some "p2"), ev "f2" "Refund" 6 [("amount", (25 : Nat))] (some "p2"),
  ev "o3" "Order" 7 [("item", "tea")]]

def ask (program : String) (extra : List (String × Json) := []) : Except String Json :=
  check (Json.mkObj ([("program", Json.str program), ("events", shop)] ++ extra))

def outputs (program : String) : List Json :=
  match ask program with
  | .ok j => ((j.getObjValD "outputs").getArr?).toOption.getD #[] |>.toList.map (·.getObjValD "value")
  | .error _ => []

def exact (j : Json) : String := (j.getObjValAs? String "exact").toOption.getD "?"
def refused (program : String) (part : String) (extra : List (String × Json) := []) : Bool :=
  match ask program extra with
  | .error e => (e.splitOn part).length > 1
  | .ok _ => false

-- defines name values and functions; reducers give exact rationals
def money := "(define (amount e) (field e \"amount\"))\n(define revenue (sum (map amount (events \"Pay\"))))\n(define refunds (sum (map amount (events \"Refund\"))))\nrevenue\n(- revenue refunds)\n(/ (count (events \"Refund\")) (count (events \"Order\")))"
#guard (outputs money).map exact == ["35", "10", "1/3"]
-- the book's example, as printed (book/examples/shop.reduce)
def bookExample := include_str "../book/examples/shop.reduce"
#guard ((outputs bookExample).take 2).map exact == ["10", "1/3"]
#guard match (outputs bookExample).drop 2 with
  | [c] => c.getObjValD "kind" == "pie" && ((c.getObjValD "data").getArr?.toOption.map (·.size)) == some 2 | _ => false
-- fold, filter, countBy, sumBy
#guard (outputs "(fold (lambda (acc e) (+ acc 1)) 0 (filter (lambda (e) (= (label e) \"Order\")) (events)))").map exact == ["3"]
#guard (outputs "(countBy (lambda (e) (field e \"item\")) (events \"Order\"))").map (·.compress) ==
  ["[[\"tea\",{\"exact\":\"2\",\"value\":2}],[\"cake\",{\"exact\":\"1\",\"value\":1}]]"]
#guard (outputs "(sumBy label (lambda (e) (field e \"amount\")) (filter (lambda (e) (has? e \"amount\")) (events)))").map (·.compress) ==
  ["[[\"Pay\",{\"exact\":\"35\",\"value\":35}],[\"Receipt\",{\"exact\":\"35\",\"value\":35}],[\"Refund\",{\"exact\":\"25\",\"value\":25}]]"]
-- an event's time, label and the event it answers: every receipt equals its payment
#guard outputs "(map (lambda (r) (= (field r \"amount\") (field (cause r) \"amount\"))) (events \"Receipt\"))" ==
  [Json.arr #[Json.bool true, Json.bool true]]
#guard (outputs "(map time (events \"Pay\"))").map (·.compress) == ["[{\"exact\":\"1\",\"value\":1},{\"exact\":\"4\",\"value\":4}]"]
#guard (outputs "(+ 0.25 1/20)").map exact == ["3/10"]
-- charts carry their data, and draw with escaped titles
#guard match ask "(pie \"<outcomes>\" \"events\" (countBy label (events)))" [("theme", "dark")] with
  | .ok j => let o := ((j.getObjValD "outputs").getArr?.toOption.getD #[])[0]!
    let svg := (o.getObjValAs? String "svg").toOption.getD ""
    (o.getObjValD "value").getObjValD "kind" == "pie" && (svg.splitOn "&lt;outcomes&gt;").length > 1 && (svg.splitOn "<outcomes>").length == 1 &&
      (((o.getObjValD "value").getObjValD "data").getArr?.toOption.getD #[]).size == 4
  | .error _ => false
#guard match ask "(xy \"revenue\" \"s\" \"$\" (map (lambda (e) (list (time e) (field e \"amount\"))) (events \"Pay\")))" [("theme", "light")] with
  | .ok j => let o := ((j.getObjValD "outputs").getArr?.toOption.getD #[])[0]!
    ((o.getObjValAs? String "svg").toOption.getD "").startsWith "<svg" && (((o.getObjValD "value").getObjValD "data").getArr?.toOption.getD #[]).size == 2
  | .error _ => false
#guard match outputs "(histogram \"amounts\" \"$\" 10 (map (lambda (e) (field e \"amount\")) (events \"Pay\")))" with
  | [c] => ((c.getObjValD "data").getArr?.toOption.getD #[]).size == 2 | _ => false
-- division by zero is refused; zero? finds an exact zero
#guard refused "(/ 1 0)" "divides by zero"
#guard outputs "(zero? (- 1/3 1/3))" == [Json.bool true]
-- names outside the list are refused before anything runs
#guard refused "(readFile \"/etc/passwd\")" "readFile is not a primitive"
#guard refused "(eval \"(+ 1 2)\")" "eval is not a primitive"
-- a let binding that is not (name expr) is checked as a form, so its names are checked too
#guard refused "(let ((readFile)) 1)" "readFile is not a primitive"
#guard refused "(lambda (x) (system x))" "system is not a primitive"
#guard refused "(define (sum xs) 0)\n1" "is a primitive and cannot be redefined"
-- the bounds, each named
-- a loop that stays shallow but never ends runs into the tick budget; a deep one into the depth bound
#guard refused "(define (twice n) (if (zero? n) 0 (+ (twice (- n 1)) (twice (- n 1)))))\n(twice 40)" "tick budget"
#guard refused "(define (loop n) (loop n))\n(loop 1)" "more than 10000 deep"
#guard refused "(define (deep n) (if (zero? n) 0 (+ 1 (deep (- n 1)))))\n(deep 20000)" "more than 10000 deep"
#guard (outputs "(define (deep n) (if (zero? n) 0 (+ 1 (deep (- n 1)))))\n(deep 1000)").map exact == ["1000"]
#guard refused "(define (sq x n) (if (zero? n) x (sq (* x x) (- n 1))))\n(sq 2 13)" "over 4096 bits"
#guard refused "1" "over reduceEvents 3" [("limits", Json.mkObj [("reduceEvents", (3 : Nat))])]
#guard match check (Json.mkObj [("program", "(xy \"n\" \"i\" \"i\" (map (lambda (i) (list i i)) (rng 3000)))\n(define (rng n) (if (zero? n) (list) (cons n (rng (- n 1)))))"), ("events", Json.arr #[])]) with
  | .ok j => let v := ((j.getObjValD "outputs").getArr?.toOption.getD #[])[0]!.getObjValD "value"
    (v.getObjValD "data").getArr?.toOption.map (·.size) == some 2000 && v.getObjValD "cut" == toJson (1000 : Nat)
  | .error _ => false
-- the operator's budget applies; the answer reports ticks
#guard match check (Json.mkObj [("program", "(+ 1 2)"), ("events", shop)]) 4 with
  | .ok j => j.getObjValD "ticks" == toJson (4 : Nat) | .error _ => false
#guard (check (Json.mkObj [("program", "(+ 1 (+ 2 3))"), ("events", shop)]) 3).toOption.isNone
#guard [Drawing.Chart.fmt 28.571428, Drawing.Chart.fmt 50, Drawing.Chart.fmt 0.5, Drawing.Chart.fmt 1240] == ["28.57", "50", "0.5", "1240"]
#guard parseTicks (some "abc") |>.toOption |>.isNone
#guard match parseTicks none with | .ok n => n == defaultTicks | .error _ => false
#guard match parseTicks (some "5000") with | .ok n => n == 5000 | .error _ => false

-- scatter, stacked and gantt (selfhost.mcp.logic.reduce); caused? and session
#guard (outputs "(map caused? (events \"Order\"))") == [Json.arr #[Json.bool false, Json.bool false, Json.bool false]]
#guard (outputs "(caused? (first (events \"Pay\")))") == [Json.bool true]
#guard (outputs "(session (first (events)))") == [Json.str ""]
#guard match outputs "(scatter \"s\" \"x\" \"y\" (list (list 1 2) (list 3 4)))" with
  | [c] => c.getObjValD "kind" == "scatter" && ((c.getObjValD "data").getArr?.toOption.map (·.size)) == some 2 | _ => false
#guard match ask "(scatter \"s\" \"x\" \"y\" (list (list 1 2) (list 3 4)))" [("theme", "light")] with
  | .ok j => ((((((j.getObjValD "outputs").getArr?.toOption.getD #[])[0]!).getObjValAs? String "svg").toOption.getD "").splitOn "<circle").length == 3
  | .error _ => false
#guard match outputs "(stacked \"t\" \"x\" \"y\" (list (list \"a\" (list (list 0 1) (list 1 2))) (list \"b\" (list (list 0 3) (list 1 4)))))" with
  | [c] => c.getObjValD "kind" == "stacked" && ((c.getObjValD "series").getArr?.toOption.map (·.size)) == some 2 | _ => false
#guard refused "(stacked \"t\" \"x\" \"y\" (list (list \"a\" (list (list 0 1))) (list \"b\" (list (list 5 3)))))" "series b does not have the same x values"
#guard match outputs "(gantt \"g\" \"s\" (map (lambda (e) (list (label (cause e)) (label e) (time (cause e)) (time e))) (filter caused? (events))))" with
  | [c] => c.getObjValD "kind" == "gantt" && ((c.getObjValD "data").getArr?.toOption.map (·.size)) == some 5 | _ => false
#guard refused "(gantt \"g\" \"s\" (list (list \"a\" \"late\" 5 2)))" "bar late ends (2) before it starts (5)"
-- the gallery's program draws every chart kind over LeanFM's own recorded run (book/examples/gallery.reduce)
def galleryProgram := include_str "../book/examples/gallery.reduce"
def galleryRun : Json := Json.arr ((((include_str "../book/examples/leanfm-mcp-run.jsonl").splitOn "\n").filter (!·.isEmpty)).filterMap
  (fun l => (Json.parse l).toOption)).toArray
#guard match check (Json.mkObj [("program", Json.str galleryProgram), ("events", galleryRun)]) with
  | .ok j => (((j.getObjValD "outputs").getArr?.toOption.getD #[]).toList.map fun o => ((o.getObjValD "value").getObjValAs? String "kind").toOption.getD "")
      == ["pie", "xy", "histogram", "scatter", "stacked", "gantt"]
  | .error _ => false

-- a new name never takes one a program in this repository defines (selfhost.mcp.logic.usl): each
-- .reduce file passes the name check, whatever its run would answer
def namesKept (program : String) : Bool :=
  match check (Json.mkObj [("program", Json.str program), ("events", Json.arr #[])]) with
  | .error e => (e.splitOn "is a primitive and cannot be redefined").length == 1 && (e.splitOn "is not a primitive, a define").length == 1
  | .ok _ => true
#guard [include_str "../book/examples/gallery.reduce", include_str "../book/examples/shop.reduce",
  include_str "../book/examples/usl.reduce", include_str "../projects/IslandUploads/spec/latency.reduce",
  include_str "../projects/IslandUploads/spec/throughput.reduce"].all namesKept
#guard !namesKept "(define (inFlight e) 1)"

-- throughput by load (selfhost.mcp.logic.usl, decision logic-usl): overlapping calls, each answer
-- the load its call started at; c4 starts after three calls ended
def calls : Json := Json.arr #[
  ev "c1" "Get" 0 [], ev "c2" "Get" 2 [], ev "c3" "Get" 3 [], ev "a3" "Got" 4 [] (some "c3"),
  ev "a2" "Got" 5 [] (some "c2"), ev "a1" "Got" 10 [] (some "c1"), ev "c4" "Get" 20 [], ev "a4" "Got" 21 [] (some "c4")]
def onCalls (program : String) : List Json :=
  match check (Json.mkObj [("program", Json.str program), ("events", calls)]) with
  | .ok j => ((j.getObjValD "outputs").getArr?).toOption.getD #[] |>.toList.map (·.getObjValD "value")
  | .error _ => []
#guard (onCalls "(map inFlight (events \"Got\"))").map (fun j => (j.getArr?.toOption.getD #[]).toList.map exact) == [["3", "2", "1", "1"]]
#guard (onCalls "(map inFlight (events \"Get\"))").map (fun j => (j.getArr?.toOption.getD #[]).toList.map exact) == [["1", "2", "3", "1"]]
-- points on an exact curve (λ 10, σ 1/10, κ 1/100) give it back; its peak, 9 and 10 tied, is 9
def onCurve := "(define (x n) (/ (* 10 n) (+ 1 (/ (- n 1) 10) (/ (* n (- n 1)) 100)))) (define pts (map (lambda (n) (list n (x n))) (list 1 2 4 8 16)))"
#guard match outputs (onCurve ++ " (uslFit pts)") with
  | [f] => match f.getArr?.toOption.map Array.toList with
    | some [l, sg, k, peak] => exact l == "10" && exact sg == "1/10" && exact k == "1/100" && exact peak == "9"
    | _ => false
  | _ => false
#guard (outputs (onCurve ++ " (uslAt (uslFit pts) 3)")).map exact == ["500/21"]
-- no crosstalk: κ 0 and no peak
#guard match outputs "(uslFit (list (list 1 10) (list 2 (/ 50 3)) (list 4 (/ 200 8))))" with
  | [f] => match f.getArr?.toOption.map Array.toList with
    | some [_, sg, k, peak] => exact sg == "1/5" && exact k == "0" && peak == Json.bool false
    | _ => false
  | _ => false
-- the best unconstrained κ is negative (-1/5): κ 0 and σ the fit along it
#guard match outputs "(uslFit (list (list 1 10) (list 2 (/ 40 3)) (list 3 (/ 75 4))))" with
  | [f] => match f.getArr?.toOption.map Array.toList with
    | some [_, sg, k, _] => exact sg == "17/50" && exact k == "0"
    | _ => false
  | _ => false
#guard refused "(uslFit (list (list 2 10) (list 3 12)))" "needs a point at load 1"
#guard refused "(uslFit (list (list 1 10) (list 3 12) (list 3 11)))" "two different loads above 1"
#guard refused "(uslFit (list (list 1 10) (list 0 12) (list 3 11)))" "a load must be at least 1"
#guard refused "(uslFit (list (list 1 10) (list 2 0) (list 3 11)))" "a throughput must be above 0"
-- the chart: the points, the fitted curve to twice the peak, the peak marked in its SVG
#guard match outputs (onCurve ++ " (usl \"t\" \"calls\" \"per s\" pts)") with
  | [c] => c.getObjValD "kind" == "usl" && ((c.getObjValD "data").getArr?.toOption.map (·.size)) == some 5 &&
      ((c.getObjValD "curve").getArr?.toOption.map (·.size)) == some 18 && c.getObjValD "peak" == toJson (9 : Nat)
  | _ => false
#guard match ask (onCurve ++ " (usl \"t\" \"calls\" \"per s\" pts)") [("theme", "dark")] with
  | .ok j => let svg := ((((j.getObjValD "outputs").getArr?.toOption.getD #[])[0]!).getObjValAs? String "svg").toOption.getD ""
      (svg.splitOn "<circle").length == 6 && (svg.splitOn "peak 9").length == 2 && (svg.splitOn "<polyline").length == 2
  | .error _ => false

-- a peak past the highest measured load is said to be beyond the data, in the data and the drawing
#guard match outputs (onCurve ++ " (usl \"t\" \"n\" \"x\" pts)") with
  | [c] => c.getObjValD "peakBeyondData" == Json.bool false | _ => false
#guard match ask "(define (x n) (/ (* 10 n) (+ 1 (/ (- n 1) 10) (/ (* n (- n 1)) 100)))) (usl \"t\" \"n\" \"x\" (map (lambda (n) (list n (x n))) (list 1 2 3)))" [("theme", "light")] with
  | .ok j => let o := ((j.getObjValD "outputs").getArr?.toOption.getD #[])[0]!
      (o.getObjValD "value").getObjValD "peakBeyondData" == Json.bool true &&
      (((o.getObjValAs? String "svg").toOption.getD "").splitOn "peak 9 (beyond the data)").length == 2
  | .error _ => false

-- event lines write integers as decimal strings: read as numbers; other strings stay text
#guard decimalInt? "1048576" == some 1048576 && decimalInt? "-3" == some (-3) && decimalInt? "007" == none &&
  decimalInt? "1e3" == none && decimalInt? "u1" == none && decimalInt? "" == none
#guard match check (Json.mkObj [("program", "(+ (field (first (events)) \"bytes\") 1)"), ("log",
    "{\"type\":\"leanFM\",\"id\":\"a\",\"ts\":\"1\",\"label\":\"Part\",\"fields\":{\"bytes\":\"41\"}}")]) with
  | .ok j => (((j.getObjValD "outputs").getArr?.toOption.getD #[]).toList.map fun o => (o.getObjValD "value").getObjValAs? String "exact" |>.toOption.getD "") == ["42"]
  | .error _ => false

-- the tool's description lists every name and every chart form (selfhost.mcp.logic.reduce): a chart
-- primitive is a primitive with a form, and every primitive is named
#guard chartForms.all fun (n, _) => primitives.contains n
#guard ["pie", "xy", "histogram", "scatter", "stacked", "gantt", "usl"].all fun n => chartForms.any (·.1 == n)
#guard primitives.all fun n => (description.splitOn (" " ++ n ++ " ")).length > 1 || (description.splitOn ("(" ++ n ++ " ")).length > 1

/-! A program's last output as samples (selfhost.requirements.signal-reduced): pairs with a t, numbers
written plainly, a label kept; anything else refused naming the first bad sample. -/
def shopRaw : Array Json := shop.getArr?.toOption.getD #[]
def samplesFrom (program : String) : Except String (Nat × Json) := reducedSamples program shopRaw
#guard match samplesFrom "(map (lambda (e) (list (list \"t\" (time e)) (list \"amount\" (field e \"amount\")) (list \"label\" (label e)))) (events \"Pay\"))" with
  | .ok (2, s) => s.compress == "[{\"amount\":10,\"label\":\"Pay\",\"t\":1},{\"amount\":25,\"label\":\"Pay\",\"t\":4}]"
  | _ => false
-- only the last output is the samples
#guard match samplesFrom "(count (events))\n(list (list (list \"t\" 1) (list \"x\" (/ 1 3))))" with
  | .ok (1, s) => s.compress.startsWith "[{\"t\":1,\"x\":0.333"
  | _ => false
def refusedSamples (program part : String) : Bool :=
  match samplesFrom program with | .error e => (e.splitOn part).length > 1 | .ok _ => false
#guard refusedSamples "(count (events))" "not a list of samples"
#guard refusedSamples "(list (list (list \"x\" 1)))" "sample 1 has no t"
#guard refusedSamples "(list (list (list \"t\" 1)) 7)" "sample 2 is not a list"
#guard refusedSamples "(list (list (list \"t\" \"soon\")))" "the value of t is not a number"
#guard refusedSamples "(list (list (list 3 1)))" "a key is not a string"
#guard refusedSamples "(define x 1)" "no output"
#guard refusedSamples "(list (list (list \"t\" undefinedName)))" "undefinedName"

end LeanFM.ReduceTests
