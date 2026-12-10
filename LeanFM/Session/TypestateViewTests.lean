import LeanFM.SessionTools
import LeanFM.SessionTools.ProtocolView

/-! The typestate view of a protocol's part (selfhost.mcp.protocol-view.typestate, decision
protocol-view-typestate): protocol_view given role draws the selected part projected on that role. -/

namespace LeanFM.Session.TypestateViewTests
open Lean LeanFM LeanFM.SessionTools

def text : String := include_str "../../examples/sessions/TicTacToe.leanfm"
def view (node : Nat) (role : Option String) : Json :=
  let args := Json.mkObj ([("lean", Json.str text), ("node", toJson node), ("outline", Json.bool false)] ++
    (match role with | some r => [("role", Json.str r)] | none => []))
  match protocolViewWith args none with
  | .ok (j, _) => j.getObjValD "drawing"
  | .error _ => Json.null
def ts (node : Nat) (role : String) : Json := (view node (some role)).getObjValD "typestate"
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

-- the whole protocol as Referee: its loop kept as one cycle, 11 states, drawn as an SVG
#guard (str (ts 0 "Referee") "reading").startsWith "TicTacToe as Referee: 11 states and 12 transitions"
#guard (str (ts 0 "Referee") "svg").startsWith "<svg"
#guard (str (ts 0 "Referee") "typestate") != ""
-- named by what just happened, start first
#guard (str (ts 0 "Referee") "svg").contains "NewGame ← X" && (str (ts 0 "Referee") "svg").contains ">start<"
-- a double border where the role may stop: some box has the outer ring
#guard (str (ts 0 "Referee") "svg").contains "rx=\"11\""
-- one message as its sender: two states, one transition
#guard (str (ts 5 "X") "reading").endsWith "as X: 2 states and 1 transition, its typestate drawn top to bottom"
-- the interaction view still draws the sequence diagram; no role, no typestate
#guard (str (view 5 none) "svg").startsWith "<svg" && (view 5 none).getObjValD "typestate" == Json.null
-- negative: a role the part does not use answers a note naming the part's roles, and no drawing
#guard (str (ts 5 "O") "note").startsWith "O takes no part in" && str (ts 5 "O") "svg" == ""
#guard (ts 5 "O").getObjValD "roles" == Json.arr #[Json.str "X", Json.str "Referee"]

-- a loop's parts: the whole and the loop are one cycle; negative: a continue alone has no role, a note says so
def loopText := "protocol P (A, B) { loop L { M from A to B; continue L; } }"
def loopView (node : Nat) : Json :=
  match protocolViewWith (Json.mkObj [("lean", Json.str loopText), ("node", toJson node), ("outline", Json.bool false), ("role", "A")]) none with
  | .ok (j, _) => (j.getObjValD "drawing").getObjValD "typestate"
  | .error _ => Json.null
#guard (str (loopView 0) "svg").startsWith "<svg" && (str (loopView 1) "reading").startsWith "loop L as A: 1 state and 1 transition"
#guard str (loopView 3) "note" == "continue L has no messages or events, so no role has a typestate in it" && str (loopView 3) "svg" == ""

def tsOf (t : String) (role : String) : Json :=
  match protocolViewWith (Json.mkObj [("lean", Json.str t), ("node", toJson (0 : Nat)), ("outline", Json.bool false), ("role", Json.str role)]) none with
  | .ok (j, _) => (j.getObjValD "drawing").getObjValD "typestate"
  | .error _ => Json.null
def count (s pat : String) : Nat := (s.splitOn pat).length - 1

-- a watcher told in one branch only: its end named by the message that ended it
def watchText := "protocol W (A, B, C) { M from A to B; choice { N from B to C; } or { R from B to A; } }"
def watch : Json := tsOf watchText "C"
#guard (str watch "svg").contains ">N ← B<"
#guard (str watch "reading").startsWith "W as C: 2 states and 2 transitions"

-- GoServer as Person, its typestate drawn once for every check of it below: one end box per step
-- into end; the counts stay the protocol's; a structural step heading left is named to the left of
-- its line; two named steps leaving one state on the same side are named at different heights
def goText : String := include_str "../../projects/GoServer/spec/GoServer.leanfm"
def yOf (svg label : String) : List String :=
  (svg.splitOn ("\">" ++ label ++ "</text>")).dropLast.map fun pre =>
    (((pre.splitOn " y=\"").getLastD "").splitOn "\"").headD ""
/-- Whether GoServer's typestate as Person is drawn as described above; LeanFM/MCPTests.lean runs it
compiled, as a #guard took 24 s. -/
def goPersonDrawn : Bool :=
  let person := tsOf goText "Person"
  let svg := str person "svg"
  (str person "reading").startsWith "GoServer as Person: 40 states and 78 transitions" &&
  count svg "rx=\"11\"" > 10 &&
  svg.contains "text-anchor=\"end\"" &&
  ((yOf svg "each session") ++ (yOf svg "then")).eraseDups.length ≥ 6

-- steps between the same two states are bowed apart, each seen
def twoText := "protocol T (A, B) { M from A to B; choice { N from A to B; } or { O from A to B; } P from A to B; }"
#guard count (str (tsOf twoText "A") "svg") " Q " == 2

-- two steps into end end in two states, each named by its message and doubled; none is a bare end
def fanText := "protocol F (A, B) { M from A to B; choice { N from B to A; } or { O from B to A; } }"
#guard (str (tsOf fanText "A") "svg").contains ">N ← B<" && (str (tsOf fanText "A") "svg").contains ">O ← B<"
#guard count (str (tsOf fanText "A") "svg") "rx=\"11\"" == 2 && count (str (tsOf fanText "A") "svg") ">end<" == 0

end LeanFM.Session.TypestateViewTests
