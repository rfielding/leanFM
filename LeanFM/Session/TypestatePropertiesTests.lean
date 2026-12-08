import LeanFM.SessionTools.ProtocolView
import LeanFM.Session.RoleStates

/-! A whole protocol's requirements read on one role's typestate
(selfhost.mcp.protocol-view.typestate-properties, decision protocol-view-typestate-properties). -/

namespace LeanFM.Session.TypestatePropertiesTests
open Lean LeanFM LeanFM.SessionTools LeanFM.Session.RoleStates

def tsOf (text : String) (node : Nat) (role : String) : Json :=
  match protocolViewWith (Json.mkObj [("lean", Json.str text), ("node", toJson node), ("outline", Json.bool false), ("role", Json.str role)]) none with
  | .ok (j, _) => (j.getObjValD "drawing").getObjValD "typestate"
  | .error _ => Json.null
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def props (j : Json) : Array Json := ((j.getObjValD "properties").getArr?).toOption.getD #[]
def find (j : Json) (id : String) : Json := ((props j).find? (str · "id" == id)).getD Json.null

-- LeanFM's own protocol as View: every global state followed, each satisfies entry over LeanFMMcp listed
def leanfm : String := include_str "../../LeanFM/LLMGenerated/LeanFM.leanfm"
def view : Json := tsOf leanfm 0 "View"
#guard str (view.getObjValD "walk") "reading" |>.startsWith "LeanFMMcp's 107 global states walked with View's typestate: 107 followed."
#guard (props view).size == 9
-- the reading says why a rule about what comes first may not hold from later states
#guard str (view.getObjValD "walk") "reading" |>.endsWith "can hold at the first state yet not from later ones"
-- the session can always end: proved, and it holds from every state View rests in, drawn as holds
#guard (find view "The session can always end").getObjValD "verdict" == Json.bool true
#guard str (find view "The session can always end") "reading" == "The session can always end: holds from 6 of the 6 states View rests in"
#guard (str (find view "The session can always end") "svg").contains "· holds<"
-- a feature written with leadsTo needs its trigger still possible: once View has closed, it no longer holds
#guard str (find view "Every page the view asks for is shown or refused") "reading" |>.endsWith "holds from 4 of the 6 states View rests in"
-- every drawing keeps the plain drawing's layout: the start box at one place
def startAt (svg : String) : String :=
  ((((svg.splitOn ">start").headD "").splitOn "<rect x=\"").getLastD "").splitOn "\"" |>.headD ""
#guard startAt (str view "svg") == startAt (str (find view "The session can always end") "svg")

-- negative: a part that is not a whole protocol offers no properties; an entry over another protocol is not listed
#guard props (tsOf leanfm 1 "Host") == #[] && (tsOf leanfm 1 "Host").getObjValD "walk" == Json.null
#guard (props view).all fun p => !(str p "id").startsWith "A launched server"

-- the walk: a sessions block remembers what follows it, and a parallel holds one state per branch
def walkWith (text role : String) : Option (Walk × Nat) :=
  match parseProtocol (Json.mkObj [("lean", Json.str text)]) with
  | .error _ => none
  | .ok p => match p.global.stateGraph 1000, p.global.project role with
    | .ok g, .ok l => let (s, ms) := l.machine; (walk g role s ms).toOption.map (·, g.states.length)
    | _, _ => none
def walkOf (text role : String) : Option Walk := (walkWith text role).map (·.1)
def sessionsText := "protocol S (A, B) { loop L { choice { M from A to B; sessions { N from B to A; } Q from A to B; continue L; } or { Stop from A to B; } } }"
#guard ((walkOf sessionsText "A").map (·.unfollowed)) == some 0
def parText := "protocol P (A, B, C) { parallel { M from A to B; } and { N from A to C; } Done from A to B; }"
#guard ((walkOf parText "A").map (·.unfollowed)) == some 0
-- after M and before N, A rests in two places at once, one per branch
#guard ((walkOf parText "A").map fun w => w.resting.toList.any fun (_, rs) => rs.length ≥ 2) == some true
-- every global state of a followed walk has a resting place, and none but the graph's
#guard ((walkWith parText "A").map fun (w, n) => w.resting.size == n) == some true
-- negative: a step the role takes with no matching transition is not followed, and counted
def otherText := "protocol O (A, B) { M from A to B; }"
#guard (match parseProtocol (Json.mkObj [("lean", Json.str otherText)]) with
  | .ok p => match p.global.stateGraph 1000 with
    | .ok g => ((walk g "A" "S0" [(0, .recv "B" "Nope" "End")]).toOption.map (·.unfollowed)) == some 1
    | .error _ => false
  | .error _ => false)

-- a protocol over typestateStates is said, naming the limit, and marked only when the call raises it
def leanfmCapped : Json :=
  match protocolViewWith (Json.mkObj [("lean", Json.str leanfm), ("node", toJson (0 : Nat)), ("outline", Json.bool false),
      ("role", "View"), ("limits", Json.mkObj [("typestateStates", toJson (50 : Nat))])]) none with
  | .ok (j, _) => (j.getObjValD "drawing").getObjValD "typestate"
  | .error _ => Json.null
#guard props leanfmCapped == #[] && (str (leanfmCapped.getObjValD "walk") "note").contains "typestateStates"
#guard (str leanfmCapped "svg").startsWith "<svg"

end LeanFM.Session.TypestatePropertiesTests
