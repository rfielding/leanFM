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
-- every drawing keeps the plain drawing's layout: the start box at one place
def startAt (svg : String) : String :=
  ((((svg.splitOn ">start").headD "").splitOn "<rect x=\"").getLastD "").splitOn "\"" |>.headD ""
-- (one evaluation of the view for every check of it: its verdicts take the protocol's whole model)
def viewChecks (view : Json) : List (String × Bool) :=
  let walk := str (view.getObjValD "walk") "reading"
  let canEnd := find view "The session can always end"
  [ ("every state is followed", walk.startsWith "LeanFMMcp's 107 global states walked with View's typestate: 107 followed; each accept block's session is played once")
  , ("every entry is listed", (props view).size == 9)
    -- the reading says why a rule about what comes first may not hold from later states
  , ("the reading says what a mark means", walk.endsWith "can hold at the first state yet not from later ones")
    -- the session can always end: proved, and it holds from every state View rests in, drawn as holds
  , ("can end is proved", canEnd.getObjValD "verdict" == Json.bool true)
  , ("can end holds everywhere", str canEnd "reading" == "The session can always end: holds from 6 of the 6 states View rests in")
  , ("can end is drawn", (str canEnd "svg").contains "· holds<")
    -- a feature written with leadsTo needs its trigger still possible: once View has closed, it no longer holds
  , ("a page is shown or refused", (str (find view "Every page the view asks for is shown or refused") "reading").endsWith "holds from 4 of the 6 states View rests in")
  , ("one layout", startAt (str view "svg") == startAt (str canEnd "svg"))
  , ("no entry over another protocol", (props view).all fun p => !(str p "id").startsWith "A launched server") ]
#guard (viewChecks view).filter (!·.2) |>.isEmpty

-- negative: a part that is not a whole protocol offers no properties; an entry over another protocol is not listed
#guard props (tsOf leanfm 1 "Host") == #[] && (tsOf leanfm 1 "Host").getObjValD "walk" == Json.null

-- an included protocol's part: its own entries, read on the part as the file includes it; the
-- includer's are not listed there, nor a choice's inside it
def incText := "protocol Q (A, B) { M from A to B; choice { N from B to A; } or { R from B to A; } }\n" ++
  "protocol P (A, B) { include Q A B; Done from A to B; }\n" ++
  "requirements {\n  \"Every M is answered\" => Q satisfies (stronglyImplies (on M) (allUnless (not stop) (or (on N) (on R))));\n" ++
  "  \"P can end\" => P satisfies (always (possibly stop));\n}"
def nodeOf (text kind : String) : Nat :=
  match parseProtocol (Json.mkObj [("lean", Json.str text)]) with
  | .ok p => let (ns, _, _) := Outline.tree p.lean p.name p.drawn (p.roles.map fun r => (r, "")) 200
    ((ns.find? (·.kind == kind)).map (·.id)).getD 0
  | .error _ => 0
def incA : Json := tsOf incText (nodeOf incText "include") "A"
#guard (props incA).map (str · "id") == #["Every M is answered"]
#guard str (incA.getObjValD "walk") "reading" |>.startsWith "Q's "
#guard (find incA "Every M is answered").getObjValD "verdict" == Json.bool true
#guard (props (tsOf incText 0 "A")).map (str · "id") == #["P can end"]
#guard props (tsOf incText (nodeOf incText "choice") "A") == #[]

-- the walk: an accept block remembers what follows it, and a parallel holds one state per branch
def walkWith (text role : String) : Option (Walk × Nat) :=
  match parseProtocol (Json.mkObj [("lean", Json.str text)]) with
  | .error _ => none
  | .ok p => match p.global.stateGraph 1000, p.global.project role with
    | .ok g, .ok l => let (s, ms) := l.machine; (walk g role s ms).toOption.map (·, g.states.length)
    | _, _ => none
def walkOf (text role : String) : Option Walk := (walkWith text role).map (·.1)
def sessionsText := "protocol S (A, B) { loop L { choice { M from A to B; accept { N from B to A; } Q from A to B; continue L; } or { Stop from A to B; } } }"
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
