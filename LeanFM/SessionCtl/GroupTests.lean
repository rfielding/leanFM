import LeanFM.SessionTools
import LeanFM.SessionCtl.Faithful

/-! Tests for groups (selfhost.session.group): a bracket for people that no answer sees, drawn as a
group frame, foldable only where nothing interleaves with it. -/

namespace LeanFM.SessionCtl.GroupTests
open LeanFM.Session
open Lean LeanFM LeanFM.SessionTools LeanFM.Session

def plain := "protocol Upload (Client, Server, Log) {
  q: Headers from Client to Server;
  Data from Client to Server;
  End from Client to Server;
  Saved from Server to Client cause q;
  parallel {
    Note from Server to Log;
    Ack from Log to Server;
  } and {
    Done from Server to Client;
  }
}"

def grouped := "protocol Upload (Client, Server, Log) {
  group Request {
    q: Headers from Client to Server;
    Data from Client to Server;
    End from Client to Server;
  }
  Saved from Server to Client cause q;
  parallel {
    group Audit {
      Note from Server to Log;
      Ack from Log to Server;
    }
  } and {
    Done from Server to Client;
  }
}"

def call (f : Json → Except String Json) (text : String) (extra : List (String × Json) := []) : Json :=
  match f (Json.mkObj (("lean", Json.str text) :: extra)) with | .ok j => j | .error e => Json.str e
def drop (keys : List String) (j : Json) : Json :=
  match j with
  | .obj kvs => Json.mkObj (kvs.toList.filter fun (k, _) => !keys.contains k)
  | other => other
/-- An answer with the fields that echo the text or draw it removed. -/
def answer (f : Json → Except String Json) (text : String) (extra : List (String × Json) := []) : String :=
  (drop ["lean", "diagram", "svg", "outline", "protocol"] (call f text extra)).compress

def protocolOf? (text : String) : Option Protocol := (parseProtocol (Json.mkObj [("lean", Json.str text)])).toOption
def labelsOf (text : String) : List String := ((protocolOf? text).map (·.global.labels)).getD ["?"]
def projectionsOf (text : String) : List String :=
  ((protocolOf? text).map fun p => p.roles.map fun r => toString (repr (p.global.project r))).getD ["?"]
def modelOf? (text : String) : Option DiagramModel := (protocolOf? text).map fun p => p.global.diagramModel p.roles

-- the brackets change no answer: labels, projections, typestates, faithful rules, CTL, simulation
#guard labelsOf grouped == labelsOf plain && labelsOf plain != ["?"]
#guard projectionsOf grouped == projectionsOf plain && projectionsOf plain != ["?"]
#guard answer ctl grouped [("faithful", Json.str "rules")] == answer ctl plain [("faithful", Json.str "rules")]
#guard answer ctl grouped [("formula", Json.mkObj [("inevitably", Json.mkObj [("on", Json.str "Saved")])])] ==
       answer ctl plain [("formula", Json.mkObj [("inevitably", Json.mkObj [("on", Json.str "Saved")])])]
-- simulation: the same events, step for step, once the group backpointer is set aside
def eventsOf (text : String) : List Json :=
  (((call simulate text [("seed", toJson (7 : Nat))]).getObjValD "events").getArr?.toOption.getD #[]).toList
def withoutGroup (e : Json) : Json := e.setObjVal! "group" Json.null
#guard ((eventsOf grouped).map withoutGroup).map (·.compress) == ((eventsOf plain).map withoutGroup).map (·.compress)
#guard !(eventsOf plain).isEmpty
-- and the backpointer is represented: each message in group Request points to it, none outside does
def groupOf (e : Json) : String := (e.getObjValAs? String "group").toOption.getD "-"
#guard ((eventsOf grouped).filter fun e => ["Headers", "Data", "End"].contains ((e.getObjValAs? String "label").toOption.getD "")).all (groupOf · == "Request")
#guard ((eventsOf grouped).filter fun e => (e.getObjValAs? String "label").toOption == some "Saved").all (groupOf · == "-")
#guard (eventsOf plain).all (groupOf · == "-")
-- containment from the backpointers: Request's members are its three messages' rows, exactly the rows
-- inside its frame, and it has no parent
def groupList (text : String) : List Diagram.Group := ((modelOf? text).map (·.groups.toList)).getD []
def rowsOf (text : String) : List Diagram.Row := ((modelOf? text).map (·.steps.toList)).getD []
#guard ((groupList grouped).find? (·.name == "Request")).map (fun g => g.members.map (fun k => ((rowsOf grouped)[k]!).label)) ==
  some ["Headers", "Data", "End"]
#guard ((groupList grouped).find? (·.name == "Request")).bind (·.parent) == none
-- a nested group: the inner one names the outer as its parent, and the outer's members include the inner's
def nested := "protocol N (A, B) {\n  group Outer {\n    X from A to B;\n    group Inner {\n      Y from B to A;\n    }\n  }\n  Z from A to B;\n}"
#guard ((groupList nested).find? (·.name == "Inner")).bind (·.parent) == some "Outer"
#guard ((groupList nested).find? (·.name == "Outer")).map (fun g => g.members.map (fun k => ((rowsOf nested)[k]!).label)) == some ["X", "Y"]
#guard ((groupList nested).find? (·.name == "Inner")).map (fun g => g.members.map (fun k => ((rowsOf nested)[k]!).label)) == some ["Y"]
-- the diagram: a group frame captioned with its name; the model lists both groups
def shapesOf (text : String) : List Shape := ((modelOf? text).map (·.shapes.toList)).getD []
#guard (shapesOf grouped).any fun s => match s with | .rect c .. => c == "frame group" | _ => false
#guard (shapesOf grouped).any fun s => match s with | .text _ _ _ _ _ _ _ t => t == "[Request]" | _ => false
#guard (((modelOf? grouped).map (·.groups.toList)).getD [] |>.map fun g => (g.name, g.foldable, g.ends)) ==
  [("Request", true, some ("Client", "Server", true)), ("Audit", false, some ("Server", "Log", false))]
-- inside sessions, and after a join of fewer than all, a group does not fold; three roles have no ends
def groupsOf (text : String) := (((modelOf? text).map (·.groups.toList)).getD []).map fun g => (g.name, g.foldable, g.ends.isSome)
#guard groupsOf "protocol S (A, B) { sessions { group G { X from A to B; Y from B to A; } } }" == [("G", false, true)]
#guard groupsOf "protocol J (A, B, C) { join 1 of { P from A to B; } and { Q from A to C; } group G { X from A to B; } }" == [("G", false, true)]
#guard groupsOf "protocol T (A, B, C) { group G { X from A to B; Y from B to C; } }" == [("G", true, false)]
-- the writer writes a group back, and the text reads again to the same protocol
def defsOf (text : String) : List Text.Def := match Text.readText text with | .ok (ds, _) => ds | .error e => panic! e
#guard (Text.write (defsOf grouped)).contains "group Request {"
#guard Text.write (defsOf (Text.write (defsOf grouped))) == Text.write (defsOf grouped)
-- refused: a continue leaving a group, two groups with one name, a name that is not an identifier
def refused (text : String) (part : String) : Bool := match parseProtocol (Json.mkObj [("lean", Json.str text)]) with
  | .ok _ => false | .error e => part.isEmpty || (e.splitOn part).length > 1
#guard refused "protocol L (A, B) { loop R { group G { X from A to B; continue R; } } }" "continue R would leave the group"
#guard refused "protocol D (A, B) { group G { X from A to B; } group G { Y from B to A; } }" "two groups named G"
#guard refused "protocol N (A, B) { group 3 { X from A to B; } }" ""
-- a loop inside a group may continue itself
#guard !refused "protocol I (A, B) { group G { loop R { choice { X from A to B; continue R; } or { Y from A to B; } } } }" ""
-- the explorer's tree has a node for the group with its steps under it
#guard ((call explore grouped).compress.splitOn "\"group Request\"").length > 1

end LeanFM.SessionCtl.GroupTests
