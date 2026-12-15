import LeanFM.SessionTools

/-! Tests for selfhost.session.loop-after (decision session-loop-after) and
selfhost.mcp.protocol-view.frame-fold (decision protocol-view-frame-fold): what the text writes after
a loop sits beside it in the outline and after its frame in the drawing, and a folded frame keeps its
tab and draws nothing inside. -/
namespace LeanFM.Session.LoopAfterTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

def text : String := "protocol Shop (Client, Shop) {
  loop SignIn {
    i: Login from Client to Shop;
    choice {
      Welcome from Shop to Client cause i;
    } or {
      Refused from Shop to Client cause i;
      continue SignIn;
    }
  }
  loop Browse {
    b: Look from Client to Shop;
    choice {
      Shown from Shop to Client cause b;
      continue Browse;
    } or {
      Done from Shop to Client cause b;
    }
  }
  Bye from Client to Shop;
}"

deriving instance Inhabited for LeanFM.SessionTools.Protocol

def p : Protocol := (parseProtocol (Json.mkObj [("lean", Json.str text)])).toOption.get!
def nodes : Array Outline.Node := (Outline.tree p.lean p.name p.drawn []).1
def nodeOf (l : String) : Outline.Node := (nodes.find? (·.label == l)).get!
def path (l : String) : List String := Outline.labelPath nodes (nodeOf l).id

-- the outline: Browse and Bye are beside SignIn, under the protocol, not inside it
#guard path "loop SignIn" == ["Shop", "loop SignIn"]
#guard path "loop Browse" == ["Shop", "loop Browse"]
#guard path "Bye: Client -> Shop" == ["Shop", "Bye: Client -> Shop"]
-- negative: what is inside a loop stays inside it
#guard (path "Welcome: Shop -> Client").contains "loop SignIn"
#guard (path "Shown: Shop -> Client").contains "loop Browse"
-- a loop's own part ends at its exit: SignIn's drawing has no Look and no Bye
#guard ((nodeOf "loop SignIn").part.messages.map (·.label)) == ["Login", "Welcome", "Refused"]
#guard ((nodeOf "loop Browse").part.messages.map (·.label)) == ["Look", "Shown", "Done"]

-- the drawing: what follows a loop comes after its frame, at the loop's depth
def model (folded : List Nat := []) : DiagramModel := p.drawn.diagramModel p.roles p.name (folded := folded)
def frames (m : DiagramModel) : List (Nat × Nat × Nat × Nat) :=
  m.shapes.toList.filterMap fun | .rect c x y w h _ _ _ => if c.startsWith "frame " then some (x, y, w, h) else none | _ => none
def labelY (m : DiagramModel) (s : String) : Option Nat :=
  m.shapes.toList.findSome? fun | .text _ _ y _ _ _ _ t => if (t.splitOn s).length > 1 then some y else none | _ => none
-- SignIn's frame (the one under the first tab) ends above Look, and Browse's tab is at its x
#guard (match (frames (model)).find? (·.2.1 == ((model).tabs[0]!).2.1), labelY (model) "Look" with
  | some f, some y => f.2.1 + f.2.2.2 < y
  | _, _ => false)
#guard (model).tabs.size == 4
#guard ((model).tabs[2]!).1 == ((model).tabs[0]!).1

-- a folded frame keeps its tab and draws nothing inside; the steps after it move up
#guard (labelY (model [0]) "Login").isNone
#guard (labelY (model [0]) "Look").isSome
#guard (match labelY (model [0]) "Look", labelY (model) "Look" with | some a, some b => a < b | _, _ => false)
#guard ((model [0]).shapes.toList.any fun | .text _ _ _ _ _ _ _ t => t == "▸ loop" | _ => false)
-- negative: the frames inside a folded one are not clickable, and keep their numbers
#guard (model [0]).tabs.size == (model).tabs.size
#guard ((model [0]).tabs[1]!).2.2.1 == 0
#guard ((model [0]).tabs[2]!).2.2.1 > 0
-- negative: folding nothing draws what no folds draw
#guard (model []).svg == (model).svg

end LeanFM.Session.LoopAfterTests
