import LeanFM.SpecGame

/-! Tests for selfhost.requirements.game (decision requirements-game) that need no project files: the
game's limits refuse to conclude, and a small game finds what the system can do. Built with the
library, so `lake build` runs every `#guard`. -/

namespace LeanFM.SpecGameTests
open Lean LeanFM.SpecGame

def reading (r : Except String (Json × List String)) : String :=
  match r with
  | .ok (j, _) => (j.getObjValAs? String "reading").toOption.getD ""
  | .error e => e

-- a state where the system may send 13 messages is more than the search takes: it stops there, saying
-- so, and concludes nothing (never skips the state and answers as if the system had no choice there)
def big : Json := Json.mkObj [("lean", Json.str "protocol Big (Client, Shop) {\n  Req from Client to Shop;\n  choice { A1 from Shop to Client; } or { A2 from Shop to Client; } or { A3 from Shop to Client; } or { A4 from Shop to Client; } or { A5 from Shop to Client; } or { A6 from Shop to Client; } or { A7 from Shop to Client; } or { A8 from Shop to Client; } or { A9 from Shop to Client; } or { A10 from Shop to Client; } or { A11 from Shop to Client; } or { A12 from Shop to Client; } or { A13 from Shop to Client; }\n}")]
#guard reading (play big ["Shop"] defaultMaxStrategies [("1.1", "(leadsTo (on Req) (on A1))")]) ==
  "at state s1 Shop may send 13 messages, more than 12: the game is not searched, and nothing is concluded"
#guard match play big ["Shop"] defaultMaxStrategies [("1.1", "(leadsTo (on Req) (on A1))")] with
  | .ok (j, fs) => (j.getObjValAs? Bool "cut").toOption == some true && fs.length == 1
  | .error _ => false

-- a small game: always Yes and always No each hold alone, together they conflict
def small : Json := Json.mkObj [("lean", Json.str "protocol Small (Client, Shop) {\n  Req from Client to Shop;\n  choice { Yes from Shop to Client; } or { No from Shop to Client; }\n}")]
def yesNo := play small ["Shop"] defaultMaxStrategies [("1", "(leadsTo (on Req) (on Yes))"), ("2", "(leadsTo (on Req) (on No))")]
#guard match yesNo with
  | .ok (j, _) => (j.getObjValD "cores").compress == "[[\"1\",\"2\"]]"
  | .error _ => false
#guard (reading yesNo).startsWith "not realizable by Shop: 1 core, minimal"
-- a role the protocol does not have is refused, naming its roles
#guard reading (play small ["Store"] defaultMaxStrategies [("1", "(on Yes)")]) == "system role Store is no role of Small; its roles are Client, Shop"
-- the strategy limit: past it nothing is concluded
#guard (reading (play small ["Shop"] 2 [("1", "(leadsTo (on Req) (on Yes))")])).startsWith "3 strategies for Shop, over the limit of 2"

end LeanFM.SpecGameTests
