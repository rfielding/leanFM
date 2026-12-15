import LeanFM.SessionTools
import LeanFM.Session.Syntax

/-! Tests for selfhost.session.identity.ref (decision session-identity-ref): a field marked Ref names
an id that a live session minted and takes no part in that session. A picker picks a game a maker
made: the pick must name a live game, and stays the picker's own session. -/
namespace LeanFM.Session.RefTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

def games := "structure Make where
  name : String
structure Made where
  gameId : Fresh String
structure Close where
  gameId : Link String
structure Closed where
  gameId : Link String
structure Pick where
  gameId : Ref String
structure Picked where
  ok : Bool
protocol Games (Maker, Picker, Server) {
  accept {
    choice {
      m: Make from Maker to Server;
      Made from Server to Maker cause m;
      c: Close from Maker to Server;
      Closed from Server to Maker cause c;
    } or {
      p: Pick from Picker to Server;
      Picked from Server to Picker cause p;
    }
  }
}"
def a (t : String) (extra : List (String × Json) := []) : Json := Json.mkObj ([("lean", Json.str t)] ++ extra)
def has (s part : String) : Bool := (s.splitOn part).length > 1
def reason (r : Except String Json) : String := match r with | .error e => e | .ok _ => ""
def out (r : Except String Json) (k : String) : String := match r with
  | .ok j => (j.getObjValD k).getStr?.toOption.getD "" | .error e => e
def ev (id label src dst : String) (cause : Option String) (body : Json) : Json :=
  Json.mkObj ([("id", Json.str id), ("label", Json.str label), ("from", Json.str src), ("to", Json.str dst), ("body", body)] ++
    (cause.map fun c => [("cause", Json.str c)]).getD [])
def make := ev "e1" "Make" "Maker" "Server" none (json% {name: "go"})
def made := ev "e2" "Made" "Server" "Maker" (some "e1") (json% {gameId: "g1"})
def pick (id g : String) := ev id "Pick" "Picker" "Server" none (Json.mkObj [("gameId", Json.str g)])
def picked (id cause : String) := ev id "Picked" "Server" "Picker" (some cause) (json% {ok: true})
def close := ev "e5" "Close" "Maker" "Server" none (json% {gameId: "g1"})
def closed := ev "e6" "Closed" "Server" "Maker" (some "e5") (json% {gameId: "g1"})
def run (evs : List Json) : Except String Json := conform (a games [("events", Json.arr evs.toArray)])
def issues (r : Except String Json) : String := match r with | .ok j => (j.getObjValD "issues").compress | .error e => e
def counts (r : Except String Json) : List Nat := match r with
  | .ok j => match (j.getObjValD "derivedSessions").getObjValD "sessions" with
    | .arr xs => (xs.toList.map fun x => (x.getObjValAs? Nat "count").toOption.getD 0).mergeSort
    | _ => []
  | .error _ => []

-- the mark is read, kept and written as a comment in generated code
#guard reason (check (a games)) == ""
#guard (match Text.parse games with
  | .ok r => ((r.types.find? (·.name == "Pick")).map fun m => m.fields.map (·.mark)) == some [.ref]
  | .error _ => false)
#guard has (out (types (a games)) "proto") "string gameId = 1; // ref"

-- a pick of the game made, while it is open, conforms, and the pick stays the picker's session:
-- the game is Make, Made, Close, Closed, the pick Pick, Picked
def good := [make, made, pick "e3" "g1", picked "e4" "e3", close, closed]
#guard out (run good) "verdict" == "conforms"
#guard counts (run good) == [2, 4]

-- negative: a pick naming a game no one made is refused, naming the event, field and value
#guard out (run [make, made, pick "e3" "g9", picked "e4" "e3", close, closed]) "verdict" == "violates"
#guard has (issues (run [make, made, pick "e3" "g9", picked "e4" "e3", close, closed])) "event e3 (Pick) carries the Ref gameId=g9, but no live session minted gameId=g9"
-- negative: a pick after the game has closed names a session that has ended
#guard has (issues (run [make, made, close, closed, pick "e3" "g1", picked "e4" "e3"])) "event e3 (Pick) carries the Ref gameId=g1, but no live session minted gameId=g1"

-- negative: a Ref must name something some message mints, and holds one plain value
#guard has (reason (check (a (games.replace "structure Pick where\n  gameId : Ref String" "structure Pick where\n  roomId : Ref String")))) "Pick.roomId: Ref String names a session no message mints"
#guard has (reason (check (a (games.replace "gameId : Ref String" "gameId : Ref (List String)")))) "Ref holds one plain type"

end LeanFM.Session.RefTests
