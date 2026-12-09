import LeanFM.Session.Layout
import LeanFM.SessionTools

/-! The layered layout of a role's state machine (selfhost.session.layout). -/

namespace LeanFM.Session.LayoutTests
open Lean LeanFM.Session.Layout

def edges (l : List (Nat × Nat)) : Array Edge := l.toArray.map fun (a, b) => { src := a, dst := b }
def overlap (a b : Box) : Bool :=
  (a.x - b.x).abs * 2 < a.w + b.w && (a.y - b.y).abs * 2 < a.h + b.h
def noOverlap (r : Result) : Bool :=
  (List.range r.boxes.size).all fun i => (List.range r.boxes.size).all fun j =>
    i == j || !overlap r.boxes[i]! r.boxes[j]!
def inside (r : Result) : Bool :=
  r.boxes.all fun b => b.x - b.w / 2 ≥ 0 && b.y - b.h / 2 ≥ 0 && b.x + b.w / 2 ≤ r.width && b.y + b.h / 2 ≤ r.height
-- a forward edge runs downward, a back edge upward
def directions (es : Array Edge) (r : Result) : Bool :=
  (List.range es.size).all fun i =>
    let p := r.routes[i]!
    if r.self[i]! || p.size < 2 then true
    else if r.back[i]! then p[0]!.2 > p[p.size - 1]!.2 else p[0]!.2 < p[p.size - 1]!.2

-- a chain with a loop back, a choice, and a long edge
def labels := #["start", "a", "b", "c", "d", "end"]
def es := edges [(0, 1), (1, 2), (2, 3), (3, 1), (1, 4), (4, 5), (3, 5), (0, 5)]
def r := layout labels es 0
#guard noOverlap r && inside r && directions es r
#guard r.back == #[false, false, false, true, false, false, false, false]
-- the long edge start → end passes through a point in each rank between
#guard r.routes[7]!.size == 2 + 3
-- the same machine, the same layout
#guard toString (repr (layout labels es 0)) == toString (repr r)
-- crossings: two chains given crossed are uncrossed by the sweeps
def crossed := edges [(0, 1), (0, 2), (1, 4), (2, 3), (3, 5), (4, 6)]
def rc := layout #["s", "p", "q", "x", "y", "u", "v"] crossed 0
#guard (rc.boxes[3]!.x < rc.boxes[4]!.x) == (rc.boxes[2]!.x < rc.boxes[1]!.x)
-- rows: least squares under the gaps
#guard placeRows #[0, 0, 0] #[10, 10] == #[-10, 0, 10]
#guard placeRows #[0, 50] #[10] == #[0, 50]

-- a chain top to bottom at one x, each route from a box's bottom to the next one's top; across, left to right
def chainLabels : Array String := #["start", "a long name", "another long name"]
def chainEdges : Array Edge := #[{ src := 0, dst := 1 }, { src := 1, dst := 2 }]
def rd := layout chainLabels chainEdges 0
def ra := layout chainLabels chainEdges 0 (down := false)
#guard rd.boxes.all (fun b => b.x == rd.boxes[0]!.x) && rd.boxes[0]!.y < rd.boxes[1]!.y && rd.boxes[1]!.y < rd.boxes[2]!.y
#guard (List.range 2).all fun i =>
  let pts := rd.routes[i]!
  let (s, t) := (rd.boxes[i]!, rd.boxes[i+1]!)
  pts.size == 2 && pts[0]!.2 == s.y + s.h / 2 && pts[1]!.2 == t.y - t.h / 2 && pts[0]!.2 < pts[1]!.2
#guard rd.height > rd.width && ra.width > ra.height
-- negative: laid out across, the chain is not stacked
#guard ra.boxes[0]!.x < ra.boxes[1]!.x && ra.boxes.all (fun b => b.y == ra.boxes[0]!.y)

-- names: what just happened
#guard stateLabel "S1" "S0" [("receive", "receive Initialize from Host")] == "Initialize ← Host"
#guard stateLabel "S2" "S0" [("send", "send Tools to Host"), ("send", "send TooLarge to Host")] == "Tools → Host | TooLarge → Host"
#guard stateLabel "S3" "S0" [("send", "send A to H"), ("send", "send B to H"), ("send", "send C to H")] == "A → H +2"
#guard stateLabel "S6" "S0" [("serve", "each session")] == "S6"
#guard stateLabel "S0" "S0" [] == "start"
#guard stateLabel "End" "S0" [("send", "send Bye to H")] == "end"

-- negative: more than 400 states, a state missing, or an edge to an unknown state get no layout
#guard (machineJson ((List.range 401).map (s!"S{·}")) "S0" [] []).isNone
#guard (machineJson ["S0"] "S9" [] []).isNone
#guard (machineJson ["S0", "S1"] "S0" [] [("S0", "S7", "send A to B", "send")]).isNone

-- LeanFM's own Server: every state boxed, none overlapping, every forward edge downward
def server : Json := match LeanFM.SessionTools.explore (Json.mkObj [("lean", Json.str (include_str "../LLMGenerated/LeanFM.leanfm")), ("states", Json.str "Server")]) with
  | .ok j => j | .error _ => Json.null
def lay := server.getObjValD "layout"
#guard (match lay.getObjValD "nodes", server.getObjValD "states" with
  | .arr ns, .arr ss => ns.size == ss.size && ns.size == 24 | _, _ => false)
#guard (match lay.getObjValD "nodes" with
  | .arr ns => ns.any (fun n => (n.getObjValAs? String "label").toOption == some "Initialize ← Host") &&
      ns.any (fun n => (n.getObjValAs? String "label").toOption == some "end" && (n.getObjValAs? Bool "ends").toOption == some true)
  | _ => false)


-- by distance (a handler's quotient machine): onPlayMove's five states take three rows, not five
-- 0 start, 1 played by 1, 2 refused for 0, 3 played by 0, 4 refused for 1
def turnEdges := edges [(0, 1), (0, 2), (1, 3), (1, 4), (2, 1), (2, 2), (3, 1), (3, 2), (4, 3), (4, 4)]
def turnLabels := #["start", "MovePlayed[1]", "RequestRejected[0]", "MovePlayed[0]", "RequestRejected[1]"]
def rt := layout turnLabels turnEdges 0 (byDistance := true)
def rowsOf (r : Result) : List Float := (r.boxes.toList.map (·.y)).eraseDups
#guard (rowsOf rt).length == 3 && noOverlap rt && inside rt
#guard (rowsOf (layout turnLabels turnEdges 0)).length == 5
-- a step to a nearer row is back; a step within a row is not, and its two ends are at one height
#guard rt.back == #[false, false, false, false, false, false, true, true, false, false]
#guard rt.boxes[1]!.y == rt.boxes[2]!.y && rt.boxes[3]!.y == rt.boxes[4]!.y
#guard (rt.routes[4]!.size == 2 && rt.routes[4]![0]!.2 == rt.routes[4]![1]!.2) &&
  (rt.routes[8]!.size == 2 && rt.routes[8]![0]!.2 == rt.routes[8]![1]!.2)
-- a step within a row starts and ends a quarter of each box's width in, along the tops heading right
-- and the bottoms heading left
#guard let a := rt.boxes[2]!; let b := rt.boxes[1]!; let p := rt.routes[4]!
  (p[0]!.1 - a.x).abs == a.w / 4 && (p[1]!.1 - b.x).abs == b.w / 4 &&
  p[0]!.2 == (if b.x < a.x then a.y + a.h / 2 else a.y - a.h / 2)
-- two boxes of a row joined by a step have room for its arrow
#guard let a := rt.boxes[1]!; let b := rt.boxes[2]!; (a.x - b.x).abs - (a.w + b.w) / 2 ≥ 48
-- negative: a state the start cannot reach falls back to the depth-first layout
def strayEdges := edges [(0, 1), (1, 0), (2, 1)]
#guard toString (repr (layout #["s", "a", "b"] strayEdges 0 (byDistance := true))) == toString (repr (layout #["s", "a", "b"] strayEdges 0))

end LeanFM.Session.LayoutTests
