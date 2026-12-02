import LeanFM.SessionTools

/-! # Requirements as a game (clause selfhost.requirements.game)

The roles named as the system choose, at each state where they send, which of their own transitions
they keep; the other roles are the environment and keep all of theirs. A strategy is one choice at
every such state; its model is the protocol's state graph with the dropped transitions removed. Every
criterion is decided over every strategy's model by the same checker, so each check stays linear and
only the number of strategies grows, bounded by `maxStrategies`. A set of criteria is realizable when
one strategy proves them all; cores, the smallest unrealizable sets, are found by deletion. -/

namespace LeanFM.SpecGame
open Lean

def get (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

def defaultMaxStrategies : Nat := 4096

/-- The most messages the system may send at one state for its subsets to be searched (2^12 of them). -/
def maxPointMessages : Nat := 12

/-- The state a dropped transition moves to: no transition reaches it. -/
def unreachable : String := "dropped-by-the-system"

/-- A state where the system chooses: its transitions' indices, the system's among them, and whether
it must keep one (no other role can move there). -/
structure Point where
  state : String
  own : List Nat
  mustKeep : Bool
  deriving Inhabited

/-- The subsets of `xs` a point allows the system to keep. -/
def keeps (pt : Point) : List (List Nat) :=
  let k := pt.own.length
  (List.range (2 ^ k)).filterMap fun m =>
    let s := (pt.own.zipIdx.filter fun (_, i) => (m >>> i) % 2 == 1).map (·.1)
    if pt.mustKeep && s.isEmpty then none else some s

/-- The smallest unrealizable subset of `s` reached by deletion, given `real`; `s` must be unrealizable. -/
def shrink (real : List Nat → Bool) (s : List Nat) : List Nat := Id.run do
  let mut cur := s
  for c in s do
    let without := cur.filter (· != c)
    if !real without then cur := without
  return cur

/-- The game over a protocol: `criteria` are (id, formula) pairs; the answer's JSON and the findings
(each core, in words). -/
def play (protoArgs : Json) (players : List String) (maxStrategies : Nat) (criteria : List (String × String)) :
    Except String (Json × List String) := do
  let p ← SessionTools.parseProtocol protoArgs
  for r in players do
    unless p.roles.contains r do throw s!"system role {r} is no role of {p.name}; its roles are {", ".intercalate p.roles}"
  let secretsOf := fun (label : String) => Session.Types.secretPaths p.types label
  let b := SessionCtl.sessionBoundsOf protoArgs
  let (draft, _) ← p.global.draft p.name secretsOf b.maxDraftStates
  let ts := ((draft.getObjValD "transitions").getArr?).toOption.getD #[]
  let states := (ts.toList.map (get · "src")).eraseDups
  let points : List Point := states.filterMap fun st =>
    let here := (List.range ts.size).filter fun i => get ts[i]! "src" == st
    let sys := here.filter fun i => players.contains (get ts[i]! "from")
    let env := here.filter fun i => !players.contains (get ts[i]! "from")
    if sys.isEmpty || (sys.length == 1 && env.isEmpty) then none
    else some { state := st, own := sys, mustKeep := env.isEmpty }
  -- a state where the system sends more than maxPointMessages messages has more subsets than any search
  -- should enumerate: the game stops there and says so, rather than skip the state (which would leave
  -- choices out and could call a realizable set unrealizable)
  if let some big := points.find? (·.own.length > maxPointMessages) then
    return (Json.mkObj [("system", toJson players), ("cut", Json.bool true),
      ("reading", Json.str s!"at state {big.state} {", ".intercalate players} may send {big.own.length} messages, more than {maxPointMessages}: the game is not searched, and nothing is concluded")],
      [s!"the game was not searched: at state {big.state} the system may send {big.own.length} messages, more than {maxPointMessages}"])
  let options := points.map keeps
  let count := options.foldl (fun n o => n * o.length) 1
  let pointJson := Json.arr (points.toArray.map fun pt => Json.mkObj [("state", Json.str pt.state),
    ("messages", toJson (pt.own.map fun i => get ts[i]! "message")), ("mustKeep", Json.bool pt.mustKeep)])
  let base := [("system", toJson players), ("choicePoints", pointJson), ("strategies", toJson count), ("maxStrategies", toJson maxStrategies)]
  if count > maxStrategies then
    return (Json.mkObj (base ++ [("cut", Json.bool true),
      ("reading", Json.str s!"{count} strategies for {", ".intercalate players}, over the limit of {maxStrategies}: nothing is concluded; raise maxStrategies to search them")]),
      [s!"the game was not searched: {count} strategies for {", ".intercalate players}, over maxStrategies {maxStrategies}"])
  -- every strategy, as the transitions it drops, and which criteria it proves
  let allSys := points.flatMap (·.own)
  let mut table : Array (List Nat × Array Bool) := #[]
  for idx in [0:count] do
    let mut rest := idx
    let mut kept : List Nat := []
    for o in options do
      kept := kept ++ o[rest % o.length]!
      rest := rest / o.length
    let dropped := allSys.filter (!kept.contains ·)
    -- a dropped transition moves to a state nothing reaches: its message stays declared, so a criterion
    -- naming it is still decided (as never happening), never refused
    let away := fun (t : Json) => (t.setObjVal! "src" (Json.str unreachable)).setObjVal! "dst" (Json.str unreachable)
    let ts' := (List.range ts.size).map fun i => if dropped.contains i then away ts[i]! else ts[i]!
    let sts := ((draft.getObjValD "states").getArr?).toOption.getD #[]
    let draft' := (draft.setObjVal! "transitions" (Json.arr ts'.toArray)).setObjVal! "states" (Json.arr (sts.push (Json.str unreachable)))
    let mut proves : Array Bool := #[]
    for (_, f) in criteria do
      match SessionCtl.checkDraft p.name draft' (Json.str f) b with
      | .ok a => proves := proves.push (get a "verdict" == "proved")
      | .error e => throw s!"a strategy's model could not decide {f}: {e}"
    table := table.push (dropped, proves)
  let real (s : List Nat) : Bool := table.any fun (_, pr) => s.all (pr[·]!)
  -- the witness that drops the fewest transitions: the least the system must give up
  let witness (s : List Nat) : Option (List Nat) :=
    (table.filter fun (_, pr) => s.all (pr[·]!)).foldl (fun (best : Option (List Nat)) (d, _) =>
      match best with
      | some b => if d.length < b.length then some d else best
      | none => some d) none
  let say (dropped : List Nat) : Json := Json.arr (dropped.toArray.map fun i =>
    Json.mkObj [("state", Json.str (get ts[i]! "src")), ("role", Json.str (get ts[i]! "from")), ("drops", Json.str (get ts[i]! "message"))])
  let words (dropped : List Nat) : String :=
    if dropped.isEmpty then "dropping nothing" else
    "never sending " ++ ", ".intercalate (dropped.map fun i => s!"{get ts[i]! "message"} at {get ts[i]! "src"}")
  let ids := criteria.map (·.1)
  let all := List.range criteria.length
  -- disjoint cores, each by deletion from what the cores before it left
  let mut cores : List (List Nat) := []
  let mut left := all
  while !real left do
    let c := shrink real left
    cores := cores ++ [c]
    left := left.filter (!c.contains ·)
  let alone := all.map fun i =>
    match witness [i] with
    | some d => Json.mkObj [("id", Json.str ids[i]!), ("realizable", Json.bool true), ("strategy", say d), ("how", Json.str (words d))]
    | none => Json.mkObj [("id", Json.str ids[i]!), ("realizable", Json.bool false)]
  let sysWords := " and ".intercalate players
  let findings := cores.map fun c =>
    if c.length == 1 then s!"criterion {ids[c[0]!]!} cannot be made to hold by {sysWords}: the environment's choices defeat it whatever {sysWords} keeps"
    else s!"criteria {", ".intercalate (c.map (ids[·]!))} conflict: no choice {sysWords} can make satisfies them together, though each smaller set can be"
  let strat := witness all
  let reading := match strat with
    | some d => s!"realizable by {sysWords}: {if criteria.length == 1 then "its one criterion holds" else s!"all {criteria.length} criteria hold"} by {words d} ({count} strateg{if count == 1 then "y" else "ies"} searched)"
    | none => s!"not realizable by {sysWords}: " ++ (if cores.length == 1 then "1 core, minimal; another may share its criteria"
        else s!"{cores.length} cores, each minimal and disjoint from the others; another may share their criteria") ++ s!" ({count} strateg{if count == 1 then "y" else "ies"} searched)"
  return (Json.mkObj (base ++ [("cut", Json.bool false), ("realizable", Json.bool strat.isSome),
    ("cores", toJson (cores.map fun c => c.map (ids[·]!))), ("alone", Json.arr alone.toArray),
    ("strategy", match strat with | some d => say d | none => Json.null), ("reading", Json.str reading)]), findings)

end LeanFM.SpecGame
