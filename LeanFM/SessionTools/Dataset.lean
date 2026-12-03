import LeanFM.SessionTools
import LeanFM.Session.Dataset

/-! session_dataset (selfhost.session.dataset): large datasets of generated sessions and how they distribute.
Split from SessionTools so that file is not the whole of the session tools; the names stay in
LeanFM.SessionTools, and SessionTools/All.lean dispatches the tool. -/

namespace LeanFM.SessionTools

open Lean
open LeanFM.Session LeanFM.SessionCtl

/-! ## Large datasets (selfhost.session.dataset) -/

def datasetStep (e : Event String) : Dataset.Step :=
  { label := e.label, src := e.src, dst := e.dst, isAct := e.isAct, time := e.time }

/-- Events grouped by session, sessions in order of first appearance. -/
def bySession (evs : Array (Event String)) : List (Nat × Array Dataset.Step) := Id.run do
  let mut order : Array Nat := #[]
  let mut groups : Std.HashMap Nat (Array Dataset.Step) := {}
  for e in evs do
    if !groups.contains e.session then order := order.push e.session
    groups := groups.insert e.session ((groups.getD e.session #[]).push (datasetStep e))
  return order.toList.map fun sid => (sid, groups.getD sid #[])

/-- Many generated sessions, summarized: path, message, role, length and duration distributions.
With a probability layer the sessions follow its exact weights (the chain for loops and rates, the
timed generator otherwise); without one each walk takes one allowed step or the end, equally likely,
and the answer says that these frequencies describe the walker, not the system. -/
def dataset (args : Json) : Except String Json := do
  let p ← parseProtocol args
  if !(p.global.issues p.roles).isEmpty then throw "fix protocol issues before generating a dataset (session_check lists them)"
  let seed ← natArg args "seed" 1 4294967295
  let maxSessions := CallLimits.get args "datasetSessions"
  let maxEvents := CallLimits.get args "datasetEvents"
  let sessionEvents := CallLimits.get args "sessionEvents"
  let sessions ← (natArg args "sessions" (min 1000 maxSessions) maxSessions).mapError (· ++ s!"; {CallLimits.raise "datasetSessions" maxSessions}")
  if sessions == 0 then throw s!"sessions must be 1 to {maxSessions}"
  let (acc, basis, timeUnit) ← match p.generative with
    | some layer =>
      if hasLoop layer.body then do
        let c ← Chain.analyse layer (solveAll := false)
        let mut acc : Dataset.Acc := {}
        for i in [0:sessions] do
          let g ← Chain.generate c (Dataset.sessionSeed seed i) 1 sessionEvents
          let ended := g.ended.any (·.2)
          if acc.events + g.events.size > maxEvents then
            throw s!"the dataset would exceed {maxEvents} events after {acc.sessions} sessions; ask for fewer sessions, or {CallLimits.raise "datasetEvents" maxEvents}"
          acc := acc.add { steps := g.events.map datasetStep, ended, truncated := !ended }
        pure (acc, "weighted", "ms")
      else do
        let gen ← match Generative.generate layer p.roles seed sessions maxEvents with
          | .ok g => pure g
          | .error e => throw (if e.startsWith "generative event limit"
              then s!"the dataset would exceed {maxEvents} events; ask for fewer sessions, or {CallLimits.raise "datasetEvents" maxEvents}" else e)
        let acc := (bySession gen.events).foldl (fun a (_, st) => a.add ({ steps := st, ended := true } : Dataset.Run)) ({} : Dataset.Acc)
        pure (acc, "weighted", "ms")
    | none => do
      let acc ← Dataset.walkCounts p.global seed sessions maxEvents maxSessions sessionEvents
      pure (acc, "walk", "steps")
  let sum := acc.summary timeUnit
  let n := acc.sessions
  let events := (sum.getObjValAs? Nat "events").toOption.getD 0
  let distinct := (sum.getObjValAs? Nat "distinctPaths").toOption.getD 0
  let top := match sum.getObjValD "paths" with
    | .arr a => match a[0]? with
      | some row => s!"; most common ({Dataset.decimal2 (((row.getObjValAs? Nat "count").toOption.getD 0) * 100) n}%): {(row.getObjValAs? String "path").toOption.getD ""}"
      | none => ""
    | _ => ""
  let basisText := if basis == "weighted"
    then "sessions follow the protocol's probability layer, so frequencies estimate its stated probabilities"
    else "the protocol states no probabilities: each walk took one allowed step or the end, equally likely, so these frequencies describe the walker, not the system"
  let notEnded := n - ((sum.getObjValAs? Nat "ended").toOption.getD 0)
  let endNote := if notEnded == 0 then "" else s!"; {notEnded} did not end (cut at the event limit or stuck)"
  let pathsNote := match sum.getObjValAs? String "pathsNote" with | .ok t => if t.isEmpty then "" else s!" ({t})" | .error _ => ""
  return fitTo args <| (sum.mergeObj (Json.mkObj
    [ ("tool", "session_dataset"), ("verdict", "generated")
    , ("reading", s!"{p.name}: {n} sessions, {events} events (seed {seed}); {distinct} distinct paths{pathsNote}{if pathsNote.isEmpty then top else ""}{endNote}; {basisText}")
    , ("name", p.name), ("roles", Json.arr (p.roles.map Json.str).toArray)
    , ("lean", p.lean), ("overlay", args.getObjValD "overlay")
    , ("seed", seed), ("basis", Json.str basis)
    , ("provenance", Json.mkObj
        [ ("prompt", Json.str s!"session_dataset sessions={sessions} seed={seed}")
        , ("question", Json.str s!"How are {sessions} generated sessions of {p.name} distributed over paths, messages, roles, lengths and durations?")
        , ("eventSource", Json.str (if basis == "weighted" then "the probability layer's generator (Chain.generate for loops and rates, Generative.generate otherwise), seeded"
            else "Dataset.walk: Conform.nextOf and Conform.step from the start, one allowed step or the end chosen uniformly by the seeded generator"))
        , ("reducer", "group by session; count paths (labels in order), messages (label, sender, receiver), sessions containing each message, messages sent and received per role, events per session, and session duration")
        , ("unit", Json.str s!"sessions; events; duration in {timeUnit}")
        , ("boundary", Json.str s!"{n} generated sessions, at most {sessionEvents} events each and {maxEvents} in all; the top {Dataset.maxPaths} paths and {Dataset.maxRows} messages listed, the rest counted") ]) ]))

end LeanFM.SessionTools
