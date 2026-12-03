import LeanFM.SessionTools

/-! session_actor (selfhost.session.actor): one role's view of a protocol, its projection, diagram, rows, calls, serves and OpenAPI.
Split from SessionTools so that file is not the whole of the session tools; the names stay in
LeanFM.SessionTools, and SessionTools/All.lean dispatches the tool. -/

namespace LeanFM.SessionTools

open Lean
open LeanFM.Session LeanFM.SessionCtl

/-! ## One role's view (selfhost.session.actor) -/

def rowJson (r : ActorView.Row) : Json :=
  Json.mkObj ([("label", Json.str r.label), ("direction", Json.str r.direction), ("peer", Json.str r.peer)] ++
    (match r.route with | some x => [("route", Json.str x)] | none => []) ++
    (match r.status with | some x => [("status", toJson x)] | none => []) ++
    (match r.field with | some x => [("field", toJson x)] | none => []))

/-- The protocol as one role sees it: its local type and typestate, a sequence diagram of only the
steps it takes part in (lifelines: the role and its peers), its messages with direction, peer, route,
status and payload field number, the HTTP interface it serves as OpenAPI, the routes it calls, and
the whole protocol's proto file (a role's payloads keep the whole protocol's field numbers). -/
def actor (args : Json) : Except String Json := do
  let p ← parseProtocol args
  let role ← match args.getObjVal? "role" with
    | .ok (.str r) => pure r
    | _ => throw s!"role is required: one of {", ".intercalate p.roles}"
  if !p.roles.contains role then throw s!"{role} is not a role of {p.name}; its roles are {", ".intercalate p.roles}"
  let projection := match p.global.project role with
    | .ok l => Json.mkObj [("local", l.render), ("typestate", l.typestate)]
    | .error e => Json.mkObj [("error", e)]
  let lanes := ActorView.lanes p.roles role p.global
  let model := (p.global.restrict role).diagramModel lanes s!"{p.name} as {role} sees it" (keys := p.keys)
  let rows := ActorView.rows p.global role p.labelHistory
  let labels := (p.global.messages.map (·.label)).eraseDups
  let proto := match Session.Types.proto p.types labels (Skeleton.snake p.name) p.labelHistory (mediaLabels p) with
    | .ok t => Json.str t
    | .error e => Json.mkObj [("error", e)]
  let (served, servedYaml) := match p.global.openApi p.name role p.types with
    | .ok (doc, _) => (doc, Json.str (yaml doc))
    | .error e => (Json.mkObj [("error", e)], Json.null)
  let sends := (rows.filter (·.direction == "sends")).length
  let receives := (rows.filter (·.direction == "receives")).length
  let evs := (rows.filter (·.direction == "event")).length
  let serves := (ActorView.serves rows).length
  let calls := ActorView.calls rows
  let peers := lanes.filter (· != role)
  let problem := (projection.getObjValAs? String "error").toOption
  let plural (n : Nat) (w : String) : String := s!"{n} {w}{if n == 1 then "" else "s"}"
  let reading := s!"{p.name} as {role} sees it: sends {plural sends "message"}, receives {receives}" ++
    (if evs == 0 then "" else s!", {plural evs "event"} of its own") ++
    s!"; serves {plural serves "route"}, calls {plural calls.length "route"}; peers: " ++
    (if peers.isEmpty then "none" else ", ".intercalate peers) ++
    (match problem with | some e => s!"; it has no local type: {e}" | none => "")
  return fitTo args <| Json.mkObj
    [ ("tool", "session_actor"), ("verdict", if problem.isSome then "issues" else "projected"), ("reading", reading)
    , ("name", p.name), ("role", Json.str role), ("roles", Json.arr (p.roles.map Json.str).toArray)
    , ("lean", p.lean), ("overlay", args.getObjValD "overlay")
    , ("lanes", Json.arr (lanes.map Json.str).toArray)
    , ("projection", projection)
    , ("messages", Json.arr (rows.map rowJson).toArray)
    , ("calls", Json.arr (calls.map rowJson).toArray)
    , ("openapi", served), ("openapiYaml", servedYaml)
    , ("proto", proto)
    , ("svg", model.svg (themeOf args))
    , ("diagram", modelJson model)
    , ("provenance", Json.mkObj
        [ ("question", Json.str s!"What does {role} send, receive and serve in {p.name}, and with whom?")
        , ("eventSource", "the protocol text")
        , ("reducer", "Global.restrict (the steps the role takes part in, in their frames), Global.project (the local type), ActorView.rows (messages with Types.payloadNumbers), Global.openApi")
        , ("unit", "messages and routes")
        , ("boundary", "the main protocol; nested sessions and included protocols in place") ]) ]

end LeanFM.SessionTools
