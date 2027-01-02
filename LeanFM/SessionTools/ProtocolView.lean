import LeanFM.SessionTools
import LeanFM.Session.Load
import LeanFM.Session.Deadlines
import LeanFM.Session.Coverage
import LeanFM.Drawing.Chart
import LeanFM.SessionTools.Offer
import LeanFM.Session.RoleStates

/-! protocol_view's runs (clauses selfhost.mcp.protocol-view, selfhost.session.load,
selfhost.session.deadlines, selfhost.requirements.handled): a run through the roles as queues, its
service times and rate measured from a log, each eventually's deadline, and the answer that puts a
protocol's text beside the drawing of one part with the run's events, load, timeline and deadlines.
Split from SessionTools so that file is not the whole of the session tools; the names stay in
LeanFM.SessionTools. -/

namespace LeanFM.SessionTools

open Lean
open LeanFM.Session LeanFM.SessionCtl

/-- A run through the roles as queues (selfhost.session.load): the run's parameters checked against
the protocol, then Load.run over the generated events. Answers the result, the service times, the
capacities and whether the rate is the default. -/
def loadOf (args : Json) (p : Protocol) (parsed : Text.Parsed) (nodes : Array Outline.Node) (evs : List Json) (msTimes : Bool := true)
    (measured : List (String × Float) := []) :
    Except String (Session.Load.Result × List (String × Float) × List (String × Nat) × Bool) := do
  let str (e : Json) (f : String) : String := match e.getObjValD f with
    | .str t => t | .null => "" | j => j.compress
  let labels := (Outline.labelLines nodes 0).map (·.1)
  let service ← match args.getObjVal? "service" with
    | .error _ => pure []
    | .ok (.obj kvs) => kvs.toList.mapM fun (label, v) => do
        if !labels.contains label then throw s!"service names {label}, which is not a message or event of {p.name}; its labels are {", ".intercalate labels}"
        let some t := (match v with | .str t => Session.Load.durationMs? t | _ => none)
          | throw s!"the service time of {label} must be a duration such as \"20 ms\" or \"1.5 seconds\", not {v.compress}"
        pure (label, t)
    | .ok v => throw s!"service must be an object of label to duration, such as {"{"}\"Request\": \"20 ms\"}, not {v.compress}"
  let given ← match args.getObjVal? "capacity" with
    | .error _ => pure []
    | .ok (.obj kvs) => kvs.toList.mapM fun (role, v) => do
        if !p.roles.contains role then throw s!"capacity names {role}, which is not a role of {p.name}; its roles are {", ".intercalate p.roles}"
        let .ok (n : Nat) := fromJson? v | throw s!"the capacity of {role} must be a whole number of waiting messages, not {v.compress}"
        pure (role, n)
    | .ok v => throw s!"capacity must be an object of role to whole number, not {v.compress}"
  let capacity := p.roles.map fun r => (r, (given.lookup r).getD ((parsed.buffers.lookup r).getD 0))
  -- a measured service time fills a label given none (selfhost.session.load)
  let service := service ++ measured.filter fun (l, _) => (service.lookup l).isNone
  let rate ← match args.getObjVal? "rate" with
    | .error _ => pure none
    | .ok (.num n) => if n.toFloat > 0 then pure (some n.toFloat) else throw s!"rate must be a positive number of sessions per second, not {n}"
    | .ok v => throw s!"rate must be a positive number of sessions per second, not {v.compress}"
  let seed := (args.getObjValAs? Nat "seed").toOption.getD 1
  let lev : Array Session.Load.Ev := evs.toArray.map fun e =>
    let act := (e.getObjValAs? Bool "act").toOption.getD false
    { id := (e.getObjValAs? Nat "id").toOption.getD 0, session := (e.getObjValAs? Nat "session").toOption.getD 0
      prior := ((e.getObjValD "prior").getArr?.toOption.getD #[]).toList.filterMap (·.getNat?.toOption)
      -- generated times are ms only with a probability or time layer; otherwise they are steps
      time := if msTimes then ((e.getObjValAs? Nat "time").toOption.getD 0).toFloat else 0
      role := if act then str e "src" else str e "dst", label := str e "label" }
  return (Session.Load.run lev p.roles { capacity, service, rate, seed }, service, capacity, rate.isNone)

/-- A run's events as the deadlines read them: each event's send time, in a simulated run when its
sender emits it under load (its ready time) on the run's one clock, in a recorded log its sentAt or
ts with the process that wrote it; so a latency is the receiver's handling of the cause either way. -/
def deadlineEvents (evs : List Json) (load : Option Session.Load.Result) : Array Session.Deadlines.Ev :=
  evs.toArray.zipIdx.map fun (e, i) =>
    let id := (e.getObjValAs? Nat "id").toOption.getD 0
    let time : Option Float := match load with
      -- its send: when its sender emits it, as a log's send time records it
      | some r => (r.done.find? (·.id == id)).map (·.ready)
      | none => ((e.getObjValAs? String "sentAt").toOption.bind String.toNat?).map fun ns => ns.toFloat / 1000000
    { index := i + 1, id, label := (e.getObjValAs? String "label").toOption.getD ""
      cause := (e.getObjValAs? Nat "cause").toOption, time
      writer := (e.getObjValAs? String "writer").toOption.getD ""
      session := match e.getObjValD "session" with | .str t => t | j => j.compress }

/-- Each label's service time measured from a log (selfhost.session.load): the median, over the
log's occurrences on one writer's clock, of the time from a message to the message its receiver sends
naming it as cause; with the number of occurrences behind each. -/
def measureService (evs : List Json) : List (String × Float × Nat) := Id.run do
  let des := deadlineEvents evs none
  let byId : Std.HashMap Nat (Session.Deadlines.Ev × Json) :=
    (des.zip evs.toArray).foldl (fun m (d, j) => m.insert d.id (d, j)) {}
  let mut samples : List (String × Array Float) := []
  for (d, j) in des.zip evs.toArray do
    let some c := d.cause | continue
    let some (cd, cj) := byId.get? c | continue
    -- the answer is sent by the cause's receiver, on the same clock
    if (j.getObjValAs? String "src").toOption != (cj.getObjValAs? String "dst").toOption || d.writer != cd.writer then continue
    let (some t, some u) := (d.time, cd.time) | continue
    samples := (cd.label, ((samples.lookup cd.label).getD #[]).push (t - u)) :: samples.filter (·.1 != cd.label)
  return samples.reverse.map fun (l, xs) => (l, Session.Load.quantile (xs.qsort (· < ·)) 0.5, xs.size)

/-- The rate a log's sessions arrived at (selfhost.session.load): its sessions less one over the
time from the first one's start to the last one's, in sessions per second, with how many sessions
and over how many seconds; none for fewer than two sessions or no time between their starts. -/
def measureRate (evs : List Json) : Option (Float × Nat × Float) := Id.run do
  let mut starts : List (String × Float) := []
  for d in deadlineEvents evs none do
    if let some t := d.time then
      match starts.lookup d.session with
      | some u => if t < u then starts := (d.session, t) :: starts.filter (·.1 != d.session)
      | none => starts := (d.session, t) :: starts
  let ts := starts.map (·.2)
  if ts.length < 2 then return none
  let span := (ts.foldl max 0 - ts.foldl min (ts.head?.getD 0)) / 1000
  if span ≤ 0 then return none
  return some ((ts.length - 1).toFloat / span, ts.length, span)

/-- What a run costs to make, kept for a protocol, source and parameters (selfhost.session.load):
the run's answer and events, the load run (simulated), the events the deadlines read, and the
simulated run the expected deadlines come from. -/
structure RunCtx where
  run : Json
  evs : List Json
  load : Option (Session.Load.Result × List (String × Float) × List (String × Nat) × Bool)
  runEvs : Array Session.Deadlines.Ev
  simEvs : Array Session.Deadlines.Ev
  simLoad : Option Session.Load.Result
  measured : List (String × Float × Nat)
  /-- the rate measured from the log, with its sessions and seconds, when it set the run's rate -/
  measuredRate : Option (Float × Nat × Float) := none
  sessionsWanted : Nat
  deriving Inhabited

def runContext (args : Json) (source : String) (p : Protocol) (parsed : Text.Parsed) (nodes : Array Outline.Node) : Except String RunCtx := do
  -- a run's parameters (selfhost.session.load): any of them asks for many sessions through queues
  let loadKeys := ["service", "capacity", "rate", "sessions", "measured"]
  let loadGiven := loadKeys.any fun key => (args.getObjVal? key).isOk
  let sessionsWanted := (args.getObjValAs? Nat "sessions").toOption.getD (if loadGiven then 100 else 1)
  let measuring := args.getObjValD "measured" == Json.bool true
  let needLog := source == "actual" || measuring
  -- a named log the server could not read (selfhost.mcp.protocol-view)
  if let .ok (.str why) := args.getObjVal? "logUnread" then if needLog then throw why
  if needLog && !(args.getObjVal? "log").isOk then
    throw "a recorded log is read from a project's server log: name it with serverLog, such as serve for LeanFM's own protocol"
  -- every event of the window, not the first ones an answer to a client is cut to: the window is
  -- already bounded by logEvents (selfhost.session.deadlines)
  let whole := args.setObjVal! "limits" ((match args.getObjValD "limits" with
    | .obj kvs => Json.obj kvs | _ => Json.mkObj []).setObjVal! "resultChars" (toJson (1099511627776 : Nat)))
  let logRun ← if needLog then some <$> conform whole else pure none
  let measured := match logRun, measuring with
    | some r, true => measureService ((r.getObjValD "events").getArr?.toOption.getD #[]).toList
    | _, _ => []
  let ms := measured.map fun (l, t, _) => (l, t)
  -- with measured and no rate, the log's own arrival rate
  let measuredRate := match logRun, measuring, (args.getObjVal? "rate").isOk with
    | some r, true, false => measureRate ((r.getObjValD "events").getArr?.toOption.getD #[]).toList
    | _, _, _ => none
  let args := match measuredRate with
    | some (rate, _, _) => args.setObjVal! "rate" (toJson rate)
    | none => args
  -- with measured, the choices too: each label's count in the log weights the branches it starts
  let args := match logRun, measuring with
    | some r, true =>
      let labels := ((r.getObjValD "events").getArr?.toOption.getD #[]).toList.filterMap fun e => (e.getObjValAs? String "label").toOption
      let counts := labels.eraseDups.map fun l => (l, toJson (labels.filter (· == l)).length)
      args.setObjVal! "branchWeights" (Json.mkObj counts)
    | _, _ => args
  let simulated (n : Nat) : Except String Json :=
    simulateFull (((args.setObjVal! "instances" (toJson n)).setObjVal! "seed" ((args.getObjVal? "seed").toOption.getD (toJson (1 : Nat)))).setObjVal! "conversations" (Json.bool true))
  let run ← match source, logRun with
    | "actual", some r => pure r
    | _, _ => simulated sessionsWanted
  let evs := ((run.getObjValD "events").getArr?.toOption.getD #[]).toList
  let load ← if source != "simulated" then pure none else some <$> loadOf args p parsed nodes evs (run.getObjValD "timeUnit" == Json.str "ms") ms
  let runEvs := deadlineEvents evs (load.map (·.1))
  -- the expected deadlines come from a simulated run: this one, or one made for a recorded log
  let (simEvs, simLoad) ← if source == "simulated" then pure (runEvs, load.map (·.1)) else do
    let sim ← simulated ((args.getObjValAs? Nat "sessions").toOption.getD 100)
    let sevs := ((sim.getObjValD "events").getArr?.toOption.getD #[]).toList
    let (r, _, _, _) ← loadOf args p parsed nodes sevs (sim.getObjValD "timeUnit" == Json.str "ms") ms
    pure (deadlineEvents sevs (some r), some r)
  return { run, evs, load, runEvs, simEvs, simLoad, measured, measuredRate, sessionsWanted }

/-- Whether a run's deadlines say nothing but that nothing takes time, from each row's deadline
source: only a simulated run, whose own latencies are then all 0; a recorded log's are measured,
whatever a simulation expects (selfhost.session.load). -/
def deadlinesUntimed (source : String) (froms : List String) : Bool :=
  source == "simulated" && froms.any (·.startsWith "no expected deadline: nothing on its path takes time") && froms.all (·.startsWith "no ")

/-- Each cause pair answered in the part, with its latency, its deadline (declared by an obligation,
or expected: the 95th percentile of a simulated run with the same parameters) and its late
occurrences (selfhost.session.deadlines). -/
def deadlinesOf (p : Protocol) (parsed : Text.Parsed) (lines : List (String × Nat)) (source : String) (ctx : RunCtx) : Json := Id.run do
  let m := Session.Load.ms
  let runEvs := ctx.runEvs
  let simEvs := ctx.simEvs
  let simLoad := ctx.simLoad
  let pairs := (Session.Deadlines.pairs runEvs).filter fun x => (lines.lookup x.answer).isSome
  let declared := Session.Deadlines.declared parsed.body
  let expectedFrom := if source == "simulated" then pairs else Session.Deadlines.pairs simEvs
  let at_ := match simLoad with
    | some r => s!"{r.sessions} simulated sessions at {Session.Load.sig3 r.rate} per second"
    | none => "a simulated run"
  -- the requirements map's leads-tos over the main protocol, when A or an answer is in the part
  let reqs : List (String × String × List String) := match Text.readMaps p.lean with
    | .ok (_, acc) => (acc.reqMap.getD #[]).toList.filterMap fun (key, ptr) => match ptr with
      | .formula name sx | .allowing name sx _ _ => if name != p.name then none else (Session.Deadlines.leadsTo? sx).bind fun (a, bs) =>
          if (a :: bs).any (fun l => (lines.lookup l).isSome) then some (key, a, bs) else none
      | _ => none
    | .error _ => []
  let reqPairs := reqs.map fun (key, a, bs) => (key, Session.Deadlines.follows runEvs a bs, Session.Deadlines.follows simEvs a bs)
  -- a simulated run's own percentile is proposed, never checked against that run (selfhost.session.deadlines)
  let ownRun := source == "simulated"
  let rowOf (x : Session.Deadlines.Pair) (dec : Option Session.Deadlines.Declared) (expected : Option Float) (extra : List (String × Json)) : Json :=
    let (deadline, from_) : Option Float × String := match dec, expected with
      | some d, _ => (some d.withinMs.toFloat, s!"declared by obligation {d.name}")
      | none, some e => if e <= 0 then (none, "no expected deadline: nothing on its path takes time in the simulated run; give service times")
          else if ownRun then (none, s!"proposed: the 95th percentile of this run ({at_}); declare an obligation to check against one")
          else (some e, s!"expected: the 95th percentile of {at_}")
      | none, none => (none, "no occurrence in a simulated run to expect a deadline from")
    let proposed : List (String × Json) := match dec, expected with
      | none, some e => if ownRun && e > 0 then [("proposed", Json.str s!"{m e} ms")] else []
      | _, _ => []
    let st := Session.Deadlines.stats x
    let lateOnes := match deadline with | some d => Session.Deadlines.late x d | none => #[]
    Json.mkObj (extra ++
      [ ("cause", Json.str x.cause), ("answer", Json.str x.answer), ("count", toJson x.occs.size), ("unmeasured", toJson x.unmeasured) ] ++
      (match st with
        | some s => [("latency", Json.mkObj [("mean", Json.str (m s.mean)), ("median", Json.str (m s.median)), ("p95", Json.str (m s.p95)), ("max", Json.str (m s.max)), ("unit", "ms")])]
        | none => []) ++
      (match deadline, st with
        | some d, some _ => [("deadline", Json.str s!"{m d} ms"), ("lateCount", toJson lateOnes.size),
            ("late", Json.arr ((lateOnes.toList.take 50).map fun o => Json.mkObj [("cause", toJson o.causeAt), ("answer", toJson o.answerAt), ("ms", Json.str (m o.ms))]).toArray)]
        | _, _ => []) ++
      proposed ++ [("deadlineFrom", Json.str from_)])
  let reqRows := reqPairs.map fun (key, x, sx) => rowOf x none ((Session.Deadlines.stats sx).map (·.p95)) [("requirement", Json.str key)]
  let rows := pairs.toList.map fun x =>
    let dec := declared.find? fun d => d.cause == x.cause && d.answer == x.answer
    let expected := (expectedFrom.find? fun y => y.cause == x.cause && y.answer == x.answer).bind Session.Deadlines.stats |>.map (·.p95)
    rowOf x dec expected []
  let rows := rows ++ reqRows
  let lateTotal := rows.foldl (fun a r => a + ((r.getObjValAs? Nat "lateCount").toOption.getD 0)) 0
  -- nothing takes time on any path: one line, not a row per eventually saying so (selfhost.session.load)
  let froms := rows.map fun r => (r.getObjValAs? String "deadlineFrom").toOption.getD ""
  let untimed := deadlinesUntimed source froms
  return Json.mkObj
    [ ("pairs", Json.arr rows.toArray)
    , ("untimed", Json.bool untimed)
    , ("reading", Json.str (if untimed then s!"{rows.length} eventuall{if rows.length == 1 then "y" else "ies"} answered in the part, each at once: nothing takes time in this run, so none has a deadline to meet"
        else s!"{rows.length} eventuall{if rows.length == 1 then "y" else "ies"} answered in the part; {lateTotal} occurrence{if lateTotal == 1 then "" else "s"} past {if lateTotal == 1 then "its" else "their"} deadline"))
    , ("provenance", Json.mkObj
        [ ("question", "Once a cause is sent, how long until its answer, and how often is that past its deadline?")
        , ("eventSource", Json.str (if source == "simulated" then "the simulated run under its parameters" else "the recorded log's send times, one process's clock at a time"))
        , ("reducer", "Deadlines.pairs: each event naming a cause, its time minus its cause's; Deadlines.declared from the obligations; expected deadlines from the 95th percentile of a simulated run")
        , ("unit", "ms; occurrences")
        , ("boundary", "cause pairs whose answer is a message or event of the selected part, and the requirements map's leads-tos over the main protocol touching it") ]) ]

/-- The money a run moves (selfhost.session.load): each role's net per unit, received less paid, per
session; null when no event moves an amount. -/
def moneyJson (evs : List Json) (sessions : Nat) : Json := Id.run do
  let moves := evs.flatMap fun e => ((e.getObjValD "amounts").getArr?.toOption.getD #[]).toList.filterMap fun a =>
    match a.getObjValAs? String "from", a.getObjValAs? String "to", a.getObjValAs? String "unit", (a.getObjValD "quantity").getNum? with
    | .ok f, .ok t, .ok u, .ok q => some (f, t, u, q.toFloat)
    | _, _, _, _ => none
  if moves.isEmpty || sessions == 0 then return Json.null
  let n := sessions.toFloat
  let units := (moves.map (·.2.2.1)).eraseDups
  let roles := (moves.flatMap fun (f, t, _, _) => [f, t]).eraseDups
  let net (r u : String) : Float := moves.foldl (fun acc (f, t, v, q) =>
    if v != u then acc else acc + (if t == r then q else 0) - (if f == r then q else 0)) 0
  let rows := units.flatMap fun u => roles.map fun r => (r, u, net r u / n)
  let moved (u : String) : Float := (moves.filter (·.2.2.1 == u)).foldl (fun a (_, _, _, q) => a + q) 0 / n
  let fmt (x : Float) : String := (if x > 0 then "+" else "") ++ Session.Load.sig3 x
  return Json.mkObj [
    ("nets", Json.arr (rows.toArray.map fun (r, u, x) => Json.mkObj [("role", Json.str r), ("unit", Json.str u), ("perSession", toJson x)])),
    ("reading", Json.str (s!"money per session, over {sessions} sessions: " ++ "; ".intercalate (units.map fun u =>
      ", ".intercalate ((rows.filter (·.2.1 == u)).map fun (r, _, x) => s!"{r} {fmt x} {u}") ++ s!" ({Session.Load.sig3 (moved u)} {u} moved)")))]

/-- The run's timeline (selfhost.session.load): a row per role, a bar per message served, for the
first sessions up to 200 bars; when the bars cover under a tenth of the span, the idle stretches
longer than a fiftieth of it are drawn shortened, and the title says how many. -/
def timelineJson (args : Json) (r : Session.Load.Result) : Json := Id.run do
  let (bars, shown) := Session.Load.timeline r.evs r.done
  let ivs := bars.toList.map fun b => (b.ready, b.finish)
  let t0 := (ivs.map (·.1)).foldl min ((ivs.head?.map (·.1)).getD 0)
  let t1 := (ivs.map (·.2)).foldl max ((ivs.head?.map (·.2)).getD 0)
  let span := t1 - t0
  -- no time passes: every bar would be a point at 0, so nothing is drawn (selfhost.session.load)
  if span <= 0 then
    return Json.mkObj [("sessions", toJson shown), ("bars", toJson bars.size), ("shortened", toJson (0 : Nat)),
      ("reading", Json.str s!"no time passes in this run: its {bars.size} messages are each served at once, so there is no timeline to draw")]
  let idle := (Drawing.Chart.idleGaps ivs 0).foldl (fun a (g0, g1) => a + (g1 - g0)) 0
  let compress := span > 0 && span - idle < span / 10
  let over := span / 50
  let shortened := if compress then (Drawing.Chart.idleGaps ivs over).length else 0
  let title := s!"Timeline: {shown} of {r.sessions} sessions"
  let spec := Json.mkObj (([("kind", Json.str "gantt"), ("unit", Json.str "ms from the first session's start"), ("title", Json.str title),
    ("data", Json.arr (bars.map fun b => Json.mkObj [("row", Json.str b.role), ("group", Json.str s!"session {b.session}"),
      ("label", Json.str b.label), ("ready", Json.mkObj [("value", toJson b.ready)]), ("start", Json.mkObj [("value", toJson b.start)]), ("end", Json.mkObj [("value", toJson b.finish)])]))] : List (String × Json)) ++
    (if compress then [("gapsOver", toJson over)] else []))
  return Json.mkObj [("sessions", toJson shown), ("bars", toJson bars.size), ("shortened", toJson shortened),
    ("reading", Json.str (s!"the first {shown} of {r.sessions} sessions, {bars.size} messages served: a row per role, a bar from each message's start to its finish, a thin line while it waited" ++
      (if shortened > 0 then s!"; {shortened} idle stretches longer than {Session.Load.ms over} ms drawn shortened, each marked with a break" else ""))),
    ("svg", Json.str (Drawing.Chart.svg spec (match themeOf args with | .dark => true | _ => false)))]

/-- A recorded run's measured timeline (selfhost.session.deadlines): a row per role, a bar for each
of the part's answers from its cause's send to its own on the answering role's row, only where one
writer wrote both, as the deadlines count a latency; the part's first 20 sessions, numbered by first appearance. -/
def measuredTimelineJson (args : Json) (mine : List Json) (runEvs : Array Session.Deadlines.Ev) : Json := Id.run do
  let byId : Std.HashMap Nat Session.Deadlines.Ev := runEvs.foldl (fun m e => m.insert e.id e) {}
  let sessionsAll := (mine.map fun e => (e.getObjValAs? String "session").toOption.getD "").eraseDups
  let shown := sessionsAll.take 20
  let bars := mine.filterMap fun e => do
    let id ← (e.getObjValAs? Nat "id").toOption
    let ev ← byId.get? id
    let c ← ev.cause.bind byId.get?
    let (t0, t1) ← match c.time, ev.time with | some a, some b => some (a, b) | _, _ => none
    -- one clock, as the deadlines count it: the same writer (a log naming none is one writer's)
    guard (c.writer == ev.writer && t0 ≤ t1)
    let n ← shown.idxOf? ev.session
    pure ((e.getObjValAs? String "src").toOption.getD "", n + 1, ev.label, t0, t1)
  if bars.isEmpty then
    return Json.mkObj [("bars", toJson (0 : Nat)),
      ("reading", Json.str "no answer in the part has its cause written by the same process, so there is no measured timeline to draw")]
  let origin := bars.foldl (fun a (_, _, _, t, _) => min a t) (bars.head!.2.2.2.1)
  -- a log spans hours between sessions: idle stretches over a fiftieth of the busy time are shortened
  let ivs := bars.map fun (_, _, _, t0, t1) => (t0 - origin, t1 - origin)
  let span := ivs.foldl (fun a (_, t) => max a t) 0
  let idle := (Drawing.Chart.idleGaps ivs 0).foldl (fun a (g0, g1) => a + (g1 - g0)) 0
  let over := max ((span - idle) / 50) 1
  let shortened := if span - idle < span / 10 then (Drawing.Chart.idleGaps ivs over).length else 0
  let title := s!"Measured timeline: {shown.length} of {sessionsAll.length} sessions"
  let spec := Json.mkObj ((if shortened > 0 then [("gapsOver", toJson over)] else []) ++ [("kind", Json.str "gantt"), ("unit", Json.str "ms from the first cause"), ("title", Json.str title),
    ("data", Json.arr (bars.toArray.map fun (role, n, label, t0, t1) => Json.mkObj [("row", Json.str role), ("group", Json.str s!"session {n}"),
      ("label", Json.str label), ("ready", Json.mkObj [("value", toJson (t0 - origin))]), ("start", Json.mkObj [("value", toJson (t0 - origin))]),
      ("end", Json.mkObj [("value", toJson (t1 - origin))])]))])
  return Json.mkObj [("bars", toJson bars.length), ("sessions", toJson shown.length), ("shortened", toJson shortened),
    ("reading", Json.str (s!"the first {shown.length} of {sessionsAll.length} sessions, {bars.length} answers measured: a row per role, a bar from each cause's send to the answer's, on the answering role's row" ++
      (if shortened > 0 then s!"; {shortened} idle stretches longer than {Session.Load.ms over} ms drawn shortened, each marked with a break" else ""))),
    ("svg", Json.str (Drawing.Chart.svg spec (match themeOf args with | .dark => true | _ => false)))]

/-- The load curve's answer (selfhost.session.load): the same sessions at 20 to 120 percent of the
capacity, the points, a reading and the 95th percentile drawn against the offered rate; null when
nothing takes time. -/
def curveJson (args : Json) (roles : List String) (r : Session.Load.Result) (service : List (String × Float))
    (capacity : List (String × Nat)) : Json := Id.run do
  let m := Session.Load.ms
  let pts := Session.Load.curve r.evs roles { capacity, service, rate := none, seed := (args.getObjValAs? Nat "seed").toOption.getD 1 } r.capacity
  if pts.isEmpty then return Json.null
  -- seconds when the latencies run to tens of seconds, so the axis labels stay short
  let secs := pts.any (·.2.2 ≥ 10000)
  let yv (y : Float) : Float := if secs then y / 1000 else y
  let spec := Json.mkObj [("kind", "xy"), ("title", Json.str "95th percentile latency against the offered rate"),
    ("xunit", "sessions per second offered"), ("yunit", Json.str (if secs then "s, 95th percentile" else "ms, 95th percentile")),
    ("yFromZero", Json.bool true),
    ("data", Json.arr (pts.toArray.map fun (x, _, y) => Json.mkObj [("x", Json.mkObj [("value", toJson x)]), ("y", Json.mkObj [("value", toJson (yv y))])]))]
  let lo := (pts.head?.map (·.2.2)).getD 0
  let hi := (pts.getLast?.map (·.2.2)).getD 0
  return Json.mkObj [("points", Json.arr (pts.toArray.map fun (x, t, y) => Json.mkObj
      [("rate", Json.str (Session.Load.sig3 x)), ("throughput", Json.str (Session.Load.sig3 t)), ("p95", Json.str s!"{m y} ms")])),
    ("reading", Json.str s!"the same {r.sessions} sessions at 20 to 120 percent of the capacity ({Session.Load.sig3 r.capacity} per second): 95th percentile {m lo} ms at the lowest rate, {m hi} ms at the highest"),
    ("svg", Json.str (Drawing.Chart.svg spec (match themeOf args with | .dark => true | _ => false)))]

/-- The marks of the file's requirement entries in its text (selfhost.mcp.protocol-view.requirement-marks):
each checked row of the file (given by the server as _requirements) whose sentence starts a line as
"sentence" =>, with that line, its kind, standing, verdict and reading, and for a satisfies entry of a
protocol the list's allows entries hold an assumption for, those entries' sentences. -/
def requirementMarks (text : String) (reqs : Array Json) : Json := Id.run do
  let g (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
  let lines := text.splitOn "\n"
  let lineOf (id : String) : Option Nat :=
    let needle := "\"" ++ id ++ "\" =>"
    (lines.zipIdx.find? fun (l, _) => l.trimAsciiStart.toString.startsWith needle).map (·.2 + 1)
  let allows := reqs.filter (g · "kind" == "allows")
  let mut marks : Array Json := #[]
  for r in reqs do
    let id := g r "id"
    let some line := lineOf id | continue
    let under := if ["formula", "allowing"].contains (g r "kind") then
        (allows.filter (g · "name" == g r "name")).toList.map (g · "id") else []
    marks := marks.push (Json.mkObj
      [ ("id", Json.str id), ("line", toJson line), ("kind", Json.str (g r "kind")), ("protocol", Json.str (g r "name"))
      , ("standing", Json.str (g r "standing")), ("verdict", Json.str (g r "verdict")), ("reading", Json.str (g r "reading"))
      , ("under", toJson under) ])
  let n := marks.size
  let assumed := (marks.filter fun m => (m.getObjValD "under") != Json.arr #[]).size
  return Json.mkObj [("marks", Json.arr marks),
    ("reading", Json.str s!"{n} requirement entr{if n == 1 then "y" else "ies"} marked in the text{if assumed == 0 then "" else s!", {assumed} checked under an assumption of the list"}")]

/-- A machine drawn as an SVG in the theme by LeanFM's layered layout, top to bottom
(selfhost.session.layout): rounded boxes named `names`, a double border where `doubled`, the box
`strong` outlined thicker, a box dashed where `dashed`, a step dashed where `stepDashed` and named
where `stepLabels` is not empty; a step back up curves out to the right of both boxes, a step to
itself loops out of its box's right side, and steps between the same two boxes bow apart. -/
def machineSvg (names : Array String) (edges : Array Session.Layout.Edge) (doubled dashed : Array Bool)
    (stepDashed : Array Bool) (strong : Option Nat) (t : DiagramTheme) (stepLabels : Array String := #[])
    (marks : Array (Nat × Nat) := #[]) (layoutNames : Array String := #[]) (byDistance : Bool := false) : String := Id.run do
  let r := Session.Layout.layout (if layoutNames.size == names.size then layoutNames else names) edges 0 (byDistance := byDistance)
  let esc := diagramEscape
  let f (x : Float) : String := toString ((x * 10).round / 10)
  let pad := 40.0
  let mut parts : Array String := #[]
  -- which way each step's line heads, and whether it shares its box with another step: for staggering
  let heads := (List.range edges.size).toArray.map fun k =>
    let pts := r.routes[k]!
    if pts.size ≥ 2 then decide (pts[pts.size - 1]!.1 < pts[0]!.1 - 1) else false
  let alone := (List.range edges.size).toArray.map fun k =>
    (List.range edges.size).all fun j => j == k || edges[j]!.src != edges[k]!.src || edges[j]!.dst != edges[k]!.dst
  for k in [0:edges.size] do
    let e := edges[k]!
    let pts := r.routes[k]!.map fun (x, y) => (x, y + pad)
    -- named steps leaving this box on the same side, unbowed: their names are staggered along the lines
    let side := (List.range edges.size).filter fun j =>
      edges[j]!.src == e.src && edges[j]!.src != edges[j]!.dst && alone[j]! && heads[j]! == heads[k]! &&
        stepLabels.getD j "" != ""
    let along := if side.length ≤ 1 || !(side.contains k) then 0.5
      else 0.3 + 0.4 * (side.idxOf k).toFloat / (side.length.toFloat - 1)
    -- the how-manyth step between these two boxes, and how many there are: bowed apart around the line
    let same := (List.range edges.size).filter fun j => edges[j]!.src == e.src && edges[j]!.dst == e.dst
    let nth := (same.idxOf k).toFloat
    let bend := (nth - (same.length.toFloat - 1) / 2) * 80
    let (mx, my, leftward) := if pts.size ≥ 2 then
        let (sx, sy) := pts[0]!
        let (tx, ty) := pts[pts.size - 1]!
        (sx + (tx - sx) * along + bend / 2, sy + (ty - sy) * along, tx < sx - 1)
      else ((0 : Float), (0 : Float), false)
    let d := if e.src == e.dst then
        let b := r.boxes[e.src]!
        let right := b.x + b.w / 2
        let cy := b.y + pad
        s!"M {f right} {f (cy - 8)} C {f (right + 34)} {f (cy - 22)} {f (right + 34)} {f (cy + 22)} {f right} {f (cy + 8)}"
      else if r.back[k]! && pts.size ≥ 2 then
        let (sx, sy) := pts[0]!
        let (tx, ty) := pts[pts.size - 1]!
        let side := max sx tx + 60
        s!"M {f sx} {f sy} C {f side} {f (sy - 20)} {f side} {f (ty + 20)} {f tx} {f ty}"
      else if pts.size == 2 && pts[0]!.2 == pts[1]!.2 then
        -- a step within a row (laid out by distance): an arc over the boxes heading right, under them heading left
        let (sx, sy) := pts[0]!
        let (tx, ty) := pts[1]!
        let up := if tx > sx then -28.0 else 28.0
        s!"M {f sx} {f sy} C {f sx} {f (sy + up)} {f tx} {f (ty + up)} {f tx} {f ty}"
      else if pts.size == 2 && same.length > 1 then
        let (sx, sy) := pts[0]!
        let (tx, ty) := pts[1]!
        s!"M {f sx} {f sy} Q {f ((sx + tx) / 2 + bend)} {f ((sy + ty) / 2)} {f tx} {f ty}"
      else
        "M " ++ " L ".intercalate (pts.toList.map fun (x, y) => s!"{f x} {f y}")
    let label := stepLabels.getD k ""
    if label != "" && e.src != e.dst then
      -- beside its own line: a step bowed or heading left is named to the left of it, any other to the
      -- right, so two steps fanning out of one box keep their names apart
      let (lx, anchor) := if bend < 0 || (bend == 0 && leftward) then (mx - 6, "end") else (mx + 6, "start")
      parts := parts.push s!"<text x=\"{f lx}\" y=\"{f (my + 4)}\" text-anchor=\"{anchor}\" font-size=\"11\" fill=\"{t.fg}\" opacity=\"0.8\">{esc label}</text>"
    let dash := if stepDashed.getD k false then " stroke-dasharray=\"5 4\"" else ""
    parts := parts.push s!"<path d=\"{d}\" fill=\"none\" stroke=\"{t.arrow}\" stroke-width=\"1.6\"{dash} marker-end=\"url(#mhead)\"/>"
  for i in [0:names.size] do
    let b := r.boxes[i]!
    let x0 := b.x - b.w / 2
    let y0 := b.y - b.h / 2 + pad
    -- a property's mark, in words and line as well as colour: holds, fails, some, not reached
    let (stroke, sw, dash, word) := match marks[i]? with
      | some (y, a) =>
        if a == 0 then (t.muted, "1", " stroke-dasharray=\"2 3\"", "not reached")
        else if y == a then (t.good, "3", "", "holds")
        else if y == 0 then (t.crash, "2", " stroke-dasharray=\"5 4\"", "fails")
        else (t.frame, "2", " stroke-dasharray=\"8 3\"", s!"{y} of {a}")
      | none =>
        (t.fg, (if strong == some i then "2.6" else "1"), (if dashed.getD i false then " stroke-dasharray=\"5 4\"" else ""), "")
    parts := parts.push s!"<rect x=\"{f x0}\" y=\"{f y0}\" width=\"{f b.w}\" height=\"{f b.h}\" rx=\"8\" fill=\"{t.actFill}\" stroke=\"{stroke}\" stroke-width=\"{sw}\"{dash}/>"
    if doubled.getD i false then
      parts := parts.push s!"<rect x=\"{f (x0 - 4)}\" y=\"{f (y0 - 4)}\" width=\"{f (b.w + 8)}\" height=\"{f (b.h + 8)}\" rx=\"11\" fill=\"none\" stroke=\"{t.fg}\"/>"
    let shown := if word == "" then names[i]! else s!"{names[i]!} · {word}"
    parts := parts.push s!"<text x=\"{f b.x}\" y=\"{f (b.y + pad + 4)}\" text-anchor=\"middle\" font-size=\"12\" fill=\"{t.fg}\">{esc shown}</text>"
  -- room on both sides for the step labels, at about 6.5 px a character
  let longest := stepLabels.foldl (fun m l => max m l.length) 0
  let ox := if longest == 0 then 0.0 else longest.toFloat * 6.5 + 10
  let w := r.width + 2 * pad + 2 * ox
  let h := r.height + 2 * pad
  return s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{f w}\" height=\"{f h}\" viewBox=\"0 0 {f w} {f h}\" font-family=\"ui-sans-serif, system-ui, sans-serif\">" ++
    s!"<defs><marker id=\"mhead\" viewBox=\"0 0 10 10\" refX=\"10\" refY=\"5\" markerUnits=\"userSpaceOnUse\" markerWidth=\"10\" markerHeight=\"10\" orient=\"auto-start-reverse\"><path d=\"M0 0 L10 5 L0 10 z\" fill=\"{t.arrow}\"/></marker></defs>" ++
    s!"<rect width=\"100%\" height=\"100%\" fill=\"{t.bg}\"/><g transform=\"translate({f ox} 0)\">" ++ String.join parts.toList ++ "</g></svg>"

/-- A handler's machine from the project's report, drawn for the view
(selfhost.mcp.protocol-view.handler-machine) by `machineSvg`: the start with a double border, a node
outside the constraint dashed. More nodes than `maxStates` answer the rows without a drawing. -/
def machineDrawing (m : Json) (prov : Json) (t : DiagramTheme) (maxStates : Nat) : Json := Id.run do
  let nodes := ((m.getObjValD "nodes").getArr?).toOption.getD #[]
  let names := nodes.map fun n => (n.getObjValAs? String "name").toOption.getD ""
  let expanded := nodes.map fun n => (n.getObjValAs? Bool "expanded").toOption.getD true
  let edges := (((m.getObjValD "edges").getArr?).toOption.getD #[]).filterMap fun e =>
    match e.getArr? with
    | .ok #[a, b] => match a.getNat?, b.getNat? with
      | .ok i, .ok j => if i < names.size && j < names.size then some ({ src := i, dst := j } : Session.Layout.Edge) else none
      | _, _ => none
    | _ => none
  let handler := (m.getObjValAs? String "handler").toOption.getD ""
  let short := (handler.splitOn ".").getLastD handler
  let explored := (m.getObjValAs? Nat "explored").toOption.getD 0
  let reading := s!"{short} yields this machine: {names.size} nodes merged from {explored} explored, observing {(m.getObjValAs? String "observation").toOption.getD ""}; {(m.getObjValAs? String "model").toOption.getD ""}"
  let base := Json.mkObj [("handler", Json.str handler), ("reading", Json.str reading),
    ("rows", m.getObjValD "rows"), ("model", m.getObjValD "model"), ("observation", m.getObjValD "observation"),
    ("provenance", prov)]
  if names.size == 0 then return base
  if names.size > maxStates then
    return base.setObjVal! "note" (Json.str s!"{names.size} nodes, more than the layout draws ({maxStates}, the layoutStates limit); the rows list them")
  let props := ((m.getObjValD "properties").getArr?).toOption.getD #[]
  -- with properties, every drawing is laid out with room for the longest mark, so nodes stay put
  let roomy := if props.isEmpty then #[] else names.map (· ++ " · not reached")
  let doubled := (Array.range names.size).map (· == 0)
  let svg := machineSvg names edges doubled (expanded.map (!·)) #[] none t (layoutNames := roomy) (byDistance := true)
  let props := props.map fun p =>
    let marks := (((p.getObjValD "marks").getArr?).toOption.getD #[]).map fun mk => match mk.getArr? with
      | .ok #[y, a] => ((y.getNat?).toOption.getD 0, (a.getNat?).toOption.getD 0)
      | _ => (0, 0)
    let holdsAt := (marks.filter fun (y, a) => a > 0 && y == a).size
    let reading := s!"{(p.getObjValAs? String "meaning").toOption.getD ""}: holds at {holdsAt} of {names.size} nodes"
    p.setObjVal! "reading" (Json.str reading)
      |>.setObjVal! "svg" (Json.str (machineSvg names edges doubled (expanded.map (!·)) #[] none t (marks := marks) (layoutNames := roomy) (byDistance := true)))
  return base.setObjVal! "svg" (Json.str svg) |>.setObjVal! "properties" (Json.arr props)

/-- The typestate of one role in the selected part (selfhost.mcp.protocol-view.typestate): the part
projected on `role` (roleMachine), its states named by what just happened, drawn by `machineSvg`
with the start outlined thicker, a double border where the role may stop, structural steps dashed.
A role that takes no part in the part, or a part that cannot be projected alone, answers a note. -/
def typestateDrawing (part : Global String) (roles : List String) (role : String) (label : String)
    (t : DiagramTheme) (maxStates : Nat) (props : List (Json × (String → Nat × Nat)) := []) : Json := Id.run do
  let base := Json.mkObj [("role", Json.str role), ("roles", Json.arr (roles.map Json.str).toArray)]
  if roles.isEmpty then
    return base.setObjVal! "note" (Json.str s!"{label} has no messages or events, so no role has a typestate in it")
  if !roles.contains role then
    return base.setObjVal! "note" (Json.str s!"{role} takes no part in {label}; its roles are {", ".intercalate roles}")
  match roleMachine part role with
  | .error e => return base.setObjVal! "note" (Json.str s!"{label} cannot be projected on {role} alone: {e}")
  | .ok (l, start, states, finals, edges) =>
    let g := fun (e : Json) (k : String) => (e.getObjValAs? String k).toOption.getD ""
    let idx := states.toArray
    let at_ := fun (s : String) => idx.findIdx? (· == s)
    let es := edges.filterMap fun e => match at_ (g e "from"), at_ (g e "to") with
      | some i, some j => some ({ src := i, dst := j } : Session.Layout.Edge) | _, _ => none
    let kinds := edges.filterMap fun e => match at_ (g e "from"), at_ (g e "to") with
      | some _, some _ => some (g e "kind") | _, _ => none
    let names := idx.map fun s => Session.Layout.stateLabel s start
      (edges.toList.filterMap fun e => if g e "to" == s then some (g e "kind", g e "label") else none)
    let reading := s!"{label} as {role}: {states.length} state{if states.length == 1 then "" else "s"} and {es.size} transition{if es.size == 1 then "" else "s"}, its typestate drawn top to bottom"
    let base := base.setObjVal! "reading" (Json.str reading) |>.setObjVal! "typestate" (Json.str l.typestate)
    if states.length > maxStates then
      return base.setObjVal! "note" (Json.str s!"{states.length} states, more than the layout draws ({maxStates}, the layoutStates limit); the typestate lists them")
    -- a structural step is named on its line; a message's target says it
    let labels := edges.filterMap fun e => match at_ (g e "from"), at_ (g e "to") with
      | some _, some _ => some (if ["send", "receive", "event"].contains (g e "kind") then "" else g e "label")
      | _, _ => none
    -- each step into end ends at its own end state (the first at End itself), one rank below its source,
    -- so none crosses the drawing; it is named by the message that ended the run (end says nothing of
    -- what happened), and a structural step into it is named end
    let endAt := at_ "End"
    let endName := fun (k : Nat) =>
      if labels.getD k "" == "" then
        match edges.toList.filter (fun e => (at_ (g e "from")).isSome && (at_ (g e "to")).isSome) |> (·[k]?) with
        | some e => Session.Layout.stateLabel "x" "y" [(g e "kind", g e "label")]
        | none => "end"
      else "end"
    let (es, names, doubled, _) := (List.range es.size).foldl
      (fun (acc : Array Session.Layout.Edge × Array String × Array Bool × Bool) k =>
        let (out, ns, ds, used) := acc
        let e := es[k]!
        if some e.dst == endAt then
          if used then (out.push { e with dst := ns.size }, ns.push (endName k), ds.push true, true)
          else (out.push e, ns.set! e.dst (endName k), ds, true)
        else (out.push e, ns, ds, used)) (#[], names, idx.map finals.contains, false)
    -- each box's typestate state: its own, or End for an end state of its own
    let stateOf := fun (i : Nat) => idx.getD i "End"
    let stepDashed := kinds.map fun k => !["send", "receive", "event"].contains k
    -- with properties, every drawing is laid out with room for the longest mark, so states stay put
    let roomy := if props.isEmpty then #[] else names.map (· ++ " · not reached")
    let svg := machineSvg names es doubled #[] stepDashed (at_ start) t labels (layoutNames := roomy)
    let props := props.map fun (j, markOf) =>
      let marks := (Array.range names.size).map fun i => markOf (stateOf i)
      -- counted over the typestate's states, an end state of its own not counted again
      let own := idx.map markOf
      let holdsAt := (own.filter fun (y, a) => a > 0 && y == a).size
      let reached := (own.filter fun (_, a) => a > 0).size
      j.setObjVal! "reading" (Json.str s!"{(j.getObjValAs? String "meaning").toOption.getD ""}: holds from {holdsAt} of the {reached} states {role} rests in")
        |>.setObjVal! "svg" (Json.str (machineSvg names es doubled #[] stepDashed (at_ start) t labels (marks := marks) (layoutNames := roomy)))
    let base := if props.isEmpty then base else base.setObjVal! "properties" (Json.arr props.toArray)
    return base.setObjVal! "svg" (Json.str svg)

/-- The machine shown beside the drawn node: when it is a message whose handled by names a handler
the project's report has (selfhost.mcp.protocol-view.handler-machine). -/
def machineFor (args : Json) (machines : Json) (drawing : Json) : Except String Json := do
  let ms := ((machines.getObjValD "machines").getArr?).toOption.getD #[]
  if ms.isEmpty then return drawing
  let k := (drawing.getObjValAs? Nat "node").toOption.getD 0
  let p ← parseProtocol args
  let (nodes, _, _) := Outline.tree p.lean p.name p.drawn (p.roles.map fun r => (r, "")) (LeanFM.CallLimits.get args "outlineNodes")
  let some n := nodes[k]? | return drawing
  if n.kind != "message" then return drawing
  let some h := ((Diagram.messagesOf p.global).find? fun i => i.label == n.message && i.handler.isSome).bind (·.handler)
    | return drawing
  let some m := ms.find? fun m => (m.getObjValAs? String "handler").toOption == some h | return drawing
  return drawing.setObjVal! "machine" (machineDrawing m (machines.getObjValD "provenance") (themeOf args) (LeanFM.CallLimits.get args "layoutStates"))

/-- The satisfies entries of the file's requirement list over the protocol `p` names, each read on
`role`'s typestate (selfhost.mcp.protocol-view.typestate-properties): the protocol's state graph, the
checker's truth at each of its nodes, and where the role rests at each global state
(RoleStates.walk). An entry of a protocol the list holds an allows for is left out, as is one checked
with allowing. Answers the walk's summary and, per entry, its JSON with how to mark a state. -/
def typestateProperties (args : Json) (p : Protocol) (name : String) (global : Global String) (role : String) : Json × List (Json × (String → Nat × Nat)) := Id.run do
  let .ok (_, acc) := Session.Text.readMaps p.lean | return (Json.null, [])
  let entries := (acc.reqMap.getD #[]).toList
  if entries.any (fun (_, e) => match e with | .allows n _ _ => n == name | _ => false) then return (Json.null, [])
  let mine := entries.filterMap fun (id, e) => match e with
    | .formula n φ => if n == name then some (id, φ) else none
    | _ => none
  if mine.isEmpty then return (Json.null, [])
  let b := SessionCtl.sessionBoundsOf args
  let cap := LeanFM.CallLimits.get args "typestateStates"
  let .ok graph := global.stateGraphInPlace (min cap b.maxDraftStates)
    | return (Json.mkObj [("note", Json.str s!"{name} has more than {min cap b.maxDraftStates} global states, so its requirements are not read on the typestate; {LeanFM.CallLimits.raise "typestateStates" cap}")], [])
  let .ok l := global.project role | return (Json.null, [])
  let (start, methods) := l.machine
  match Session.RoleStates.walk graph role start methods with
  | .error e => return (Json.mkObj [("note", Json.str e)], [])
  | .ok w =>
    let draft := graph.draft name (fun lab => Session.Types.secretPaths p.types lab) (conjunctsAt (conjunctTable p))
    let total := graph.states.length
    let note := Json.mkObj [("states", toJson total), ("followed", toJson (total - w.unfollowed)),
      ("reading", Json.str s!"{name}'s {total} global states walked with {role}'s typestate: {total - w.unfollowed} followed{if w.unfollowed == 0 then "" else s!", {w.unfollowed} not followed and counted at no state"}{if global.allNestedSessions.isEmpty then "" else "; each accept block's session is played once, where the block stands"}. A verdict is session_ctl's over the whole protocol; a mark says whether it holds from the global states where {role} rests in that state, as if the session began there, so a rule about what must come first can hold at the first state yet not from later ones")]
    -- one checker model for every entry
    let .ok (states, truths) := LeanFM.Logic.truthByNodeMany draft (mine.map fun (_, φ) => Json.str φ) b
      | return (note.setObjVal! "note" (Json.str s!"{name}'s checker model is larger than its bounds"), [])
    -- each typestate state, with the checker's nodes at which the role rests in it
    let mut restsAt : Std.HashMap String (Array Nat) := {}
    for i in [0:states.size] do
      for st in w.resting.getD states[i]! [] do
        restsAt := restsAt.insert st ((restsAt.getD st #[]).push i)
    let restsOf := restsAt
    -- the verdict is session_ctl's, in whose model the accept blocks' sessions are optional
    let verdicts := if global.allNestedSessions.isEmpty then [] else verdictsOver { p with name, global } (mine.map (·.2)) |>.map (·.2)
    let props := ((mine.zip truths).zip ((verdicts.map some) ++ List.replicate mine.length none)).filterMap fun (((id, φ), t), v) =>
      match t with
      | .error _ => none
      | .ok sat =>
        let markOf := fun (st : String) =>
          let ns := restsOf.getD st #[]
          ((ns.filter fun i => sat[i]?.getD false).size, ns.size)
        some (Json.mkObj [("id", Json.str id), ("meaning", Json.str id), ("text", Json.str φ),
          ("verdict", Json.bool (match v with | some v => v == "proved" | none => sat[0]?.getD false)), ("expect", Json.bool true)], markOf)
    return (note, props)

/-- The selected part's typestate for `role`, when the call names one
(selfhost.mcp.protocol-view.typestate). -/
def typestateFor (args : Json) (drawing : Json) : Except String Json := do
  let .ok role := args.getObjValAs? String "role" | return drawing
  let k := (drawing.getObjValAs? Nat "node").toOption.getD 0
  let p ← parseProtocol args
  let (nodes, _, _) := Outline.tree p.lean p.name p.drawn (p.roles.map fun r => (r, "")) (LeanFM.CallLimits.get args "outlineNodes")
  let some n := nodes[k]? | return drawing
  let roles := p.roles.filter (Outline.partRoles n.part).contains
  -- a whole protocol, the main one or an included or defined one: its satisfies entries read on the
  -- role's states
  let whole : Option (String × Global String) :=
    if k == 0 then some (p.name, p.global)
    else if (n.kind == "include" || n.kind == "definition") && n.protocol != "" then some (n.protocol, n.part)
    else none
  let (walkNote, props) := match whole with
    | some (name, g) => if roles.contains role then typestateProperties args p name g role else (Json.null, [])
    | none => (Json.null, [])
  let ts := typestateDrawing n.part roles role n.label (themeOf args) (LeanFM.CallLimits.get args "layoutStates") props
  let ts := if walkNote == Json.null then ts else ts.setObjVal! "walk" walkNote
  return drawing.setObjVal! "typestate" ts

/-- protocol_view (selfhost.mcp.protocol-view): session_explore's outline with the drawing of one
node (default the main protocol), so the view opens on the text beside a drawing in one answer. -/
def protocolViewWith (args : Json) (kept : Option RunCtx) : Except String (Json × Option RunCtx) := do
  -- the file's checked requirements mark the text; the tree and drawings are the protocol's alone
  let reqs := ((args.getObjValD "_requirements").getArr?).toOption
  -- the project's handler machines, read below its root by ProjectView (selfhost.mcp.protocol-view.handler-machine)
  let machines := args.getObjValD "_handlerMachines"
  let args := match args with | .obj kvs => Json.obj ((kvs.erase "_requirements").erase "_handlerMachines") | j => j
  -- the text alone, for a view whose answer was too large to carry it (selfhost.mcp.protocol-view)
  if args.getObjValD "outline" == Json.str "text" then
    let p ← parseProtocol args
    return (Json.mkObj [("tool", "protocol_view"), ("name", Json.str p.name), ("lean", Json.str p.lean),
      ("reading", Json.str s!"{p.name}: the protocol's text, {p.lean.length} characters")], none)
  let mut made : Option RunCtx := none
  let node := (args.getObjVal? "node").toOption.getD (toJson (0 : Nat))
  let source := (args.getObjValAs? String "source").toOption.getD "possible"
  if !["possible", "simulated", "actual"].contains source then
    throw s!"source must be possible, simulated or actual, not {source}"
  let drawing ← explore (args.setObjVal! "node" node)
  let drawing ← machineFor args machines drawing
  let drawing ← typestateFor args drawing
  -- a run, simulated or recorded, and the events of it that fall in the selected part
  let drawing ← if source == "possible" then pure drawing else do
    let k := (drawing.getObjValAs? Nat "node").toOption.getD 0
    let p ← parseProtocol args
    let (nodes, _, _) := Outline.tree p.lean p.name p.drawn (p.roles.map fun r => (r, "")) (LeanFM.CallLimits.get args "outlineNodes")
    let lines := Outline.labelLines nodes k
    let parsed ← Text.parse p.lean (← protoTypes args) (maxBytes := LeanFM.CallLimits.get args "textBytes") (lim := Text.limitsOf args)
    -- the run: kept, or made now (selfhost.session.load)
    let ctxE := match kept with
      | some c => Except.ok c
      | none => runContext args source p parsed nodes
    -- a recorded run that cannot be read (no log yet) is said in place of the run; the protocol,
    -- its text and its drawing are still answered (selfhost.mcp.protocol-view)
    let unread : Option String := match ctxE with
      -- a call naming no log at all is the caller's mistake, still an error
      | .error e => if source == "actual" && ["log", "serverLog", "logUnread"].any (fun k => (args.getObjVal? k).isOk) then some e else none
      | .ok _ => none
    let ctx ← match ctxE, unread with
      | .ok c, _ => pure c
      | .error _, some _ => pure default
      | .error e, none => throw e
    if unread.isNone then made := some ctx
    let run := ctx.run
    let evs := ctx.evs
    let load := ctx.load
    let sessionsWanted := ctx.sessionsWanted
    let str (e : Json) (f : String) : String := match e.getObjValD f with
      | .str t => t | .null => "" | j => j.compress
    -- each eventually's deadline expectation (selfhost.session.deadlines)
    let deadlines := deadlinesOf p parsed lines source ctx
    let timesOf (id : Json) : List (String × Json) := match load, id.getNat? with
      | some (r, _, _, _), .ok n => match r.done.find? (·.id == n) with
        | some d => [("at", Json.str (Session.Load.ms d.finish)), ("wait", Json.str (Session.Load.ms d.wait)), ("blocked", Json.str (Session.Load.ms d.blocked))]
        | none => []
      | _, _ => []
    let mine := evs.zipIdx.filterMap fun (e, i) =>
      (lines.lookup (str e "label")).map fun l => Json.mkObj (
        [ ("index", toJson (i + 1)), ("id", e.getObjValD "id"), ("session", Json.str (str e "session"))
        , ("label", Json.str (str e "label")), ("src", Json.str (str e "src")), ("dst", Json.str (str e "dst")), ("line", toJson l) ] ++ timesOf (e.getObjValD "id"))
    let sessions := (mine.map fun e => (e.getObjValAs? String "session").toOption.getD "").eraseDups.length
    let label := (drawing.getObjValAs? String "label").toOption.getD ""
    let partReading := s!"{mine.length} of {evs.length} events of the {source} run fall in {label}, in {sessions} session{if sessions == 1 then "" else "s"}"
    pure <| drawing.setObjVal! "run" (Json.mkObj
      [ ("source", Json.str source), ("seed", (args.getObjVal? "seed").toOption.getD (toJson (1 : Nat)))
      , ("reading", Json.str partReading), ("runReading", run.getObjValD "reading")
      , ("total", toJson evs.length), ("inPart", toJson mine.length), ("sessions", toJson sessions)
      , ("events", Json.arr (mine.take 200).toArray), ("listed", toJson (min 200 mine.length))
      , ("deadlines", deadlines)
      , ("measuredTimeline", if source == "actual" then measuredTimelineJson args mine ctx.runEvs else Json.null)
      , ("load", match load with
          | none => Json.null
          | some (r, service, capacity, defaultRate) =>
            let m := Session.Load.ms
            Json.mkObj
              [ ("parameters", Json.mkObj
                  [ ("sessions", toJson r.sessions), ("seed", toJson ((args.getObjValAs? Nat "seed").toOption.getD 1))
                  , ("rate", Json.str (match ctx.measuredRate with
                      | some (_, n, span) => s!"{Session.Load.sig3 r.rate} sessions per second, measured from the log ({n} sessions over {Session.Load.sig3 span} s)"
                      | none => s!"{Session.Load.sig3 r.rate} sessions per second{if defaultRate then (if r.capacity > 0 then " (4/5 of capacity, the default)" else " (nothing takes time: 1 per second, the default)") else ""}" ++
                          (if args.getObjValD "measured" == Json.bool true && !(args.getObjVal? "rate").isOk then "; the log has too few sessions to measure a rate" else "")))
                  , ("capacity", Json.mkObj (capacity.map fun (k, n) => (k, toJson n)))
                  , ("service", Json.mkObj (service.map fun (k, t) => (k, Json.str (match ctx.measured.find? (·.1 == k) with
                      | some (_, _, n) => if (args.getObjValD "service").getObjVal? k |>.isOk then s!"{m t} ms" else s!"{m t} ms, measured from the log ({n} occurrence{if n == 1 then "" else "s"})"
                      | none => s!"{m t} ms"))))
                  , ("measured", if args.getObjValD "measured" == Json.bool true then
                      Json.str s!"{ctx.measured.length} label{if ctx.measured.length == 1 then "" else "s"} measured from the log; unmeasured: {", ".intercalate ((Outline.labelLines nodes 0).map (·.1) |>.filter fun l => !(ctx.measured.any (·.1 == l)) && !((args.getObjValD "service").getObjVal? l |>.isOk))}" else Json.null)
                  , ("serviceDefault", "a label given no service time takes none")
                  , ("probabilities", Json.str (if args.getObjValD "measured" == Json.bool true
                      then "measured from the log: each branch taken with weight one more than its first message's count in the log"
                      else "each branch of a choice equally likely")) ])
              , ("capacity", Json.str (if r.capacity > 0 then s!"{Session.Load.sig3 r.capacity} sessions per second, limited by {r.limiting}" else "unbounded: nothing takes time"))
              , ("throughput", Json.str s!"{Session.Load.sig3 r.throughput} sessions per second, from the first start to the last finish")
              , ("latency", Json.mkObj [("mean", Json.str (m r.latencyMean)), ("median", Json.str (m r.latencyMedian)), ("p95", Json.str (m r.latency95)), ("max", Json.str (m r.latencyMax)), ("unit", "ms")])
              , ("roles", Json.arr (r.roles.map fun x => Json.mkObj
                  [ ("role", Json.str x.role), ("demand", Json.str s!"{m x.demand} ms per session"), ("utilization", Json.str s!"{m (x.utilization * 100)}%")
                  , ("meanWait", Json.str s!"{m x.meanWait} ms"), ("longestQueue", toJson x.longestQueue), ("blocked", Json.str s!"{m x.blocked} ms"), ("served", toJson x.served) ]).toArray)
              , ("curve", curveJson args p.roles r service capacity)
              , ("money", moneyJson evs r.sessions)
              , ("timeline", timelineJson args r)
              , ("timed", Json.bool (r.capacity > 0))
              , ("reading", Json.str (if r.capacity == 0 then s!"{r.sessions} session{if r.sessions == 1 then "" else "s"}{if r.sessions < sessionsWanted then s!" (of {sessionsWanted} asked)" else ""}: nothing takes time in this run, so it has no load to show; give service times (service \{Label: \"20 ms\"}, or service=Label:20ms in the view's address) to see each role's demand, waits and the capacity" else
                  s!"{r.sessions} sessions{if r.sessions < sessionsWanted then s!" (of {sessionsWanted} asked)" else ""} at {Session.Load.sig3 r.rate} per second: throughput {Session.Load.sig3 r.throughput} per second, latency median {m r.latencyMedian} ms, 95th percentile {m r.latency95} ms; capacity {if r.capacity > 0 then s!"{Session.Load.sig3 r.capacity} per second, limited by {r.limiting}" else "unbounded"}"))
              , ("provenance", Json.mkObj
                  [ ("question", "How fast does this protocol run with these queue capacities, choice probabilities and service times?")
                  , ("eventSource", Json.str s!"session_simulate: {r.sessions} sessions generated from the protocol")
                  , ("reducer", "Load.run: each role a single-server FIFO queue, exponential service times with the given means, exponential session arrivals at the rate, a full queue blocking its sender")
                  , ("unit", "ms; sessions per second; messages waiting")
                  , ("boundary", "the main protocol's generated sessions; declared delays kept, service time only where given") ]) ])
      , ("provenance", Json.mkObj
          [ ("question", Json.str s!"Which events of the {source} run fall in {label}, and where is each in the text?")
          , ("eventSource", Json.str (if source == "simulated" then "session_simulate: one session generated from the protocol" else "session_conform over the named server log"))
          , ("reducer", "the run's events whose label is a message or event of the part (Outline.labelLines), each at its first statement's line")
          , ("unit", "events; sessions; lines of the text")
          , ("boundary", "the selected part of the main protocol; at most 200 events listed") ]) ]) |>
      fun d => match unread with
        | some e => d.setObjVal! "run" (Json.mkObj [("source", "actual"),
            ("unread", Json.str (s!"no recorded run to show: {e}" ++
              (if (e.splitOn "does not exist yet").length > 1 then "; a project writes its log when it runs with DEBUG=1, as make run does" else "")))])
        | none => d
  -- the answer says whether its run was kept or made now
  let drawing := if source == "possible" then drawing else
    drawing.setObjVal! "run" ((drawing.getObjValD "run").setObjVal! "cache" (Json.str (if kept.isSome then "kept" else "new")))
  if args.getObjValD "outline" == Json.bool false then
    return (Json.mkObj [("tool", "protocol_view"), ("verdict", drawing.getObjValD "verdict"), ("reading", drawing.getObjValD "reading"), ("drawing", drawing)], made)
  let outline ← explore (args.setObjVal! "node" Json.null)
  -- possible should mean handled: the main protocol's labels no requirement names, and their lines
  -- (selfhost.requirements.handled, selfhost.mcp.protocol-view)
  let p ← parseProtocol args
  let unhandled : Json := match Session.Coverage.ofText p.lean with
    | .ok rows => match rows.find? (·.name == p.name) with
      | some r =>
        let (nodes, _, _) := Outline.tree p.lean p.name p.drawn (p.roles.map fun r => (r, "")) (LeanFM.CallLimits.get args "outlineNodes")
        let isUnnamed (n : Outline.Node) : Bool := n.protocol == p.name &&
          ((n.kind == "message" && r.unnamed.contains n.message) ||
           (n.kind == "event" && r.unnamed.any fun l => n.label.startsWith (l ++ " at ")))
        let ls := (nodes.toList.filter isUnnamed).filterMap (·.first) |>.eraseDups
        -- the question to ask the person about each, never an answer guessed for them
        let firstLine (l : String) : Json := match nodes.toList.find? (fun n => isUnnamed n && (n.message == l || n.label.startsWith (l ++ " at "))) with
          | some n => toJson n.first
          | none => Json.null
        -- what the protocol already says may follow each label (its transition rule), offered as EARS
        -- one state graph for the follows and the verdicts, as openspec_check shares it (wholeDraft)
        let questions := (offersOf p r.unnamed (some (wholeDraft args))).map fun (l, follows, offer) =>
          let w := followsText follows
          let said := if w.isEmpty then "" else " " ++ w
          match offer with
          | some (sentence, f) => Json.mkObj [("label", Json.str l), ("line", firstLine l),
              ("question", Json.str s!"The protocol allows {l}, and no requirement says what follows it.{said} Is this required? {sentence}"),
              ("ears", Json.str sentence), ("formula", Json.str f), ("verdict", "proved")]
          | none => Json.mkObj [("label", Json.str l), ("line", firstLine l),
              ("question", Json.str s!"The protocol allows {l}, and no requirement says what follows it.{said} What must?")]
        -- in a run, the unnamed labels it took: possibilities exercised with nothing said of what follows
        let ranLabels := (made.map fun c => c.evs.filterMap fun e => (e.getObjValAs? String "label").toOption).getD []
        let taken := r.unnamed.filter ranLabels.contains
        let takenLines := (nodes.toList.filter fun n => isUnnamed n &&
          (taken.contains n.message || taken.any fun l => n.label.startsWith (l ++ " at "))).filterMap (·.first) |>.eraseDups
        Json.mkObj [("protocol", Json.str p.name), ("labels", toJson r.unnamed), ("lines", toJson ls), ("questions", Json.arr questions.toArray),
          ("taken", toJson taken), ("takenLines", toJson takenLines),
          ("reading", Json.str s!"requirements name {r.named.length} of {p.name}'s {r.labels.length} labels; possible, named by none: {", ".intercalate r.unnamed}")]
      | none => Json.null
    | .error _ => Json.null
  let marks := match reqs with
    | some rs => requirementMarks p.lean rs
    | none => Json.null
  return ((((outline.setObjVal! "tool" (Json.str "protocol_view")).setObjVal! "drawing" drawing).setObjVal! "unhandled" unhandled).setObjVal! "requirements" marks, made)

def protocolView (args : Json) : Except String Json := (·.1) <$> protocolViewWith args none

/-- The key a run is kept under: every argument but node, outline and theme. -/
def runKey (args : Json) : Json :=
  (((args.setObjVal! "node" Json.null).setObjVal! "outline" Json.null).setObjVal! "theme" Json.null).setObjVal! "role" Json.null

end LeanFM.SessionTools
