import Std.Data.HashMap
/-! A run's performance from three parameters (clause selfhost.session.load, decision session-load):
each role's queue capacity, the choices' probabilities (already in the generated sessions) and each
message's expected service time. Generated sessions run through the roles as single-server FIFO
queues; demand, capacity, utilization, waits, blocking, latency and throughput are derived.

Pure and deterministic: exponential samples come from a seeded 64-bit linear congruential
generator, times are Float milliseconds. -/

namespace LeanFM.Session.Load

/-- One generated event: its id, session, prior events, its session-relative time in ms (the
protocol's declared delays), the role that serves it, and its label. -/
structure Ev where
  id : Nat
  session : Nat
  prior : List Nat
  time : Float
  role : String
  label : String
  deriving Inhabited

structure Params where
  /-- waiting messages a role's queue holds (0: a rendezvous) -/
  capacity : List (String × Nat)
  /-- expected service time in ms, by label -/
  service : List (String × Float)
  /-- sessions per second; none: 4/5 of the derived capacity -/
  rate : Option Float
  seed : Nat

/-- What happened to one event. -/
structure Done where
  id : Nat
  ready : Float
  blocked : Float
  wait : Float
  start : Float
  finish : Float
  deriving Inhabited

structure RoleStat where
  role : String
  demand : Float
  utilization : Float
  meanWait : Float
  longestQueue : Nat
  blocked : Float
  served : Nat

structure Result where
  rate : Float
  capacity : Float
  limiting : String
  roles : List RoleStat
  latencyMean : Float
  latencyMedian : Float
  latency95 : Float
  latencyMax : Float
  throughput : Float
  sessions : Nat
  done : Array Done
  /-- the events run, for the timeline -/
  evs : Array Ev := #[]

/-- The next state of the generator and a uniform sample in (0, 1]. -/
def next (x : UInt64) : UInt64 × Float :=
  let y := x * 6364136223846793005 + 1442695040888963407
  (y, ((y >>> 11).toNat.toFloat + 1) / 9007199254740992.0)

/-- An exponential sample with the given mean (0 for a mean of 0). -/
def expo (x : UInt64) (mean : Float) : UInt64 × Float :=
  if mean ≤ 0 then (x, 0) else
  let (y, u) := next x
  (y, -mean * Float.log u)

/-- The p-quantile of sorted values (nearest rank). -/
def quantile (xs : Array Float) (p : Float) : Float :=
  if xs.isEmpty then 0 else
  let k := (p * xs.size.toFloat).ceil.toUInt64.toNat
  xs[(if k == 0 then 0 else k - 1) % xs.size]!

/-- Each role's demand: the expected service time per session of what it serves, in ms. -/
def demands (evs : Array Ev) (sessions : Nat) (roles : List String) (service : List (String × Float)) : List (String × Float) :=
  roles.map fun r =>
    let total := evs.foldl (fun acc e => if e.role == r then acc + (service.lookup e.label).getD 0 else acc) 0
    (r, if sessions == 0 then 0 else total / sessions.toFloat)

def run (evs : Array Ev) (roles : List String) (p : Params) : Result := Id.run do
  let sessionIds := (evs.toList.map (·.session)).eraseDups
  let n := sessionIds.length
  let ds := demands evs n roles p.service
  let top := ds.foldl (fun (best : String × Float) d => if d.2 > best.2 then d else best) ("", 0)
  let capacity := if top.2 > 0 then 1000 / top.2 else 0
  let rate := match p.rate with
    | some r => r
    | none => if capacity > 0 then capacity * 0.8 else 1
  -- sessions start at exponential intervals of mean 1/rate seconds
  let mut rng : UInt64 := UInt64.ofNat (p.seed * 2654435761 + 1)
  let mut starts : List (Nat × Float) := []
  let mut t : Float := 0
  for s in sessionIds do
    starts := starts ++ [(s, t)]
    let (r', gap) := expo rng (1000 / rate)
    rng := r'
    t := t + gap
  -- index events by id; count unserved priors; children by id
  let byId : Std.HashMap Nat Nat := evs.zipIdx.foldl (fun m (e, i) => m.insert e.id i) {}
  let mut left : Array Nat := evs.map fun e => (e.prior.filter byId.contains).length
  let mut children : Array (List Nat) := evs.map fun _ => []
  for (e, i) in evs.zipIdx do
    for q in e.prior do
      if let some j := byId.get? q then children := children.modify j (· ++ [i])
  let mut finish : Array Float := evs.map fun _ => 0
  let mut done : Array (Option Done) := evs.map fun _ => none
  let mut readyAt : Array Float := evs.map fun _ => 0
  let declared (i : Nat) : Float :=
    let e := evs[i]!
    let before := e.prior.filterMap fun q => (byId.get? q).map fun j => evs[j]!.time
    let d := e.time - before.foldl max 0
    if before.isEmpty then max e.time 0 else max d 0
  let mut ready : List Nat := []
  for (e, i) in evs.zipIdx do
    if left[i]! == 0 then
      readyAt := readyAt.set! i (((starts.lookup e.session).getD 0) + declared i)
      ready := ready ++ [i]
  -- per role: when its server is next free, and the starts of messages not yet started
  let mut free : List (String × Float) := []
  let mut waiting : List (String × List Float) := []
  let mut longest : List (String × Nat) := []
  while !ready.isEmpty do
    -- the ready event that is ready first (ties: the earlier event)
    let i := ready.foldl (fun b j => if readyAt[j]! < readyAt[b]! then j else b) ready.head!
    ready := ready.erase i
    let e := evs[i]!
    let now := readyAt[i]!
    let k := (p.capacity.lookup e.role).getD 0
    let fr := (free.lookup e.role).getD 0
    let queue := (((waiting.lookup e.role).getD []).filter (· > now)).toArray.qsort (· < ·)
    -- a full queue blocks the sender until one waiting message starts; capacity 0 until this one does
    let arrive := if k == 0 then max now fr
      else if queue.size ≥ k then queue[queue.size - k]! else now
    let start := max arrive fr
    let (r', serviceTime) := expo rng ((p.service.lookup e.label).getD 0)
    rng := r'
    let fin := start + serviceTime
    free := (e.role, fin) :: free.filter (·.1 != e.role)
    waiting := (e.role, (queue.toList.filter (· > arrive)) ++ (if start > arrive then [start] else [])) :: waiting.filter (·.1 != e.role)
    let qlen := (queue.filter (· > arrive)).size + (if start > arrive then 1 else 0)
    longest := (e.role, max qlen ((longest.lookup e.role).getD 0)) :: longest.filter (·.1 != e.role)
    finish := finish.set! i fin
    done := done.set! i (some { id := e.id, ready := now, blocked := arrive - now, wait := start - arrive, start, finish := fin })
    for c in children[i]! do
      left := left.modify c (· - 1)
      if left[c]! == 0 then
        let after := (evs[c]!.prior.filterMap fun q => (byId.get? q).map fun j => finish[j]!).foldl max 0
        readyAt := readyAt.set! c (after + declared c)
        ready := ready ++ [c]
  let ds' := done.filterMap id
  -- each event with what happened to it (every event is served: the prior links form no cycle)
  let pairs := (evs.zip done).filterMap fun (e, d) => d.map (e, ·)
  -- latency: from a session's start to its last event's finish
  let lat := (sessionIds.map fun s =>
    let fins := pairs.filterMap fun (e, d) => if e.session == s then some d.finish else none
    fins.foldl max 0 - (starts.lookup s).getD 0).toArray.qsort (· < ·)
  let span := (ds'.foldl (fun m d => max m d.finish) 0) - ((starts.head?.map (·.2)).getD 0)
  let roleStats := roles.map fun r =>
    let mine := pairs.filter (·.1.role == r)
    let busy := mine.foldl (fun a (_, d) => a + (d.finish - d.start)) 0
    let waits := mine.foldl (fun a (_, d) => a + d.wait) 0
    -- utilization is offered load, the rate times the demand: over the whole run the busy fraction
    -- would be diluted by the last sessions' own durations
    let _ := busy
    { role := r, demand := (ds.lookup r).getD 0, utilization := rate * ((ds.lookup r).getD 0) / 1000
      meanWait := if mine.isEmpty then 0 else waits / mine.size.toFloat
      longestQueue := (longest.lookup r).getD 0
      blocked := mine.foldl (fun a (_, d) => a + d.blocked) 0, served := mine.size : RoleStat }
  return { rate, capacity, limiting := top.1, roles := roleStats
           latencyMean := if lat.isEmpty then 0 else lat.foldl (· + ·) 0 / lat.size.toFloat
           latencyMedian := quantile lat 0.5, latency95 := quantile lat 0.95, latencyMax := lat.foldl max 0
           throughput := if span > 0 then n.toFloat * 1000 / span else 0, sessions := n, done := ds', evs }

/-- One bar of a run's timeline: an event its role served, from its start to its finish, after
waiting from its ready time. -/
structure Bar where
  role : String
  session : Nat
  label : String
  ready : Float
  start : Float
  finish : Float
  deriving Inhabited

/-- The timeline of a run's first sessions (clause selfhost.session.load): one bar per event served,
whole sessions in order while the bars number at most `most`; answers the bars and how many
sessions they cover. -/
def timeline (evs : Array Ev) (done : Array Done) (most : Nat := 200) : Array Bar × Nat := Id.run do
  let byId : Std.HashMap Nat Done := done.foldl (fun m d => m.insert d.id d) {}
  let sessions := (evs.toList.map (·.session)).eraseDups
  let mut bars : Array Bar := #[]
  let mut shown := 0
  for s in sessions do
    let mine := evs.filterMap fun e => if e.session != s then none else (byId.get? e.id).map fun d =>
      { role := e.role, session := s, label := e.label, ready := d.ready, start := d.start, finish := d.finish : Bar }
    if bars.size + mine.size > most then break
    bars := bars ++ mine
    shown := shown + 1
  return (bars, shown)

/-- The load curve (clause selfhost.session.load): the same sessions through the same queues at
fractions of the capacity, each point (offered rate, throughput, 95th percentile latency); none
when nothing takes time. -/
def curve (evs : Array Ev) (roles : List String) (p : Params) (capacity : Float) : List (Float × Float × Float) :=
  if capacity <= 0 then [] else
  [0.2, 0.4, 0.6, 0.8, 0.9, 1.0, 1.1, 1.2].map fun f =>
    let r := run evs roles { p with rate := some (f * capacity) }
    (f * capacity, r.throughput, r.latency95)

/-- A non-negative duration in ms: a number (digits, at most one point) and a unit. -/
def durationMs? (text : String) : Option Float :=
  match (text.trimAscii.toString.splitOn " ").filter (· != "") with
  | [num, unit] =>
    let unitMs : Option Float := match unit with
      | "ms" => some 1 | "second" | "seconds" | "s" => some 1000 | "minute" | "minutes" => some 60000
      | "hour" | "hours" => some 3600000 | "day" | "days" => some 86400000 | _ => none
    match unitMs, num.splitOn "." with
    | some u, [w] => if !w.isEmpty && w.all Char.isDigit then some (w.toNat!.toFloat * u) else none
    | some u, [w, f] =>
      if (w.all Char.isDigit) && !f.isEmpty && f.all Char.isDigit && !(w.isEmpty && f.isEmpty) then
        some ((w.toNat?.getD 0).toFloat * u + f.toNat!.toFloat / (10 ^ f.length).toFloat * u)
      else none
    | _, _ => none
  | _ => none

/-- A number of ms with one decimal, as text. -/
def ms (x : Float) : String :=
  let n := (x * 10).round.toUInt64.toNat
  s!"{n / 10}.{n % 10}"

/-- A rate or other positive number to three significant digits, as text. -/
def sig3Pos (x : Float) : String := Id.run do
  if x ≤ 0 then return "0"
  let mut d : Nat := 0
  let mut y := x
  while y < 100 && d < 6 do
    y := y * 10
    d := d + 1
  let n := y.round.toUInt64.toNat
  if d == 0 then return toString n
  let p := 10 ^ d
  let frac := toString (n % p)
  return s!"{n / p}.{String.ofList (List.replicate (d - frac.length) '0')}{frac}"

/-- Three significant figures; a negative number is its magnitude with a minus sign, never 0. -/
def sig3 (x : Float) : String := if x < 0 then "-" ++ sig3Pos x.abs else sig3Pos x

end LeanFM.Session.Load
