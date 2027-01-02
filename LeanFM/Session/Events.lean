import LeanFM.Session.Global

/-!
# Event streams generated from a global type (clause selfhost.session.events)

`Global.simulate` runs a protocol as a server would: `accept` starts instances at staggered
times, every `parallel` branch is a thread of its own, and at each step one runnable thread, picked by a
seeded pseudo-random generator, takes its next step. A choice takes a branch at random. The result
is one interleaved stream of events, each carrying

* `prior`: the events immediately before it on the timelines of the roles it involves, in its own
  session (an actor handles one message at a time, so its events are ordered), and, for the first
  event after a `parallel` or `join`, the last event of each branch it waited for. The links are a backwards linked list that records what happened before what; two events
  neither of which reaches the other through `prior` were concurrent.
* `cause`: the event of the message its `cause` names, in the same session.
* `answers`: for a response, the request event it answers: the first request up its cause chain
  from its receiver to its sender, the rule `Global.calls` and `Global.diagram` use.

Negative requirements: an event never links (through prior, cause or answers) to a later event or
to another session's event; a session never contains a message its protocol does not allow; a loop
never unrolls without bound (each loop has a fuel of repetitions, renewed each time the loop is
entered); a run never stops at a loop whose fuel is spent while a branch could leave it (once the
fuel is spent, a choice takes a branch that leaves the loop when there is one, so the run goes on to
the rest of the protocol); a session that a message has ended never exchanges another message between
that message's two roles, and that message never comes while an answer is owed to its sender
(selfhost.session.accept-until).
-/

namespace LeanFM.Session

structure Event (R : Type) where
  id      : Nat
  session : Nat
  prior   : List Nat
  cause   : Option Nat
  answers : Option Nat
  src     : R
  dst     : R
  label   : String
  msgId   : Option String
  route   : Option String
  status  : Option Nat
  isAct   : Bool
  /-- The step of the run at which the event happened. -/
  time    : Nat
  /-- The innermost group the message is written in (Interaction.group), none outside every group or
  for an event (selfhost.session.group). -/
  group   : Option String := none
  /-- The session whose `accept` block started this event's session; none at the top level. A
  value minted in a session is seen by the sessions it starts, and by no other. -/
  parent  : Option Nat := none
  deriving Repr

namespace Sim

structure Thread (R : Type) where
  session : Nat
  g       : Global R
  env     : List (String × Global R)
  join    : Option Nat
  start   : Nat
  /-- How many times each loop may repeat, given to a loop each time it is entered. -/
  fuel    : Nat
  /-- The repetitions left to each loop the thread is in, by name. -/
  fuels   : List (String × Nat) := []
  /-- The last event this thread emitted. -/
  lastEv  : Option Nat := none
  /-- Events its next event must follow besides the roles' own timelines: the ends of the branches
  of a join it continues. -/
  after   : List Nat := []
  /-- The messages that end this thread's session, each with the session that sends it
  (selfhost.session.accept-until). -/
  untils  : List (String × Nat) := []
  /-- How often the thread's next message, one that ends sessions, was held back for an answer owed. -/
  held    : Nat := 0

instance : Inhabited (Thread R) := ⟨{ session := 0, g := .done, env := [], join := none, start := 0, fuel := 0 }⟩

/-- What a finished thread hands to its join: its last event, or what it was waiting on. -/
def Thread.ends (t : Thread R) : List Nat := match t.lastEv with | some e => [e] | none => t.after

structure Join (R : Type) where
  need    : Nat
  done    : Nat
  fired   : Bool
  k       : Global R
  session : Nat
  env     : List (String × Global R)
  parent  : Option Nat
  fuel    : Nat
  fuels   : List (String × Nat) := []
  ends    : List Nat := []
  untils  : List (String × Nat) := []

structure St (R : Type) where
  seed     : Nat
  clock    : Nat := 0
  threads  : Array (Thread R) := #[]
  joins    : Array (Join R) := #[]
  events   : Array (Event R) := #[]
  ids      : List ((Nat × String) × Nat) := []
  last     : List ((Nat × String) × Nat) := []
  sessions : Nat := 1
  /-- each session an accept block started, with the session that started it -/
  parents  : List (Nat × Nat) := []
  /-- measured branch weights, label to count (selfhost.session.load): a choice takes a branch with
  weight one more than its first label's count; empty, every branch is equally likely -/
  weights  : List (String × Nat) := []
  /-- the messages that have ended sessions: label, the session that sent it, its two roles -/
  ended    : List ((String × Nat) × R × R) := []

abbrev M (R : Type) := StateM (St R)

def rand (n : Nat) : M R Nat := do
  let s ← get
  let seed := (s.seed * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  set { s with seed }
  return if n == 0 then 0 else (seed / 8589934592) % n

def spawn (t : Thread R) : M R Unit := modify fun s => { s with threads := s.threads.push t }

def newJoin (j : Join R) : M R Nat := do
  let s ← get
  set { s with joins := s.joins.push j }
  return s.joins.size

/-- The request event a response answers: up the cause chain, the first request (an event that is
not itself a response) from `dst` to `src`. -/
def answersOf [DecidableEq R] (evs : Array (Event R)) (src dst : R) (cause : Option Nat) :
    Option Nat :=
  let rec walk : Option Nat → Nat → Option Nat
    | _, 0 | none, _ => none
    | some c, fuel + 1 => match evs[c]? with
      | some e => if !e.isAct && e.answers.isNone && e.src == dst && e.dst == src then some c
                  else walk e.cause fuel
      | none => none
  walk cause 64

def emit [DecidableEq R] [ToString R] (session : Nat) (after : List Nat) (src dst : R) (label : String)
    (msgId cause route : Option String) (status : Option Nat) (isAct : Bool) (group : Option String := none) : M R Nat := do
  let s ← get
  let key (r : R) := (session, toString r)
  let lastOf (r : R) := s.last.lookup (key r)
  let prior := (([lastOf src, if isAct then none else lastOf dst].filterMap id) ++ after).eraseDups.mergeSort
  let causeEv := cause.bind fun c => s.ids.lookup (session, c)
  let id := s.events.size
  let answers := if isAct then none else answersOf s.events src dst causeEv
  let e : Event R := { id, session, prior, cause := causeEv, answers, src, dst, label, msgId, route,
                       status, isAct, time := s.clock, group }
  let last := (key src, id) :: (if isAct then [] else [(key dst, id)]) ++
    s.last.filter fun (k, _) => k != key src && k != key dst
  let ids := match msgId with | some m => ((session, m), id) :: s.ids | none => s.ids
  set { s with events := s.events.push e, last, ids }
  return id

/-- A thread has finished: tell its join, and start the join's continuation when enough branches
have finished. -/
def finish (t : Thread R) : M R Unit := do
  let some j := t.join | pure ()
  let s ← get
  let some jn := s.joins[j]? | pure ()
  let jn := { jn with done := jn.done + 1, ends := jn.ends ++ t.ends }
  if jn.done ≥ jn.need && !jn.fired then
    set { s with joins := s.joins.set! j { jn with fired := true } }
    spawn { session := jn.session, g := jn.k, env := jn.env, join := jn.parent, start := s.clock,
            fuel := jn.fuel, fuels := jn.fuels, after := jn.ends.eraseDups, untils := jn.untils }
  else
    set { s with joins := s.joins.set! j jn }

/-- Whether a message between `a` and `b` can no longer come in a session these messages end. -/
def isCut [DecidableEq R] (s : St R) (untils : List (String × Nat)) (a b : R) : Bool :=
  s.ended.any fun (m, c, d) => untils.contains m && ((a == c && b == d) || (a == d && b == c))

/-- Whether the next step of `g` is a message that can no longer come. -/
partial def cutHead [DecidableEq R] (s : St R) (untils : List (String × Nat)) : Global R → Bool
  | .msg i _ => isCut s untils i.src i.dst
  | .box _ b _ | .loop _ b => cutHead s untils b
  | .choice bs _ => !bs.isEmpty && bs.all (cutHead s untils)
  | _ => false

/-- A thread whose next message can no longer come stops there. What follows it in its session never
comes; the conversation that started the session waits for it no longer. -/
partial def cutThread (t : Thread R) : M R Unit := do
  let some j := t.join | pure ()
  let some jn := (← get).joins[j]? | pure ()
  if jn.session == t.session then cutThread { t with join := jn.parent } else finish t

/-- Whether `dst` owes `src` an answer in a session that `label`, sent by session `n`, ends. -/
def owed [DecidableEq R] (s : St R) (label : String) (n : Nat) (src dst : R) : Bool :=
  let owes := fun (g : Global R) =>
    let (firsts, ends) := Global.firstBetween src dst g
    !ends && firsts.any fun i => i.src == dst && i.cause.isSome
  (s.threads.any fun t => t.untils.contains (label, n) && owes t.g) ||
    (!s.threads.isEmpty && s.joins.any fun j => !j.fired && j.untils.contains (label, n) && owes j.k)

/-- Whether a run of `g` can end, or go on past it, without repeating a loop named in `spent`;
`after` says whether what follows `g` can (a choice's continuation is asked once, not per branch:
selfhost.session.choice-continuation). -/
partial def leavesThen (spent : List String) (after : Bool) : Global R → Bool
  | .done => after
  | .var n => !spent.contains n
  | .msg _ k | .act _ _ k => leavesThen spent after k
  | .choice bs k => let a := leavesThen spent after k; bs.any (leavesThen spent a)
  | .par bs k | .join _ bs k => bs.all (leavesThen spent true) && leavesThen spent after k
  | .box _ b k => leavesThen spent true b && leavesThen spent after k
  | .loop _ b => leavesThen spent after b
  | .sessions b k => leavesThen spent true b && leavesThen spent after k

def leaves (spent : List String) (g : Global R) : Bool := leavesThen spent true g

/-- A branch's first message or event label, through boxes, loops and accept blocks. -/
partial def firstLabel : Global R → Option String
  | .msg i _ => some i.label
  | .act _ l _ => some l
  | .box _ b k | .sessions b k => (firstLabel b).orElse fun _ => firstLabel k
  | .loop _ b => firstLabel b
  | .par bs _ | .join _ bs _ => bs.findSome? firstLabel
  | _ => none

/-- A branch index: uniform, or by the measured weights (one more than the first label's count). -/
def pick (bs : List (Global R)) : M R Nat := do
  let ws := (← get).weights
  if ws.isEmpty then return ← rand bs.length
  let w := bs.map fun b => 1 + (((firstLabel b).bind fun l => ws.lookup l).getD 0)
  let r ← rand (w.foldl (· + ·) 0)
  let mut acc := 0
  for (x, i) in w.zipIdx do
    acc := acc + x
    if r < acc then return i
  return 0

/-- Advance a thread to its next event, or to its end. Returns true when it emitted an event. -/
partial def step [DecidableEq R] [ToString R] (instances spread : Nat) (t : Thread R) : M R Bool := do
  let now ← get
  -- a session not begun when a message ended its block never starts
  if (now.ended.any fun (m, _) => t.untils.contains m) && !(now.last.any (·.1.1 == t.session)) then
    cutThread t; return false
  match t.g with
  | .done => finish t; return false
  | .msg i k =>
      if isCut now t.untils i.src i.dst then cutThread t; return false
      let ends := (now.threads.any (·.untils.contains (i.label, t.session))) || now.joins.any (·.untils.contains (i.label, t.session))
      -- a message that ends sessions waits until its sender is owed no answer in any of them
      if ends && t.held < 100000 && owed now i.label t.session i.src i.dst then
        spawn { t with start := now.clock + 1, held := t.held + 1 }
        return false
      if ends then modify fun s => { s with ended := ((i.label, t.session), i.src, i.dst) :: s.ended }
      let id ← emit t.session t.after i.src i.dst i.label i.id i.cause i.route i.status false i.group
      spawn { t with g := k, lastEv := some id, after := [] }
      return true
  | .act r l k =>
      let id ← emit t.session t.after r r l none none none none true
      spawn { t with g := k, lastEv := some id, after := [] }
      return true
  | .choice bs k =>
      -- a loop whose fuel is spent is left through a branch that leaves it, when there is one
      let spent := t.fuels.filterMap fun (n, f) => if f == 0 then some n else none
      let after := leaves spent k
      let open_ := if spent.isEmpty then bs else bs.filter (leavesThen spent after)
      let opts := if open_.isEmpty then bs else open_
      -- and a branch that begins with a message that can no longer come is not taken when another can be
      let can := opts.filter (!cutHead now t.untils ·)
      let opts := if can.isEmpty then opts else can
      let i ← pick opts
      -- the branch taken, then what follows the choice
      step instances spread { t with g := Global.andThen (opts.getD i .done) k }
  | .box _ b k => step instances spread { t with g := Global.andThen b k }
  | .loop n b => step instances spread { t with g := b, env := (n, .loop n b) :: t.env,
                                                fuels := (n, t.fuel) :: t.fuels.filter (·.1 != n) }
  | .var n =>
      match t.env.lookup n, t.fuels.lookup n with
      | some (.loop _ b), some (f + 1) => step instances spread { t with g := b, fuels := (n, f) :: t.fuels.filter (·.1 != n) }
      | _, _ => step instances spread { t with g := .done }
  | .par bs k | .join _ bs k =>
      let need := match t.g with | .join n _ _ => n | _ => bs.length
      let j ← newJoin { need, done := 0, fired := false, k, session := t.session, env := t.env,
                        parent := t.join, fuel := t.fuel, fuels := t.fuels, untils := t.untils }
      if bs.isEmpty then finish { t with join := some j }
      let s ← get
      for b in bs do
        spawn { t with g := b, join := some j, start := s.clock, lastEv := none, after := t.ends }
      return false
  | .sessions b k =>
      let (ls, b) := Global.peel b
      let untils := ls.map (·, t.session) ++ t.untils
      -- the block starts no session once a message has ended it
      let instances := if now.ended.any fun (m, _) => untils.contains m then 0 else instances
      let j ← newJoin { need := instances, done := 0, fired := false, k, session := t.session,
                        env := t.env, parent := t.join, fuel := t.fuel, fuels := t.fuels, untils := t.untils }
      -- a block that a message ends may outlast what follows it: half the time the conversation goes on
      -- beside its sessions, so that message may cut them short; otherwise it stays until they finish
      let beside ← if ls.isEmpty then pure false else (· == 0) <$> rand 2
      if instances == 0 || beside then
        modify fun s => { s with joins := s.joins.modify j ({ · with need := 0 }) }
        finish { t with join := some j }
      for _ in [0:instances] do
        let delay ← rand (spread + 1)
        let s ← get
        set { s with sessions := s.sessions + 1, parents := (s.sessions, t.session) :: s.parents }
        spawn { t with session := s.sessions, g := b, join := some j, start := s.clock + delay,
                       lastEv := none, after := [], untils }
      return false

/-- Run until no thread is left or `maxEvents` events have happened. -/
partial def run [DecidableEq R] [ToString R] (instances spread maxEvents : Nat) : M R Unit := do
  let s ← get
  if s.events.size ≥ maxEvents || s.threads.isEmpty then return
  let ready := (List.range s.threads.size).filter fun i => (s.threads[i]!).start ≤ s.clock
  if ready.isEmpty then
    let next := s.threads.foldl (fun m t => min m t.start) s.threads[0]!.start
    set { s with clock := next }
    run instances spread maxEvents
  else
    let pick ← rand ready.length
    let i := ready.getD pick 0
    let s ← get
    let t := s.threads[i]!
    set { s with threads := s.threads.eraseIdxIfInBounds i }
    let emitted ← step instances spread t
    if emitted then modify fun s => { s with clock := s.clock + 1 }
    run instances spread maxEvents

end Sim

/-- `g` with every accept block run once, inline, where it is reached (selfhost.session.load): a
conversation's reads then follow the request that reached them, in its own session. -/
partial def Global.inlineSessions : Global R → Global R
  | .msg i k => .msg i k.inlineSessions
  | .act r l k => .act r l k.inlineSessions
  | .choice bs k => .choice (bs.map Global.inlineSessions) k.inlineSessions
  | .par bs k => .par (bs.map Global.inlineSessions) k.inlineSessions
  | .join n bs k => .join n (bs.map Global.inlineSessions) k.inlineSessions
  | .loop n b => .loop n b.inlineSessions
  | .var n => .var n
  | .sessions b k => Global.andThen b.inlineSessions k.inlineSessions
  | .box n b k => .box n b.inlineSessions k.inlineSessions
  | .done => .done

/-- An event stream of `g`. `instances` is how many sessions each `accept` block starts, `spread`
how many steps their starts are spread over, `loops` how many times each loop may repeat each time
it is entered. -/
def Global.simulate [DecidableEq R] [ToString R] (g : Global R) (seed : Nat := 1)
    (instances : Nat := 8) (spread : Nat := 40) (loops : Nat := 4) (maxEvents : Nat := 10000)
    (weights : List (String × Nat) := []) : Array (Event R) :=
  let t : Sim.Thread R := { session := 0, g, env := [], join := none, start := 0, fuel := loops }
  let st := ((Sim.run instances spread maxEvents).run { seed, threads := #[t], weights }).2
  let evs := st.events
  -- number sessions in the order their first events happened (0 stays the top level)
  let order := (evs.toList.map (·.session)).eraseDups.filter (· != 0)
  -- a session that started others but emitted nothing itself is numbered after the rest, so a
  -- parent is always named
  let order := order ++ ((st.parents.map (·.2)).eraseDups.filter fun n => n != 0 && !order.contains n)
  let renum (n : Nat) : Nat := if n == 0 then 0 else order.idxOf n + 1
  evs.map fun e => { e with session := renum e.session, parent := (st.parents.lookup e.session).map renum }

/-! ## JSON -/

def jsonString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n"
    else if c.toNat < 32 then
      let h := Nat.toDigits 16 c.toNat
      "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
    else c.toString) ++ "\""

def Event.toJson [ToString R] (e : Event R) : String :=
  let opt {α} (f : α → String) : Option α → String := fun o => match o with | some x => f x | none => "null"
  "{" ++ s!"\"id\":{e.id},\"session\":{e.session},\"time\":{e.time}," ++
  s!"\"prior\":[{",".intercalate (e.prior.map toString)}]," ++
  s!"\"cause\":{opt toString e.cause},\"answers\":{opt toString e.answers}," ++
  s!"\"src\":{jsonString (toString e.src)},\"dst\":{jsonString (toString e.dst)}," ++
  s!"\"label\":{jsonString e.label},\"msgId\":{opt jsonString e.msgId}," ++
  s!"\"route\":{opt jsonString e.route},\"status\":{opt toString e.status}," ++
  s!"\"act\":{if e.isAct then "true" else "false"}" ++ "}"

/-- The stream as a JSON array, one event per line. -/
def eventsJson [ToString R] (evs : Array (Event R)) : String :=
  "[\n" ++ ",\n".intercalate (evs.toList.map Event.toJson) ++ "\n]"

end LeanFM.Session
