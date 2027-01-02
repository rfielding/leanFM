import Std.Data.HashMap
import Std.Data.HashSet
import LeanFM.Session.Global
import LeanFM.Session.Where
import LeanFM.CallLimits

/-!
# Conformance: does a recorded run follow the protocol? (clause selfhost.session.conform)

A program built from a session type logs one event per message it sends or event it performs:
an id, a session, the sender and receiver (or the role, for an event), the label, and the event that
caused it. `Global.conforms` checks every session of such a log against the protocol, by derivatives
of the global type: after each event, the set of protocol states that could explain the run so far.

* Order: an event must be one the protocol allows next; `parallel` branches interleave, a `choice` is
  settled by the first event that only one branch allows, `loop` repeats, `include` is inlined.
* Causes: when the protocol says `cause y`, the event's cause must be the event that was `y` in the
  same session.
* Completion: a session is complete when the protocol can end where its events stop; a log taken
  while sessions are running can ask for incomplete sessions to be allowed.
* `accept { body }` at the top: each session id is one instance of the body.

Negative requirements: an event the protocol does not allow at that point, a wrong label, sender,
receiver or cause, a duplicated event id, or a cause that is not an earlier event of the same session
is reported, with the event and what the protocol allowed instead; a session that stops early is
reported unless incomplete sessions were asked for; the search is bounded (at most 512 states per
session) and says so rather than accepting when it overflows.
-/

namespace LeanFM.Session

/-- The same protocol over other role names, such as a typed protocol over the names of its roles. -/
partial def Global.mapRoles {R S : Type} (f : R → S) : Global R → Global S
  | .msg i k =>
    let j : Interaction S := { id := i.id, label := i.label, src := f i.src, dst := f i.dst, cause := i.cause, status := i.status, route := i.route, guard := i.guard }
    .msg j (k.mapRoles f)
  | .act r l k => .act (f r) l (k.mapRoles f)
  | .choice bs k => .choice (bs.map (·.mapRoles f)) (k.mapRoles f)
  | .par bs k => .par (bs.map (·.mapRoles f)) (k.mapRoles f)
  | .join n bs k => .join n (bs.map (·.mapRoles f)) (k.mapRoles f)
  | .loop n b => .loop n (b.mapRoles f)
  | .var n => .var n
  | .sessions b k => .sessions (b.mapRoles f) (k.mapRoles f)
  | .box n b k => .box n (b.mapRoles f) (k.mapRoles f)
  | .done => .done

/-- One logged event. `cause` is the id of the event that caused it. -/
structure LogEvent where
  id      : String
  session : String := "0"
  src     : String
  dst     : String
  label   : String
  cause   : Option String := none
  isAct   : Bool := false
  /-- the payload fields a where condition may read, nested keys dotted (selfhost.session.where) -/
  fields  : List (String × Where.Value) := []
  /-- the actors (selfhost.session.actor-conformance): `Role/instance` as logged, or empty when the
  log names only the role, in which case the actor is the role in this session -/
  srcActor : String := ""
  dstActor : String := ""
  /-- the process that wrote the event, the envelope's actor field (selfhost.session.event-source),
  empty when the log does not say -/
  writer  : String := ""
  /-- the previous event of the same sending actor, in its own order -/
  prev    : Option String := none
  /-- readings of the sender's clock when it sent and the receiver's when it received, in
  nanoseconds (selfhost.session.timelines); each is compared only with readings of its own clock -/
  sentAt  : Option Nat := none
  receivedAt : Option Nat := none
  /-- the envelope's ts: the writer's clock when it wrote the event, in nanoseconds; latencies are
  measured on it when sentAt is absent, one writer's clock at a time (selfhost.session.deadlines) -/
  ts : Option Nat := none
  /-- the protocol and version the event names (selfhost.session.versions) -/
  protocolName : Option String := none
  version : Option Nat := none
  deriving Repr, Inhabited, BEq

namespace Conform

/-- A protocol state with the events bound to the protocol's message ids so far. -/
structure State where
  g    : Global String
  bind : List (String × String)
  /-- conditions that could not be decided on the way here: (event id, why); not part of the key -/
  unchecked : List (String × String) := []
  /-- when asked for, the accept blocks passed on the way here, each with the bindings at it: the
  state graph starts their sessions beside this one; not part of the key -/
  opened : Option (List (Global String × List (String × String))) := none
  /-- the messages that end this session (selfhost.session.accept-until); its block's, so not part of
  the key -/
  untils : List String := []
  deriving Inhabited

partial def subst (n : String) (body : Global String) : Global String → Global String
  -- a continue becomes the loop entered again, marked so that a choice's continuation is never
  -- appended to it: the loop already holds what follows (selfhost.session.choice-continuation)
  | .var m => if m == n then .box Global.reentryName (.loop n body) .done else .var m
  | .loop m b => if m == n then .loop m b else .loop m (subst n body b)
  | .msg i k => .msg i (subst n body k)
  | .act r l k => .act r l (subst n body k)
  | .choice bs k => .choice (bs.map (subst n body)) (subst n body k)
  | .par bs k => .par (bs.map (subst n body)) (subst n body k)
  | .join k bs c => .join k (bs.map (subst n body)) (subst n body c)
  | .sessions b k => .sessions (subst n body b) (subst n body k)
  | .box m b k => .box m (subst n body b) (subst n body k)
  | .done => .done

/-- Whether the protocol can end here without another event. -/
partial def nullable : Global String → Bool
  | .done => true
  | .msg _ _ | .act _ _ _ | .var _ => false
  | .choice bs k => bs.any nullable && nullable k
  | .par bs k => bs.all nullable && nullable k
  | .join n bs k => (bs.filter nullable).length ≥ n && nullable k
  | .loop _ b => nullable b
  | .sessions _ k => nullable k
  | .box _ b k => nullable b && nullable k

/-- The accept blocks passed when `g` ends here without another event. -/
partial def passed : Global String → List (Global String)
  | .sessions b k => b :: passed k
  | .choice bs k => (bs.filter nullable).flatMap passed ++ passed k
  | .par bs k => bs.flatMap passed ++ passed k
  | .join _ bs k => (bs.filter nullable).flatMap passed ++ passed k
  | .loop _ b => passed b
  | .box _ b k => passed b ++ passed k
  | _ => []

/-- A state that has also passed the accept blocks of `gs`, when it records them. -/
def State.pass (s : State) (gs : List (Global String)) : State :=
  { s with opened := s.opened.map fun os => gs.flatMap (fun g => (passed g).map (·, s.bind)) ++ os }

/-- A text key for a state, to drop duplicates. -/
partial def key : Global String → String
  | .done => "."
  | .msg i k => s!"m({i.id.getD ""},{i.label},{i.src},{i.dst},{i.cause.getD ""}){key k}"
  | .act r l k => s!"a({r},{l}){key k}"
  -- a choice that ends its block keys as it always did; what follows one is keyed once after it
  | .choice bs k => "c[" ++ ",".intercalate (bs.map key) ++ "]" ++ (match k with | .done => "" | _ => key k)
  | .par bs k => "p[" ++ ",".intercalate (bs.map key) ++ "]" ++ key k
  | .join n bs k => s!"j{n}[" ++ ",".intercalate (bs.map key) ++ "]" ++ key k
  | .loop n b => s!"l({n})" ++ key b
  | .var n => s!"v({n})"
  | .sessions b k => "s[" ++ key b ++ "]" ++ key k
  | .box n b k => s!"b({n})[" ++ key b ++ "]" ++ key k

/-- A residual protocol with every loop directly inside a loop of the same name collapsed: the inner
loop shadows the outer, so `loop L { loop L { b } }` behaves as `loop L { b }`. Stepping into a loop
leaves exactly that nesting, so without this a walk that goes round a loop once would not be named as
the state it started from. -/
partial def collapseLoops : Global String → Global String
  -- the re-entry mark changes nothing about the state, so it is not part of its name
  | .box m b .done => if m == Global.reentryName then collapseLoops b else .box m (collapseLoops b) .done
  | .loop n b => match collapseLoops b with
    | .loop m inner => if m == n then .loop n inner else .loop n (.loop m inner)
    | b' => .loop n b'
  | .msg i k => .msg i (collapseLoops k)
  | .act r l k => .act r l (collapseLoops k)
  | .choice bs k => .choice (bs.map collapseLoops) (collapseLoops k)
  | .par bs k => .par (bs.map collapseLoops) (collapseLoops k)
  | .join n bs k => .join n (bs.map collapseLoops) (collapseLoops k)
  | .sessions b k => .sessions (collapseLoops b) (collapseLoops k)
  | .box n b k => .box n (collapseLoops b) (collapseLoops k)
  | other => other

/-- The name of a protocol state: the residual protocol (loops collapsed) and the set of names it has
bound. Only the names count, and in no order: each pass of a loop binds a name to a new event and is
still the same state, and two interleavings that bound the same names reach the same state. Keyed by
the order of binding, one session of GoServer looked unbounded (over 100,000 states); keyed by the set,
it has 7,558. Global.stateGraph and session_next both name states with this. -/
def graphKey (st : State) : String :=
  key (collapseLoops st.g) ++ "|" ++ toString ((st.bind.map (·.1)).eraseDups.mergeSort (· ≤ ·))

/-! ### Residuals by number (selfhost.session.long-protocols)

A residual's name as text costs its length, and a long protocol has as many states as steps, so
naming states by text made exploring quadratic (cubic with the text built by concatenation). The
interner gives every distinct residual node a number, from its constructor, its own data and its
children's numbers, so two residuals get the same number exactly when `key (collapseLoops g)` is
the same text: nested loops of one name collapse, and the re-entry mark is dropped, as they are
there. Shared parts are numbered once: a part already seen at this address has its number. The
interner holds every node it numbered, so no address is freed and reused while it is in use. -/

structure Interner where
  index : Std.HashMap (String × String × Array Nat) Nat := {}
  /-- each number's constructor and data, to see a loop inside a loop of the same name -/
  nodes : Array (String × String) := #[]
  memo : Std.HashMap USize Nat := {}
  keep : Array (Global String) := #[]
  deriving Inhabited

def Interner.node (it : Interner) (tag data : String) (kids : Array Nat) : Interner × Nat :=
  match it.index.get? (tag, data, kids) with
  | some i => (it, i)
  | none =>
    let i := it.nodes.size
    ({ it with index := it.index.insert (tag, data, kids) i, nodes := it.nodes.push (tag, data) }, i)

/-- The plain definition: every part walked, shared or not (used for its meaning). -/
partial def Interner.numberRef (it : Interner) : Global String → Interner × Nat
  | g => step it g numberRef
where
  step (it : Interner) (g : Global String) (rec : Interner → Global String → Interner × Nat) : Interner × Nat :=
    let many := fun (it : Interner) (gs : List (Global String)) =>
      gs.foldl (fun (acc : Interner × Array Nat) x => let (it, i) := rec acc.1 x; (it, acc.2.push i)) (it, #[])
    match g with
    | .done => it.node "." "" #[]
    | .msg i k => let (it, a) := rec it k
      it.node "m" s!"{i.id.getD ""},{i.label},{i.src},{i.dst},{i.cause.getD ""}" #[a]
    | .act r l k => let (it, a) := rec it k; it.node "a" s!"{r},{l}" #[a]
    | .choice bs k => let (it, ids) := many it (bs ++ [k]); it.node "c" (toString bs.length) ids
    | .par bs k => let (it, ids) := many it (bs ++ [k]); it.node "p" (toString bs.length) ids
    | .join n bs k => let (it, ids) := many it (bs ++ [k]); it.node "j" s!"{n},{bs.length}" ids
    | .loop n b =>
      let (it, a) := rec it b
      -- a loop directly inside a loop of the same name is that loop (collapseLoops)
      if it.nodes[a]? == some ("l", n) then (it, a) else it.node "l" n #[a]
    | .var n => it.node "v" n #[]
    | .sessions b k => let (it, ids) := many it [b, k]; it.node "s" "" ids
    | .box n b k =>
      -- the re-entry mark is no part of the state (collapseLoops drops it)
      match k with
      | .done => if n == Global.reentryName then rec it b else let (it, ids) := many it [b, k]; it.node "b" n ids
      | _ => let (it, ids) := many it [b, k]; it.node "b" n ids

/-- The same, numbering each part shared in memory once, and holding it so its address stays its own. -/
unsafe def Interner.numberUnsafe (it : Interner) (g : Global String) : Interner × Nat :=
  let rec go (it : Interner) (g : Global String) : Interner × Nat :=
    let p := ptrAddrUnsafe g
    match it.memo.get? p with
    | some i => (it, i)
    | none =>
      let (it, i) := numberRef.step it g go
      ({ it with memo := it.memo.insert p i, keep := it.keep.push g }, i)
  go it g

@[implemented_by Interner.numberUnsafe]
def Interner.number (it : Interner) (g : Global String) : Interner × Nat := it.numberRef g

/-- A state's name by number: its residual's number and the set of names it bound, as graphKey. -/
def Interner.stateName (it : Interner) (st : State) : Interner × String :=
  let (it, i) := it.number st.g
  (it, s!"{i}|{(st.bind.map (·.1)).eraseDups.mergeSort (· ≤ ·)}")

/-- The most states one session's graph may have before a check stops and says it was not checked. -/
def graphMaxStates : Nat := 20000

def stateKey (s : State) : String := key s.g ++ "|" ++ toString (s.bind.map fun (a, b) => a ++ "=" ++ b)

/-- Whether `box m b` is a `continue` back to a loop entered with no event since, whose labels `inside`
holds: it offers nothing it did not offer then. Only a `continue` carries the re-entry mark, so an
inner loop of the same label is entered as the new loop it is. -/
def comeRound (inside : List String) (m : String) : Global String → Bool
  | .loop n _ => m == Global.reentryName && inside.contains n
  | _ => false

/-- What the protocol allows next, for messages. -/
partial def heads (fuel : Nat := 32) : Global String → List String
  | .msg i _ => [s!"{i.label} from {i.src} to {i.dst}"]
  | .act r l _ => [s!"{l} at {r}"]
  | .choice bs k => bs.flatMap (heads fuel) ++ (if bs.any nullable then heads fuel k else [])
  | .par bs k => bs.flatMap (heads fuel) ++ (if bs.all nullable then heads fuel k else [])
  | .join n bs k => bs.flatMap (heads fuel) ++ (if (bs.filter nullable).length ≥ n then heads fuel k else [])
  | .loop n b => if fuel == 0 then [] else heads (fuel - 1) (subst n (.loop n b) b)
  | .sessions _ k => heads fuel k
  | .box _ b k => heads fuel (Global.andThen b k)
  | .var _ | .done => []

/-- The states after one event. With `ignoreCause`, causes are not compared (used only to say
whether an event fits apart from its cause). -/
partial def step (e : LogEvent) (fuel : Nat) (ignoreCause : Bool) (s : State)
    (look : String → Option (List (String × Where.Value)) := fun _ => none) (ignoreGuard : Bool := true)
    (inside : List String := []) : List State :=
  let causeOk (c : Option String) : Bool :=
    match c with
    | none => true
    | some y => ignoreCause || match s.bind.lookup y with
      | some ev => e.cause == some ev
      | none => false
  let bindId (id : Option String) : List (String × String) :=
    match id with | some x => (x, e.id) :: s.bind.filter (·.1 != x) | none => s.bind
  let go := fun st => step e fuel ignoreCause st look ignoreGuard inside
  match s.g with
  | .done | .var _ => []
  | .msg i k =>
    if !e.isAct && i.label == e.label && i.src == e.src && i.dst == e.dst && causeOk i.cause then
      let moved : State := { s with g := k, bind := bindId i.id }
      if ignoreGuard then [moved] else
      -- each echo: the event's field against the same field of the event it answers
      -- (selfhost.session.identity.echo); a mismatch turns it away, a value not logged is unchecked
      let cause := i.cause.getD ""
      let causeFields := (s.bind.lookup cause).bind look
      let echoed : List (Sum String String) := i.echoes.filterMap fun f =>
        match e.fields.lookup f, causeFields.bind (·.lookup f) with
        | some a, some b => if a == b then none else some (.inl s!"{f} {a.render} does not echo {cause}.{f} {b.render}")
        | _, _ => some (.inr s!"echo {f}: {cause}.{f} or this {f} is not logged")
      if echoed.any (·.isLeft) then [] else
      let moved := { moved with unchecked := moved.unchecked ++ echoed.filterMap fun x => match x with
        | .inr w => some (e.id, w) | .inl _ => none }
      match i.guard with
      | some gd =>
        -- the message itself and the session's earlier named messages, with their logged fields
        let scope : String → Option (List (String × Where.Value)) := fun x =>
          if i.id == some x then some e.fields else (s.bind.lookup x).bind look
        match Where.run gd.text scope with
        | .yes => [moved]
        | .no => []
        | .unknown why => [{ moved with unchecked := moved.unchecked ++ [(e.id, s!"where {gd.text}: {why}")] }]
      | none => [moved]
    else []
  | .act r l k => if e.isAct && l == e.label && r == e.src then [{ s with g := k }] else []
  -- the branch taken, then what follows the choice (selfhost.session.choice-continuation)
  | .choice bs k => bs.flatMap fun b => go { s with g := Global.andThen b k }
  | .par bs k =>
    let moves := (List.range bs.length).flatMap fun idx =>
      (go { s with g := bs[idx]! }).map fun r => { r with g := .par (bs.set idx r.g) k }
    moves ++ (if bs.all nullable then go { s.pass bs with g := k } else [])
  | .join n bs k =>
    let moves := (List.range bs.length).flatMap fun idx =>
      (go { s with g := bs[idx]! }).map fun r => { r with g := .join n (bs.set idx r.g) k }
    -- once n branches are done, what follows runs beside the branches still going: nothing cancels
    let fired := if (bs.filter nullable).length ≥ n
      then go { s.pass (bs.filter nullable) with g := .par (k :: bs.filter (!nullable ·)) .done } else []
    moves ++ fired
  | .loop n b => if fuel == 0 then [] else
      step e (fuel - 1) ignoreCause { s with g := subst n (.loop n b) b } look ignoreGuard (n :: inside)
  -- nested instances belong to other session ids: the block is passed, and recorded when asked for
  | .sessions b k => go { s with g := k, opened := s.opened.map ((b, s.bind) :: ·) }
  | .box m b k => if comeRound inside m b then [] else go { s with g := Global.andThen b k }

/-- The where conditions of the messages at the head of `g` that `e` matches by label, roles and
cause: the guards that turned it away when nothing else matched. -/
partial def guardsAt (e : LogEvent) (fuel : Nat) (s : State) : List (String × Option String) :=
  let go := fun (g : Global String) => guardsAt e fuel { s with g }
  match s.g with
  | .msg i _ =>
    if !e.isAct && i.label == e.label && i.src == e.src && i.dst == e.dst then
      (match i.guard with | some gd => [(gd.text, i.id)] | none => []) ++
        i.echoes.map fun f => (s!"{i.id.getD i.label}.{f} = {i.cause.getD ""}.{f} (echo)", i.id)
    else []
  | .choice bs k => bs.flatMap go ++ (if bs.any nullable then go k else [])
  | .par bs k => bs.flatMap go ++ (if bs.all nullable then go k else [])
  | .join n bs k => bs.flatMap go ++ (if (bs.filter nullable).length ≥ n then go k else [])
  | .loop n b => if fuel == 0 then [] else guardsAt e (fuel - 1) { s with g := subst n (.loop n b) b }
  | .sessions _ k => go k
  | .box _ b k => go (Global.andThen b k)
  | _ => []

def maxStates : Nat := 512

/-- The states without repeats, in order, compared by residual number and bindings: what stateKey
compares, without writing the residual out as text at every step (selfhost.session.long-protocols). -/
def dedupeStates (it : Interner) (sts : List State) : Interner × List State := Id.run do
  let mut it := it
  let mut keys : Std.HashSet String := {}
  let mut out : Array State := #[]
  for st in sts do
    let (it', n) := it.number st.g
    it := it'
    let k := s!"{n}|{st.bind.map fun (a, b) => a ++ "=" ++ b}"
    if !keys.contains k then
      keys := keys.insert k
      out := out.push st
  return (it, out.toList)

structure SessionResult where
  session  : String
  events   : Nat
  complete : Bool
  /-- the first problem: the event's id and what went wrong -/
  problem  : Option (String × String)
  /-- where conditions that could not be decided: (event id, why) -/
  unchecked : List (String × String) := []
  deriving Repr

def checkSession (g : Global String) (sid : String) (evs : List LogEvent) (allowIncomplete : Bool)
    (maxStates : Nat := maxStates) (cutOff : State → Bool := fun _ => false) : SessionResult := Id.run do
  let mut states : List State := [{ g, bind := [] }]
  -- a set of the ids seen, a map of each event's fields, and states numbered: each step costs what
  -- it adds, not the run so far (selfhost.session.long-protocols)
  let mut seen : Std.HashSet String := {}
  let mut it : Interner := {}
  let fieldsById : Std.HashMap String (List (String × Where.Value)) :=
    evs.foldl (fun m e => if m.contains e.id then m else m.insert e.id e.fields) {}
  let mut count := 0
  for e in evs do
    if seen.contains e.id then
      return { session := sid, events := count, complete := false, problem := some (e.id, s!"event id {e.id} appears twice") }
    if let some c := e.cause then
      if !seen.contains c then
        return { session := sid, events := count, complete := false,
                 problem := some (e.id, s!"{e.label}'s cause {c} is not an earlier event of session {sid}") }
    let look : String → Option (List (String × Where.Value)) := fun x => fieldsById.get? x
    let next := states.flatMap fun st => step e 64 false st look false
    let (it', next) := dedupeStates it next
    it := it'
    if next.isEmpty && !(states.flatMap (step e 64 false)).isEmpty then
      -- it fits a message whose where condition is false: name the condition and what it read
      let why := (states.flatMap fun st => (guardsAt e 64 st).map fun (text, mid) =>
        let scope : String → Option (List (String × Where.Value)) := fun x =>
          if mid == some x then some e.fields else (st.bind.lookup x).bind look
        let read := Where.readings text scope
        s!"where {text} is false" ++ (if read.isEmpty then "" else s!": {read}")).eraseDups
      return { session := sid, events := count, complete := false,
               problem := some (e.id, s!"{e.label} from {e.src} to {e.dst} breaks its condition: " ++ "; ".intercalate why) }
    if next.isEmpty then
      let allowed := (states.flatMap fun st => heads 32 st.g).eraseDups
      let what := if e.isAct then s!"{e.label} at {e.src}" else s!"{e.label} from {e.src} to {e.dst}"
      let causeNote := if (states.flatMap (step e 64 true)).isEmpty
        then "" else " (its label and roles fit, but its cause does not)"
      let allowedText := if allowed.isEmpty then "nothing: the protocol has ended" else ", ".intercalate allowed
      return { session := sid, events := count, complete := false,
               problem := some (e.id, s!"{what} is not allowed here{causeNote}; the protocol allows {allowedText}") }
    if next.length > maxStates then
      return { session := sid, events := count, complete := false,
               problem := some (e.id, s!"more than {maxStates} protocol states explain this run; the check stopped without accepting it ({CallLimits.raise "conformStates" maxStates})") }
    states := next
    seen := seen.insert e.id
    count := count + 1
  let complete := states.any fun st => nullable st.g || cutOff st
  let unchecked := ((states.find? (nullable ·.g)).getD (states.headD default)).unchecked
  if complete || allowIncomplete then
    return { session := sid, events := count, complete, problem := none, unchecked }
  let allowed := (states.flatMap fun st => heads 32 st.g).eraseDups
  return { session := sid, events := count, complete := false,
           problem := some ((evs.getLast?.map (·.id)).getD "", s!"the session stops early; the protocol still expects {", ".intercalate allowed}") }

/-- One step a protocol allows next: a message, with the event its cause must name, or an event. -/
structure NextStep where
  label : String
  src   : String
  /-- the receiver; for an event, the role that performs it -/
  dst   : String
  isAct : Bool := false
  /-- the id of the earlier event this step must give as its cause, when the protocol names one -/
  cause : Option String := none
  /-- the innermost group the message is written in (selfhost.session.group): shown, never compared -/
  group : Option String := none
  /-- marked breach (selfhost.logic.deontic): shown to the logic as the atom violated, never compared -/
  breach : Bool := false
  /-- who has verified whom on the step's connection (selfhost.session.tls): shown to the logic as
  the atom identified, never compared -/
  verifiedReceiver : Bool := false
  verifiedSender : Bool := false
  /-- what the deployment says of its link (selfhost.transport.plaintext): shown to the logic as the
  atoms onNet and sealed, never compared -/
  onNet : Bool := false
  sealed : Bool := false
  deriving Repr, Inhabited

/-- Steps are equal by what a run must do (label, roles, act, cause); the group backpointer is left out,
so representing groups changes no typestate and no verdict (selfhost.session.group). -/
instance : BEq NextStep where
  beq a b := a.label == b.label && a.src == b.src && a.dst == b.dst && a.isAct == b.isAct && a.cause == b.cause

/-- The steps a protocol state allows next, with causes resolved through the run's bindings. `inside`
holds the loops entered with no event since: coming round to one again offers nothing new. -/
partial def nextOf (bind : List (String × String)) (fuel : Nat := 32) (g : Global String) (inside : List String := []) : List NextStep :=
  let go := fun g => nextOf bind fuel g inside
  match g with
  | .msg i _ => [{ label := i.label, src := i.src, dst := i.dst, cause := i.cause.bind (fun y => bind.lookup y), group := i.group, breach := i.breach, verifiedReceiver := i.verifiedReceiver, verifiedSender := i.verifiedSender, onNet := i.onNet, sealed := i.sealed }]
  | .act r l _ => [{ label := l, src := r, dst := r, isAct := true }]
  | .choice bs k => bs.flatMap go ++ (if bs.any nullable then go k else [])
  | .par bs k => bs.flatMap go ++ (if bs.all nullable then go k else [])
  | .join n bs k => bs.flatMap go ++ (if (bs.filter nullable).length ≥ n then go k else [])
  | .loop n b => if fuel == 0 then [] else nextOf bind (fuel - 1) (subst n (.loop n b) b) (n :: inside)
  | .sessions _ k => go k
  | .box m b k => if comeRound inside m b then [] else go (Global.andThen b k)
  | .var _ | .done => []

/-- Nested `accept` blocks taken as one instance each, in place. -/
partial def inlineNested : Global String → Global String
  | .msg i k => .msg i (inlineNested k)
  | .act a l k => .act a l (inlineNested k)
  | .choice bs k => .choice (bs.map inlineNested) (inlineNested k)
  | .par bs k => .par (bs.map inlineNested) (inlineNested k)
  | .join n bs k => .join n (bs.map inlineNested) (inlineNested k)
  | .loop n b => .loop n (inlineNested b)
  | .var n => .var n
  | .sessions b k => Global.andThen (inlineNested b) (inlineNested k)
  | .box n b k => .box n (inlineNested b) (inlineNested k)
  | .done => .done

/-- The protocol states that explain a run of one session, or the first problem with it. -/
def statesAfter (g : Global String) (evs : List LogEvent) : Except String (List State) := do
  let r := checkSession g "walk" evs true
  if let some (e, why) := r.problem then throw s!"event {e}: {why}"
  let mut states : List State := [{ g, bind := [] }]
  let mut it : Interner := {}
  for e in evs do
    let next := states.flatMap (step e 64 false)
    let (it', next) := dedupeStates it next
    it := it'
    states := next
  return states

end Conform

/-- What may happen next in one session after `log` (its events, in order): every step some state
that explains the run allows, and whether the session may stop here. With `accept { body }` at the
top the session is one instance of the body; nested `accept` blocks are played once, in place. A run the protocol does not allow is an error naming
its first problem. -/
def Global.next (g : Global String) (log : List LogEvent) : Except String (List Conform.NextStep × Bool) := do
  let body := match g with | .sessions b _ => b | other => other
  -- a walk plays one instance of each nested accept block where it happens (a service's own
  -- session, such as sending a text), so the steps of services appear in the walk too
  let body := Conform.inlineNested body
  let states ← Conform.statesAfter body log
  let steps := (states.flatMap fun st => Conform.nextOf st.bind 32 st.g).eraseDups
  return (steps, states.any (Conform.nullable ·.g))

/-- What may happen next in one session after `log`, its nested `accept` blocks left to their own
sessions, as conformance replays them: a parent whose children are sessions of their own
(selfhost.session.identity.children). -/
def Global.nextOwn (g : Global String) (log : List LogEvent) : Except String (List Conform.NextStep) := do
  let states ← Conform.statesAfter g log
  return (states.flatMap fun st => Conform.nextOf st.bind 32 st.g).eraseDups

namespace Conform

/-- The accept blocks a session can start here without another event of its own: each block's body,
and what is left of `g` once it has started. A block inside a choice's branch takes that branch. -/
partial def startable (fuel : Nat) (g : Global String) (inside : List String := []) : List (Global String × Global String) :=
  let startable := fun fuel g => startable fuel g inside
  match g with
  | .sessions b k => (b, k) :: (startable fuel k).map fun (c, k') => (c, .sessions b k')
  | .choice bs k => bs.flatMap fun b => startable fuel (Global.andThen b k)
  | .par bs k =>
    ((List.range bs.length).flatMap fun i => (startable fuel bs[i]!).map fun (c, b') => (c, .par (bs.set i b') k)) ++
      (if bs.all nullable then startable fuel k else [])
  | .join n bs k =>
    ((List.range bs.length).flatMap fun i => (startable fuel bs[i]!).map fun (c, b') => (c, .join n (bs.set i b') k)) ++
      (if (bs.filter nullable).length ≥ n then startable fuel (.par (k :: bs.filter (!nullable ·)) .done) else [])
  | .loop n b => if fuel == 0 then [] else
      Conform.startable (fuel - 1) (subst n (.loop n b) b) (n :: inside)
  | .box m b k => if comeRound inside m b then [] else startable fuel (Global.andThen b k)
  | _ => []

/-- The ids the messages of `g` name as their causes. -/
partial def causesIn : Global String → List String
  | .msg i k => i.cause.toList ++ causesIn k
  | .act _ _ k => causesIn k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap causesIn ++ causesIn k
  | .loop _ b => causesIn b
  | .sessions b k | .box _ b k => causesIn b ++ causesIn k
  | .var _ | .done => []

/-- A conversation with the sessions of its accept blocks: its own state, the sessions running beside
it, the blocks it has passed whose session has not started, and the blocks whose session has. A block
is known by its body's number. Nothing waits for a session, and none has to start; each block's runs
at most once. -/
structure World where
  main : State
  /-- the labels that end some block's sessions, and those sent so far, each with its two roles
  (selfhost.session.accept-until) -/
  enders : List String := []
  ended : List (String × String × String) := []
  kids : List (Nat × State) := []
  waiting : List (Nat × Global String × List (String × String)) := []
  used : List Nat := []
  deriving Inhabited

/-- Whether a message between `a` and `b` is a message between `c` and `d`, either way. -/
def samePair (a b c d : String) : Bool := (a == c && b == d) || (a == d && b == c)

/-- Whether `b` owes `a` an answer at `g`: the next message between them is one of `b`'s that names a
cause, and the session cannot stop without one. -/
def owes (a b : String) (g : Global String) : Bool :=
  let (firsts, ends) := Global.firstBetween a b g
  !ends && firsts.any fun i => i.src == b && i.cause.isSome

/-- Whether a message has ended the sessions these labels end. -/
def World.over (w : World) (untils : List String) : Bool := w.ended.any fun (l, _, _) => untils.contains l

/-- Whether the end of a session leaves it this step: none between the two roles it ended for. -/
def World.allowed (w : World) (st : State) (n : NextStep) : Bool :=
  n.isAct || !(w.ended.any fun (l, a, b) => st.untils.contains l && samePair n.src n.dst a b)

/-- Whether this step may come now: a message that ends sessions waits until its sender is owed no
answer in any of them. -/
def World.ready (w : World) (n : NextStep) : Bool :=
  n.isAct || !w.enders.contains n.label ||
    w.kids.all fun (_, st) => !(st.untils.contains n.label && owes n.src n.dst st.g)

/-- Whether a session has any step left. -/
def World.moves (w : World) (st : State) : Bool :=
  (nextOf st.bind 32 st.g).any (w.allowed st) || (!w.over st.untils && !(startable 32 st.g).isEmpty)

/-- The world after a step: when it ends sessions, those with no step left are dropped, and so are the
blocks still waiting to start one. -/
def World.finish (w : World) (n : NextStep) : World :=
  if n.isAct || !w.enders.contains n.label || w.ended.any (·.1 == n.label) then w else
    let w := { w with ended := ((n.label, n.src, n.dst) :: w.ended).mergeSort (fun a b => a.1 ≤ b.1) }
    { w with waiting := w.waiting.filter fun (_, b, _) => !w.over (Global.peel b).1
             kids := w.kids.filter fun (_, st) => !w.over st.untils || w.moves st }

/-- The world with the blocks a step passed now waiting, each once; `untils` are the messages that end
the session that passed them, which end theirs too. -/
def World.opening (w : World) (it : Interner) (os : List (Global String × List (String × String))) (untils : List String := []) : Interner × World :=
  os.foldl (fun (it, w) (b, bind) =>
    let b := Global.untilEach untils b
    let (it, n) := it.number b
    if w.over (Global.peel b).1 || w.used.contains n || w.waiting.any (·.1 == n) then (it, w) else
      -- of the names bound so far, a session can only answer those its messages name as a cause
      let causes := causesIn b
      (it, { w with waiting := (w.waiting ++ [(n, b, bind.filter (causes.contains ·.1))]).mergeSort (fun a b => a.1 ≤ b.1) })) (it, w)

/-- The world with the blocks `p` can pass and come back to where it is now waiting: a loop that only
serves sessions never leaves its place, so passing them is no step of its own. -/
def World.settle (w : World) (it : Interner) (p : State) : Interner × World := Id.run do
  let mut it := it
  let (it', here) := it.number p.g
  it := it'
  let mut back : List (Global String × List (String × String)) := []
  for (b, g') in startable 32 p.g do
    let (it', n) := it.number g'
    it := it'
    if n == here then back := back ++ [(b, p.bind)]
  return w.opening it back p.untils

/-- A world's name: its conversation's as before, then its sessions and blocks, if it has any. -/
def World.name (w : World) (it : Interner) : Interner × String :=
  let (it, m) := it.stateName w.main
  if w.kids.isEmpty && w.waiting.isEmpty && w.used.isEmpty && w.ended.isEmpty then (it, m) else
    let (it, ks) := w.kids.foldl (fun (it, ks) (n, st) => let (it, k) := it.stateName st; (it, ks ++ [s!"{n}:{k}"])) (it, [])
    (it, s!"{m};{ks};{w.waiting.map fun (n, _, b) => (n, b.map Prod.fst)};{w.used}" ++ (if w.ended.isEmpty then "" else s!";{w.ended.map (·.1)}"))

/-- The conversation and every session running beside it may stop here. -/
def World.mayStop (w : World) : Bool := nullable w.main.g && w.kids.all (nullable ·.2.g)

/-- Every step of one conversation or session at `p`, with the world it leads to; `put` writes the
conversation back. Starting an accept block's session is its first step. -/
partial def World.steps (id : String) (it : Interner) (w : World) (p : State) (put : World → State → World) :
    Interner × List (NextStep × World) := Id.run do
  let mut it := it
  let mut out : Array (NextStep × World) := #[]
  for n in (nextOf p.bind 32 p.g).eraseDups do
    if !(w.allowed p n && w.ready n) then continue
    let e : LogEvent := { id, src := n.src, dst := n.dst, label := n.label, cause := n.cause, isAct := n.isAct }
    for st in step e 64 false { p with opened := some [] } do
      let st' := { st with opened := none }
      let (it', w') := ((put w st').finish n).opening it (st.opened.getD []).reverse p.untils
      let (it', w') := w'.settle it' st'
      it := it'
      out := out.push (n, w')
  for (b, g') in startable 32 p.g do
    let b := Global.untilEach p.untils b
    if w.over (Global.peel b).1 then continue
    let (it', w') := w.opening it [(b, p.bind)]
    it := it'
    let (it', n) := it.number b
    it := it'
    -- a block already waiting is started from there
    if !w.used.contains n && !w.waiting.any (·.1 == n) then
      if let some (_, _, bind) := w'.waiting.find? (·.1 == n) then
        let (it', more) := World.steps id it (begun (put w' { p with g := g' }) n) (fresh b bind) (kid n)
        it := it'
        out := out ++ more
  return (it, out.toList)
where
  /-- block n's session has started -/
  begun (w : World) (n : Nat) : World :=
    { w with waiting := w.waiting.filter (·.1 != n), used := (n :: w.used).mergeSort (· ≤ ·) }
  /-- a session of the block with this body, at its start -/
  fresh (b : Global String) (bind : List (String × String)) : State :=
    let (untils, g) := Global.peel b
    { g, bind, untils }
  /-- session n is now at `st`; one with nothing left to do is dropped -/
  kid (n : Nat) (w : World) (st : State) : World :=
    let rest := w.kids.filter (·.1 != n)
    if (nullable st.g || w.over st.untils) && !w.moves st then { w with kids := rest }
    else { w with kids := ((n, st) :: rest).mergeSort (fun a b => a.1 ≤ b.1) }

/-- Every step of a world: its conversation's, its sessions', and the first of each waiting block's. -/
def World.next (id : String) (it : Interner) (w : World) : Interner × List (NextStep × World) := Id.run do
  let (it, out) := World.steps id it w w.main fun w st => { w with main := st }
  let mut it := it
  let mut out := out
  for (n, st) in w.kids do
    let (it', more) := World.steps id it w st (World.steps.kid n)
    it := it'
    out := out ++ more
  for (n, b, bind) in w.waiting do
    let (it', more) := World.steps id it (World.steps.begun w n) (World.steps.fresh b bind) (World.steps.kid n)
    it := it'
    out := out ++ more
  return (it, out)

/-- The world a conversation starts in. -/
def World.start (body : Global String) : Interner × World :=
  let first : State := { g := body, bind := [] }
  ({ main := first, enders := ((Global.nests body).flatMap (·.1)).eraseDups } : World).settle {} first

end Conform

/-- One conversation of a protocol as a state graph, for temporal properties: the states conformance
explores (residual global types with their bindings), every step between them, and the states where
it may stop. The session of a nested `accept` block runs beside the conversation once the
conversation has reached the block, at most once, or never (`Conform.World`), as conformance lets it.
At most `maxNodes` states. -/
structure StateGraph where
  states    : List String
  terminals : List String
  /-- source, target, step -/
  edges     : List (String × String × Conform.NextStep)

def Global.stateGraph (g : Global String) (maxNodes : Nat := Conform.graphMaxStates) : Except String StateGraph := Id.run do
  let body := match g with | .sessions b _ => b | other => other
  -- hash maps and an array queue: the search is linear in states and steps, so the bound can be large
  let (it, start) := Conform.World.start body
  -- states named by number, not by their residual's text (selfhost.session.long-protocols)
  let (it0, startName) := start.name it
  let mut it := it0
  let mut names : Std.HashMap String Nat := (({} : Std.HashMap String Nat).insert startName 0)
  let mut queue : Array Conform.World := #[start]
  let mut head := 0
  let mut seen : Std.HashSet (Nat × Nat × String) := {}
  let mut edges : Array (String × String × Conform.NextStep) := #[]
  let mut terminals : Array String := #[]
  let mut fresh := 0
  while head < queue.size do
    let st := queue[head]!
    let srcN := head
    head := head + 1
    let src := s!"s{srcN}"
    if st.mayStop then terminals := terminals.push src
    fresh := fresh + 1
    let (it', nexts) := st.next s!"g{fresh}" it
    it := it'
    for (n, st') in nexts do
        let (it', k) := st'.name it
        it := it'
        let dstN ← match names.get? k with
          | some d => pure d
          | none =>
            if names.size ≥ maxNodes then
              return .error s!"more than {maxNodes} protocol states; the property was not checked; {LeanFM.CallLimits.raise "states" maxNodes}"
            let d := names.size
            names := names.insert k d
            queue := queue.push st'
            pure d
        let ek := (srcN, dstN, s!"{n.label}|{n.src}|{n.dst}|{n.isAct}|{n.cause.getD ""}")
        if !seen.contains ek then
          seen := seen.insert ek
          edges := edges.push (src, s!"s{dstN}", n)
  return .ok { states := (List.range names.size).map (s!"s{·}"), terminals := terminals.toList, edges := edges.toList }

/-- The state graph with the session of each accept block played once, where the block stands: smaller,
for questions that do not turn on what else may happen meanwhile (what may follow a message in its own
thread, whether some thread has a trap, where one role rests). Not for a verdict about the whole
conversation, in which those sessions are optional and run beside the rest: `stateGraph` answers those. -/
def Global.stateGraphInPlace (g : Global String) (maxNodes : Nat := Conform.graphMaxStates) : Except String StateGraph :=
  (Conform.inlineNested g).stateGraph maxNodes

/-- The labels one conversation can start with. -/
def Global.firstLabels (g : Global String) : List String :=
  let body := match g with | .sessions b _ => b | other => other
  let (it, start) := Conform.World.start body
  ((start.next "g" it).2.map (·.1.label)).eraseDups

/-- The bodies of the accept blocks nested in `g` at any depth, outermost first: the scopes a child
session can be replayed against (selfhost.session.identity.children). -/
partial def Global.allNestedSessions (g : Global String) : List (Global String) :=
  (Global.nestedSessions g).flatMap fun b => b :: Global.allNestedSessions b

/-- How far into a session's events a check got: the position of its problem's event, the event
count for a problem with no event (the session stopped early) or for no problem. -/
def Conform.problemAt (evs : List LogEvent) (r : Conform.SessionResult) : Nat :=
  match r.problem with
  | some (id, _) => (evs.findIdx? (·.id == id)).getD evs.length
  | none => evs.length

/-- A session of a block that ends, held to its end (selfhost.session.accept-until). `m` is the event
that ended it; `log` is the whole log in the order its links give. -/
def Conform.endedBy (body : Global String) (sid : String) (log : List LogEvent) (m : LogEvent)
    (r : Conform.SessionResult) (allowIncomplete : Bool) (maxStates : Nat) : Conform.SessionResult := Id.run do
  let at_ := (log.findIdx? (·.id == m.id)).getD log.length
  let before := (log.take at_).filter (·.session == sid)
  let after := (log.drop at_).filter (·.session == sid)
  let whole := before ++ after
  let pair := fun (e : LogEvent) => !e.isAct && Conform.samePair e.src e.dst m.src m.dst
  let states := (Conform.statesAfter body before).toOption.getD []
  let bad := fun (e : String) (why : String) => { r with complete := false, problem := some (e, why) }
  if before.isEmpty then
    if let some e := after.head? then
      return bad e.id s!"{e.label} starts a session after {m.label} (event {m.id}), which ended the block's sessions: none starts after it"
  if let some e := after.find? pair then
    return bad e.id <| s!"{e.label} from {e.src} to {e.dst} comes after {m.label} (event {m.id}), which ended this session between {m.src} and {m.dst}" ++
      (if e.src == m.dst && e.cause.isSome then s!"; {m.src} sends {m.label} only when it is owed no answer" else "")
  if !states.isEmpty && states.all fun st => Conform.owes m.src m.dst st.g then
    return bad m.id s!"{m.src} sends {m.label} while {m.dst} still owes it an answer in session {sid}"
  if r.problem.isNone && r.complete then return r
  -- what is left can no longer come: the session was cut off, and is complete
  return Conform.checkSession body sid whole allowIncomplete maxStates fun st =>
    (Conform.nextOf st.bind 32 st.g).all fun n => !n.isAct && Conform.samePair n.src n.dst m.src m.dst

/-- Check a log against the protocol, session by session, in the order sessions first appear.
With `accept { body }` at the top, each session is checked against the body, or, when it does
not fit the body, against an `accept` block nested in it (a service's own session); a session
that fits none is reported against the one it fits longest. -/
def Global.conforms (g : Global String) (log : List LogEvent) (allowIncomplete := false)
    (maxStates : Nat := Conform.maxStates) (parentsOf : String → List String := fun _ => []) : List Conform.SessionResult :=
  let body := match g with | .sessions b _ => b | other => other
  -- a session of a nested accept block (a service's own session) is checked against that block
  let nested := Global.nests body
  let ids := (log.map (·.session)).eraseDups
  let ends := nested.any fun (ls, _, _) => !ls.isEmpty
  let found := ids.map fun sid =>
    let evs := log.filter (·.session == sid)
    let top := Conform.checkSession body sid evs allowIncomplete maxStates
    if top.problem.isNone then (sid, top, none) else
      let tries := nested.map fun (ls, b, around) => (Conform.checkSession b sid evs allowIncomplete maxStates, some (ls, b, around))
      match tries.find? (·.1.problem.isNone) with
      | some (r, n) => (sid, r, n)
      -- none fits: the one it fits longest names where the session went wrong, the top on a tie
      | none =>
        let (r, n) := tries.foldl (fun best r =>
          if Conform.problemAt evs r.1 > Conform.problemAt evs best.1 then r else best) (top, none)
        (sid, r, n)
  if !ends then found.map fun (_, r, _) => r else
  let bodyOf := fun (sid : String) => match found.find? (·.1 == sid) with
    | some (_, _, some (_, b, _)) => b
    | _ => body
  found.map fun (sid, r, n) => match n with
    | none => r
    | some (ls, b, around) =>
      if ls.isEmpty then r else
      -- the conversation a session belongs to: a parent that is one of the conversations around its
      -- block, or a parent's parent through such a one, never through a session it only joins
      let rec conversations (fuel : Nat) (s : String) : List String := match fuel with
        | 0 => []
        | fuel + 1 => ((parentsOf s).filter fun q => q != s && around.any (Conform.key · == Conform.key (bodyOf q))).flatMap
            fun q => q :: conversations fuel q
      let mine := (conversations (around.length + 1) sid).eraseDups
      let sent := log.filter fun e => !e.isAct && ls.contains e.label
      match sent.find? (mine.contains ·.session) with
      | some m => Conform.endedBy b sid log m r allowIncomplete maxStates
      | none => if !mine.isEmpty then r else match sent.head? with
        | none => r
        | some m => { r with unchecked := r.unchecked ++
            [(m.id, s!"the log does not say whose session {sid} is, so whether {m.label} ended it was not checked")] }

end LeanFM.Session
