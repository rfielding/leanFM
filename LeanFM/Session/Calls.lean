import LeanFM.Session.Global

/-!
# Calls and typestate, derived from a global type (clause selfhost.session.calls)

`cause` packages interactions into calls. A message whose cause chain reaches a request from its
receiver to its sender is a response to that request (the rule `Global.httpCuts` and
`Global.diagram` use too); anything else is a request. A request, the responses that answer it,
and the detail between them make one call: an HTTP operation with its status codes, or a function
from its parameters to its result. The detail of a call is every message its request causes,
directly or through others, except its responses and what they cause; requests in the detail are
calls nested inside it.

`Global.calls` lists a protocol's calls as that tree. `Local.typestate` reads one role's projection
as a typestate API: every state of the role is a type, every send, event or receive a method that
consumes the state and returns the next one, a select several methods on one state, an offer one
receive whose result is a sum. `prev` order (concurrency) is not here: it belongs to recorded runs.

Negative requirements: a response is never listed as a call of its own; a message is never placed
in the detail of a call whose response caused it; protocol text is shown, never interpreted.
-/

namespace LeanFM.Session

variable {R : Type}

/-- Every message once, in the order written; an included protocol's messages in place, kept at its
first appearance. -/
def Global.messages [ToString R] (g : Global R) : List (Interaction R) :=
  let key (i : Interaction R) :=
    s!"{i.id.getD ""}|{i.label}|{i.src}|{i.dst}|{i.cause.getD ""}"
  let rec go : Global R → List (Interaction R)
    | .msg i k => i :: go k
    | .act _ _ k => go k
    | .choice bs k | .par bs k | .join _ bs k => (bs.attach.flatMap fun ⟨b, _⟩ => go b) ++ go k
    | .loop _ b => go b
    | .sessions b k | .box _ b k => go b ++ go k
    | .var _ | .done => []
  (go g).foldl (fun acc i => if acc.any (key · == key i) then acc else acc ++ [i]) []

/-- A message with the request it answers, if it is a response. -/
structure Classified (R : Type) where
  msg : Interaction R
  answers : Option String

def Global.classify [DecidableEq R] [ToString R] (g : Global R) : List (Classified R) :=
  g.messages.foldl (fun acc m =>
    let rec walk : Option String → Nat → Option String
      | _, 0 | none, _ => none
      | some c, fuel + 1 => match acc.find? (·.msg.id == some c) with
        | some a =>
          if a.answers.isNone && a.msg.src == m.dst && a.msg.dst == m.src then some c
          else walk a.msg.cause fuel
        | none => none
    acc ++ [{ msg := m, answers := walk m.cause 64 }]) []

structure Call (R : Type) where
  request   : Interaction R
  responses : List (Interaction R)
  nested    : List (Call R)

namespace Calls

/-- The ids up `m`'s cause chain, nearest first. -/
def ancestors (ms : List (Classified R)) (m : Interaction R) : List String :=
  let rec go : Option String → Nat → List String
    | _, 0 | none, _ => []
    | some c, fuel + 1 => c :: go ((ms.find? (·.msg.id == some c)).bind (·.msg.cause)) fuel
  go m.cause 64

def responsesOf (ms : List (Classified R)) (r : String) : List (Interaction R) :=
  (ms.filter (·.answers == some r)).map (·.msg)

/-- Whether `m` is in the detail of request `r`: its cause chain reaches `r` before any of `r`'s
responses. -/
def inDetail (ms : List (Classified R)) (r : String) (m : Interaction R) : Bool :=
  let resp := (responsesOf ms r).filterMap (·.id)
  let rec go : List String → Bool
    | [] => false
    | a :: rest => if resp.contains a then false else if a == r then true else go rest
  go (ancestors ms m)

/-- The call `m` is nested in: the nearest request up its cause chain whose detail holds it. -/
def parent (ms : List (Classified R)) (m : Interaction R) : Option String :=
  (ancestors ms m).find? fun a =>
    (ms.any fun c => c.msg.id == some a && c.answers.isNone) && inDetail ms a m

end Calls

/-- Each message id made to name the message it names where it stands. A protocol may reuse an
id in many places (GoServer's included request protocols each call their request `q`), and
`classify` reads ids, so without this every response to any `q` answered every `q`. A message's
id becomes `id#Label`, and a cause is renamed to the message its id names in scope: the nearest
one before it on its path. The same message copied into several branches keeps one name. -/
partial def Global.scopeIds (g : Global R) (scope : List (String × String) := []) : Global R :=
  let rename (i : Interaction R) : Interaction R × List (String × String) :=
    let id' := i.id.map fun x => s!"{x}#{i.label}"
    let cause' := i.cause.map fun c => (scope.lookup c).getD c
    let scope' := match i.id, id' with
      | some x, some y => (x, y) :: scope
      | _, _ => scope
    ({ i with id := id', cause := cause' }, scope')
  -- the ids a branch binds, for what follows the branches
  let rec bound : Global R → List (String × String)
    | .msg i k => (match i.id with | some x => [(x, s!"{x}#{i.label}")] | none => []) ++ bound k
    | .act _ _ k => bound k
    | .choice bs k | .par bs k | .join _ bs k => bs.flatMap bound ++ bound k
    | .loop _ b => bound b
    | .sessions b k | .box _ b k => bound b ++ bound k
    | .var _ | .done => []
  match g with
  | .msg i k => let (i', sc) := rename i; .msg i' (Global.scopeIds k sc)
  | .act r l k => .act r l (Global.scopeIds k scope)
  | .choice bs k => .choice (bs.map (Global.scopeIds · scope)) (Global.scopeIds k (bs.flatMap bound ++ scope))
  | .par bs k => .par (bs.map (Global.scopeIds · scope)) (Global.scopeIds k (bs.flatMap bound ++ scope))
  | .join n bs k => .join n (bs.map (Global.scopeIds · scope)) (Global.scopeIds k (bs.flatMap bound ++ scope))
  | .loop n b => .loop n (Global.scopeIds b scope)
  | .sessions b k => .sessions (Global.scopeIds b scope) (Global.scopeIds k scope)
  | .box n b k => .box n (Global.scopeIds b scope) (Global.scopeIds k scope)
  | .var n => .var n
  | .done => .done

/-- An id as written, without the `#Label` that `scopeIds` gave it. -/
def Calls.written (i : Interaction R) : Interaction R :=
  { i with id := i.id.map (fun x => (x.splitOn "#").head!), cause := i.cause.map (fun x => (x.splitOn "#").head!) }

partial def Call.written (c : Call R) : Call R :=
  { request := Calls.written c.request, responses := c.responses.map Calls.written, nested := c.nested.map Call.written }

def Global.calls [DecidableEq R] [ToString R] (g0 : Global R) : List (Call R) :=
  let g := g0.scopeIds
  let ms := g.classify
  let requests := (ms.filter (·.answers.isNone)).map (·.msg)
  let rec build (fuel : Nat) (under : Option String) : List (Call R) :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      (requests.filter (Calls.parent ms · == under)).map fun r =>
        { request := r
          responses := match r.id with | some id => Calls.responsesOf ms id | none => []
          nested := match r.id with | some id => build fuel (some id) | none => [] }
  (build 16 none).map Call.written

/-- HTTP shape, where the fields say it. A message with a status is a response, so its cause
chain reaches the request it answers (a message from its receiver to its sender); a message with a
route is a request, so it answers nothing. The request a status answers need not have a route:
`SendCode from Auth to Sms` answered by `Queued ... status 202` is a call over some other transport.
A protocol with neither routes nor statuses has nothing to check. -/
def Global.httpIssues [DecidableEq R] [ToString R] (g : Global R) : List String :=
  let ms := g.scopeIds.classify
  let label (id : String) := ((ms.find? (·.msg.id == some id)).map (·.msg.label)).getD id
  let responses := ms.flatMap fun c =>
    let m := c.msg
    match m.status, c.answers with
    | some s, none =>
      [s!"{m.label} has status {s}, so it is a response, but no request from {m.dst} to {m.src} is up its cause chain; give it the request it answers as its cause"]
    | _, _ => []
  let requests := ms.flatMap fun c => match c.msg.route, c.answers with
    | some rt, some r =>
      [s!"{c.msg.label} has route {rt}, so it is a request, but its cause chain makes it a response to {label r}"]
    | _, _ => []
  (responses ++ requests).eraseDups

def Interaction.withStatus (i : Interaction R) : String :=
  i.label ++ (match i.status with | some s => s!" {s}" | none => "")

partial def Call.lines [ToString R] (ind : String) (c : Call R) : List String :=
  let r := c.request
  let name := (match r.id with | some x => s!"{x}: " | none => "") ++ r.label
  let ret := if c.responses.isEmpty then "no reply"
    else " | ".intercalate (c.responses.map Interaction.withStatus)
  let route := match r.route with | some x => s!"  {x}" | none => ""
  s!"{ind}{name}  {r.src} -> {r.dst}{route}" :: s!"{ind}  returns {ret}" ::
    c.nested.flatMap (Call.lines (ind ++ "    "))

/-- The calls of a protocol, two lines each (the request, then what it returns), nested calls
indented under the call they serve. -/
def Global.callsText [DecidableEq R] [ToString R] (g : Global R) : String :=
  "\n".intercalate (g.calls.flatMap (Call.lines ""))

/-! ## Typestate -/

/-- What one alternative of a receive offers: a message, nothing (the role takes no part in that
branch), or a branch the role enters some other way. -/
inductive OfferAlt (R : Type) where
  | recv (fromRole : R) (label : String) (next : String)
  | nothing
  | other (next : String)
  deriving Repr, Inhabited

/-- One method of a typestate state; `next` names the state it returns. -/
inductive Method (R : Type) where
  | send (to : R) (label : String) (next : String)
  | recv (fromRole : R) (label : String) (next : String)
  | act (label : String) (next : String)
  | offer (alts : List (OfferAlt R))
  | fork (branches : List String) (next : String) (need : Option Nat := none)
  | serve (body : String) (next : String)
  | cont (next : String)
  | stop
  deriving Repr, Inhabited

namespace Typestate

structure St (R : Type) where
  n : Nat := 0
  methods : List (Nat × Method R) := []

abbrev M (R : Type) := StateM (St R)

def fresh : M R Nat := modifyGet fun s => (s.n, { s with n := s.n + 1 })
def method (i : Nat) (m : Method R) : M R Unit := modify fun s => { s with methods := s.methods ++ [(i, m)] }
def nm (i : Nat) : String := s!"S{i}"

/-- `a` then `b`: `b` replaces every place `a` ends. -/
partial def append : Local R → Local R → Local R
  | .send t l k, b => .send t l (append k b)
  | .recv f l k, b => .recv f l (append k b)
  | .act l k, b => .act l (append k b)
  | .select bs k, b => .select bs (append k b)
  | .offer bs k, b => .offer bs (append k b)
  | .par bs k, b => .par bs (append k b)
  | .join n bs k, b => .join n bs (append k b)
  | .loop n body, b => .loop n (append body b)
  | .sessions body k, b => .sessions body (append k b)
  | .var n, _ => .var n
  | .done, b => b

/-- A `parallel` the role takes part in on one side only is no concurrency for that role: it is that
side, then what follows. -/
partial def norm : Local R → Local R
  | .par bs k =>
    match bs.filter (fun b => match b with | .done => false | _ => true) with
    | [] => norm k
    | [b] => norm (append b k)
    | live => .par live k
  -- a role in fewer branches than the join needs waits for all of its own: whether the others
  -- have ended it cannot see, so the run is held to the count by conformance
  | .join n bs k =>
    match bs.filter (fun b => match b with | .done => false | _ => true) with
    | [] => norm k
    | [b] => norm (append b k)
    | live => if n ≥ live.length then .par live k else .join n live k
  | l => l

mutual
/-- The state a local type starts in; `fin` is where it goes when it is done: End, or the state of
what follows the choice it is a branch of (selfhost.session.no-path-listing: what follows a choice
is one state, reached from every branch, never copied into each). -/
partial def ts (env : List (String × String)) (l : Local R) (fin : String := "End") : M R String :=
  match norm l with
  | .done => pure fin
  | .var n => pure ((env.lookup n).getD s!"?{n}")
  | .loop n b => do
      let i ← fresh
      edges ((n, nm i) :: env) i b fin
      pure (nm i)
  | l' => do
      let i ← fresh
      edges env i l' fin
      pure (nm i)

/-- The methods of state `i` that `l` gives it. -/
partial def edges (env : List (String × String)) (i : Nat) (l : Local R) (fin : String := "End") : M R Unit :=
  match norm l with
  | .send to l k => do method i (.send to l (← ts env k fin))
  | .recv fr l k => do method i (.recv fr l (← ts env k fin))
  | .act l k => do method i (.act l (← ts env k fin))
  | .select bs k => do
      let isDone := match k with | .done => true | _ => false
      let kn ← if isDone then pure fin else ts env k fin
      for b in bs do
        -- an empty branch is what follows the choice, as it was when that was copied into it
        match b, isDone with
        | .done, false => edges env i k fin
        | _, _ => edges env i b kn
  | .offer bs k => do
      let isDone := match k with | .done => true | _ => false
      let kn ← if isDone then pure fin else ts env k fin
      let alts ← bs.mapM fun b => do
        let (b', f') := match b, isDone with
          | .done, false => (k, fin)
          | _, _ => (b, kn)
        match norm b' with
        | .recv fr l k2 => return OfferAlt.recv fr l (← ts env k2 f')
        | .done => return (if f' == "End" then OfferAlt.nothing else OfferAlt.other f')
        | b2 => return OfferAlt.other (← ts env b2 f')
      method i (.offer alts)
  | .par bs k => do
      let subs ← bs.mapM (ts env)
      method i (.fork subs (← ts env k fin))
  | .join n bs k => do
      let subs ← bs.mapM (ts env)
      method i (.fork subs (← ts env k fin) (some n))
  | .loop n b => edges ((n, nm i) :: env) i b fin
  | .sessions b k => do
      let b' ← ts env b
      method i (.serve b' (← ts env k fin))
  | .var n => method i (.cont ((env.lookup n).getD s!"?{n}"))
  | .done => method i (if fin == "End" then .stop else .cont fin)
end

variable [ToString R]

/-- A method as a line of the typestate API. -/
def Method.line (i : Nat) : Method R → String
  | .send to l k => s!"{nm i}.send{l}(m : {l}) : {k}    -- to {to}"
  | .recv fr l k => s!"{nm i}.receive() : {l} -> {k}    -- from {fr}"
  | .act l k => s!"{nm i}.{l}() : {k}"
  | .offer alts =>
    let a := alts.map fun
      | .recv fr l k => s!"{l} -> {k} (from {fr})"
      | .nothing => "nothing -> End"
      | .other k => s!"_ -> {k}"
    s!"{nm i}.receive() : {" | ".intercalate a}"
  | .fork subs k none => s!"{nm i}.fork() : ({" || ".intercalate subs}) then {k}"
  | .fork subs k (some n) => s!"{nm i}.fork() : any {n} of ({" || ".intercalate subs}) then {k}"
  | .serve b k => s!"{nm i}.serve() : many {b} then {k}"
  | .cont k => s!"{nm i}.continue() : {k}"
  | .stop => s!"{nm i}.stop() : End"

end Typestate

/-- One role's projection as a typestate machine: its start state and every state's methods, in
state order. -/
def Local.machine (l : Local R) : String × List (Nat × Method R) :=
  let (start, st) := (Typestate.ts [] l).run {}
  (start, st.methods.mergeSort (fun a b => a.1 ≤ b.1))

/-- One role's projection as a typestate API: the role starts in `S0`, each method consumes its
state and returns the next, and `End` has no methods. -/
def Local.typestate [ToString R] (l : Local R) : String :=
  let (start, ms) := l.machine
  "\n".intercalate (s!"start : {start}" :: ms.map fun (i, m) => Typestate.Method.line i m)

/-- Every listed role's typestate API, or why its projection failed. -/
def Global.typestates [DecidableEq R] [ToString R] (g : Global R) (roles : List R) :
    List (R × Except String String) :=
  roles.map fun r => (r, (g.project r).map Local.typestate)

end LeanFM.Session
