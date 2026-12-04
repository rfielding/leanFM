import LeanFM.Session.Conform
import LeanFM.Session.Derived

/-!
# Causes derived from identity equations (clause selfhost.session.correlation)

In a log that names no cause ids, an answer's cause is implemented on the wire by an equation
between its fields and its cause's: an echo field (`requestId : Echo Nat`, the answer repeats the
field of its name) or a where conjunct relating the message to the id it names as its cause
(`a.requestId = q.requestId`). `derive` places each answer's cause at the one event of the named
message whose fields satisfy the equation, sent to the answer's sender by the role it answers (in
the same session when both name one), wherever it was logged.

Negative requirements: a cause is never placed by timing, log order or position (the candidates
are every event of the cause's message, anywhere in the log, and only the equation chooses); an
answer two candidates satisfy is placed at neither, and reported naming both; two answers of one
message that pick the same request are placed at neither, and reported naming both; a log that
names a cause anywhere is read as it is, nothing derived; an equation that is only a condition
(`amount = 10`) is never an identity equation, since one side must be the cause's field.
-/

namespace LeanFM.Session.DerivedCauses
open Lean

/-- The identity equations of one answering message: its label, the labels of the message its
cause names, and the (answer field, cause field) pairs that must be equal. -/
structure Link where
  answer : String
  causeLabels : List String
  pairs : List (String × String)
  equation : String
  deriving Repr, Inhabited

/-- Every message that names a cause and has an identity equation with it: its echo fields, and the
where conjuncts of the form `me.f = q.g` (either way round) with `q` its cause. -/
def links (msgs : List (Interaction String)) : List Link :=
  msgs.filterMap fun i => do
    let q ← i.cause
    let causeLabels := ((msgs.filter (·.id == some q)).map (·.label)).eraseDups
    let eqs := match i.guard with | some g => Derived.equations [g.text] | none => []
    let fromEq := eqs.filterMap fun e =>
      if i.id == some e.a.1 && e.b.1 == q then some (e.a.2, e.b.2)
      else if i.id == some e.b.1 && e.a.1 == q then some (e.b.2, e.a.2) else none
    let pairs := ((i.echoes.map fun f => (f, f)) ++ fromEq).eraseDups
    if pairs.isEmpty || causeLabels.isEmpty then none
    else
      let me := i.id.getD i.label
      let equation := " and ".intercalate (pairs.map fun (a, c) => s!"{me}.{a} = {q}.{c}")
      some { answer := i.label, causeLabels, pairs, equation }

/-- One placed cause: the answer, its cause, the equation and the values that placed it. -/
structure Placed where
  event : String
  cause : String
  equation : String
  values : List (String × String)
  deriving Repr, Inhabited, BEq

def Placed.json (p : Placed) : Json :=
  Json.mkObj [("event", Json.str p.event), ("cause", Json.str p.cause), ("equation", Json.str p.equation),
    ("values", Json.mkObj (p.values.map fun (k, v) => (k, Json.str v)))]

/-- A value as an equation compares it: an integer logged as a decimal string is that integer. -/
def norm : Where.Value → Where.Value
  | .str s => match s.toInt? with | some n => .num n | none => .str s
  | v => v

/-- Whether `c` can be the request `e` answers: sent by the role (and actor, when logged) `e` is sent
to, to the one that sends `e`, in the same session when both events name one. -/
def pairs (c e : LogEvent) : Bool :=
  c.dst == e.src && c.src == e.dst &&
  (c.dstActor.isEmpty || e.srcActor.isEmpty || c.dstActor == e.srcActor) &&
  (c.srcActor.isEmpty || e.dstActor.isEmpty || c.srcActor == e.dstActor) &&
  (c.session == "0" || e.session == "0" || c.session == e.session)

/-- Place the causes of a log that names none; the events with their causes, what was placed, and
the problems (ambiguities), each naming the events involved. Candidates are indexed by their label
and the values of the equated fields, so the log is read a bounded number of times per link. -/
def derive (ls : List Link) (evs : List LogEvent) : List LogEvent × List Placed × List String := Id.run do
  if ls.isEmpty || evs.any (·.cause.isSome) then return (evs, [], [])
  let value (e : LogEvent) (f : String) : Option Where.Value := (e.fields.lookup f).map norm
  let keyOf (label : String) (vs : List Where.Value) : String := label ++ "\x00" ++ "\x00".intercalate (vs.map (·.render))
  let mut placed : Array Placed := #[]
  let mut problems : Array String := #[]
  for l in ls do
    -- the requests of this link, by label and the values of its cause fields
    let mut index : Std.HashMap String (Array LogEvent) := {}
    for c in evs do
      if c.isAct || !l.causeLabels.contains c.label then continue
      let some vs := l.pairs.mapM (fun (_, cf) => value c cf) | continue
      let k := keyOf c.label vs
      index := index.insert k (((index.get? k).getD #[]).push c)
    for e in evs do
      if e.label != l.answer || placed.any (·.event == e.id) then continue
      let some vals := l.pairs.mapM (fun (a, _) => value e a) | continue
      let cands := (l.causeLabels.flatMap fun lab => ((index.get? (keyOf lab vals)).getD #[]).toList).filter fun c =>
        c.id != e.id && pairs c e
      match cands with
      | [c] =>
        let shown := (l.pairs.zip vals).map fun ((a, _), v) => (a, v.render)
        placed := placed.push { event := e.id, cause := c.id, equation := l.equation, values := shown }
      | c1 :: c2 :: _ =>
        problems := problems.push s!"event {e.id}: {e.label} satisfies {l.equation} with both {c1.id} and {c2.id}, so its cause is not placed"
      | [] => pure ()
  -- a request answered twice by answers of one message is still waiting for neither: both are reported
  let labelOf : Std.HashMap String String := evs.foldl (fun m e => m.insert e.id e.label) {}
  let mut byCause : Std.HashMap String (Array Placed) := {}
  for p in placed do
    let k := p.cause ++ "\x00" ++ (labelOf.get? p.event).getD ""
    byCause := byCause.insert k (((byCause.get? k).getD #[]).push p)
  let mut clash : Std.HashMap String Unit := {}
  for p in placed do
    let k := p.cause ++ "\x00" ++ (labelOf.get? p.event).getD ""
    let same := (byCause.get? k).getD #[]
    if same.size > 1 then
      clash := clash.insert p.event ()
      if same[0]!.event == p.event then
        problems := problems.push s!"events {p.event} and {same[1]!.event} both answer {p.cause} by {p.equation}, so neither cause is placed"
  let kept := placed.filter (!clash.contains ·.event)
  let causeOf : Std.HashMap String String := kept.foldl (fun m p => m.insert p.event p.cause) {}
  return (evs.map fun e => match causeOf.get? e.id with | some c => { e with cause := some c } | none => e, kept.toList, problems.toList)

end LeanFM.Session.DerivedCauses
