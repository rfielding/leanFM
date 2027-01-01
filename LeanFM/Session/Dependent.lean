import LeanFM.Session.Global
import LeanFM.Session.Types

/-!
# Dependent bounds (clause selfhost.session.dependent)

A message's bound can come from an earlier message: `p: Page ... where p.offset <= s.count` bounds a
page's offset by the count an earlier `s: Shown` reported. A `where` conjunct that reads the message
it is written on and an earlier message is a dependent bound. From it LeanFM writes a Lean type
indexed by the earlier messages, `Page.Within (s : Shown)`, whose values carry a proof of the bound,
and a checking constructor `Page.within s raw` that answers the typed value or a refusal.

A value of the indexed type cannot break its bound, but the wire carries raw values: the receiver must
be able to refuse one. A request (a message that answers nothing) with a dependent bound is handled
when some choice has at least two branches each holding a message the request caused, directly or
through what it caused; an unhandled one is an issue when its receiver took part in the earlier
messages the bound reads, so it could check it. A bound the receiver never saw the inputs of is the
sender's promise, which conformance checks on the log.
-/

namespace LeanFM.Session.Dependent
open Where

/-- One message's dependent bounds. -/
structure Bound where
  id : String
  label : String
  src : String
  dst : String
  /-- the message answers something (it has a cause), so it is not a request -/
  answers : Bool
  /-- the earlier messages read, (id, label), in order of first reading -/
  earlier : List (String × String)
  /-- the conjuncts that read this message and an earlier one -/
  conjuncts : List Expr
  /-- the receiver took part in every earlier message read (sent or received it), so it can check the
  bound itself; otherwise the bound is the sender's promise, which conformance checks on the log -/
  checkable : Bool := true
  deriving Inhabited

/-- Every message of a global type, in every branch and body. -/
partial def messages {R : Type} : Global R → List (Interaction R)
  | .msg i k => i :: messages k
  | .act _ _ k => messages k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap messages ++ messages k
  | .loop _ b => messages b
  | .var _ => []
  | .sessions b k | .box _ b k => messages b ++ messages k
  | .done => []

/-- Every message of a global type with the ids bound before it on its path, newest first: a branch
sees what was bound before its choice, and what follows a choice, a parallel block or a session body
sees what any of them bound as well. -/
partial def inScope {R : Type} : Global R → List (String × Interaction R) → List (Interaction R × List (String × Interaction R))
  | .msg i k, env =>
    (i, env) :: inScope k (match i.id with | some y => (y, i) :: env | none => env)
  | .act _ _ k, env => inScope k env
  | .choice bs k, env =>
    let inner := bs.map (inScope · env)
    let bound := bs.flatMap boundIn
    -- branches that bind one id to different messages are different paths: what follows the choice
    -- is read once per distinct binding, so each path's latest binding is the one its bound names
    -- (only ids a later message reads split the walk, so a clash nothing reads costs nothing)
    let read := readIn k
    let clashing := (bound.filter fun (y, j) => read.contains y &&
      bound.any fun (y', j') => y == y' && j.label != j'.label).map (·.1)
    if clashing.isEmpty then inner.flatten ++ inScope k (bound ++ env)
    else
      let sig (e : List (String × Interaction R)) : List (String × String) :=
        (clashing.eraseDups.filterMap fun y => (e.lookup y).map fun j => (y, j.label))
      let envs := bs.map fun b => boundIn b ++ env
      let distinct := envs.foldl (fun acc e => if acc.any (fun a => sig a == sig e) then acc else acc ++ [e]) []
      inner.flatten ++ distinct.flatMap (inScope k ·)
  | .par bs k, env | .join _ bs k, env =>
    let inner := bs.map (inScope · env)
    let bound := bs.flatMap boundIn
    inner.flatten ++ inScope k (bound ++ env)
  | .loop _ b, env => inScope b env
  | .var _, _ => []
  | .sessions b k, env | .box _ b k, env => inScope b env ++ inScope k (boundIn b ++ env)
  | .done, _ => []
where
  /-- the ids a part binds, newest first -/
  boundIn (g : Global R) : List (String × Interaction R) :=
    ((messages g).filterMap fun i => i.id.map (·, i)).reverse
  /-- the ids the messages of a part read: their causes and the ids their conditions name -/
  readIn (g : Global R) : List String :=
    ((messages g).flatMap fun i => i.cause.toList ++
      ((i.guard.bind fun gd => (Where.parse gd.text).toOption).map (·.paths.map (·.1))).getD []).eraseDups

/-- A condition split at `and`. -/
partial def conjuncts : Expr → List Expr
  | .bin "and" a b => conjuncts a ++ conjuncts b
  | e => [e]

/-- The bound as text, conjuncts joined by `and`. -/
def Bound.text (b : Bound) : String := " and ".intercalate (b.conjuncts.map (·.render))

/-- The dependent bounds of a global type: for each message with an id and a where, the conjuncts
that read its own id and another id the protocol binds. -/
def bounds {R : Type} [ToString R] (g : Global R) : List Bound :=
  (inScope g []).filterMap fun (i, env) => do
    -- an id names the message it is bound to on this path, the latest binding first: protocols
    -- included into one reuse labels (a: for each request), and the first binding anywhere in the
    -- protocol was another message's
    let labelOf : List (String × String) := env.map fun (y, j) => (y, j.label)
    -- a message without an id is read through `self`: only its echoes can name it
    let x := i.id.getD "self"
    let written := match i.id, i.guard.bind (fun gd => (Where.parse gd.text).toOption) with
      | some _, some e => (conjuncts e).filter fun c =>
          let ids := (c.paths.map (·.1)).eraseDups
          ids.contains x && ids.any fun y => y != x && (labelOf.lookup y).isSome
      | _, _ => []
    -- each echo is the bound self.f = cause.f (selfhost.session.identity.echo)
    let echoed : List Expr := match i.cause with
      | some c => i.echoes.map fun f => .bin "=" (.path x [f]) (.path c [f])
      | none => []
    let cs := (written ++ echoed).foldl (fun acc c => if acc.any (·.render == c.render) then acc else acc ++ [c]) []
    if cs.isEmpty then none else
    let earlier := ((cs.flatMap fun c => c.paths.map (·.1)).eraseDups.filter (· != x)).filterMap fun y =>
      (labelOf.lookup y).map (y, ·)
    let rolesOf (y : String) : List String :=
      match env.lookup y with | some j => [toString j.src, toString j.dst] | none => []
    let checkable := earlier.all fun (y, _) => (rolesOf y).contains (toString i.dst)
    some { id := x, label := i.label, src := toString i.src, dst := toString i.dst, answers := i.cause.isSome,
           earlier, conjuncts := cs, checkable }

/-- The ids a message caused, directly or through what it caused. -/
partial def causedBy {R : Type} (ms : List (Interaction R)) (x : String) : List String :=
  let rec go (frontier seen : List String) (fuel : Nat) : List String :=
    match fuel with
    | 0 => seen
    | fuel + 1 =>
      let next := (ms.filterMap fun i => match i.cause, i.id with
        | some c, some y => if frontier.contains c && !seen.contains y then some y else none
        | _, _ => none).eraseDups
      if next.isEmpty then seen else go next (seen ++ next) fuel
  go [x] [] ms.length

/-- Every choice of a global type, at any depth, as its branches. -/
partial def choices {R : Type} : Global R → List (List (Global R))
  | .msg _ k | .act _ _ k => choices k
  | .choice bs k => bs :: bs.flatMap choices ++ choices k
  | .par bs k | .join _ bs k => bs.flatMap choices ++ choices k
  | .loop _ b => choices b
  | .var _ => []
  | .sessions b k | .box _ b k => choices b ++ choices k
  | .done => []

/-- A request is handled when some choice has at least two branches each holding a message caused
by it, directly or through what it caused: the receiver can answer it in more than one way, so it
can refuse a raw value that breaks the bound. -/
def handled {R : Type} (g : Global R) (b : Bound) : Bool :=
  let ms := messages g
  let causes := b.id :: causedBy ms b.id
  (choices g).any fun bs =>
    (bs.filter fun br => (messages br).any fun i => i.cause.any causes.contains).length ≥ 2

/-- The issues: every request whose dependent bound its receiver can check (it took part in the
earlier messages) and no choice lets it refuse. -/
def issues {R : Type} [ToString R] (g : Global R) : List String :=
  (bounds g).filter (fun b => !b.answers && b.checkable && !handled g b) |>.map fun b =>
    s!"{b.id}: {b.label} from {b.src} to {b.dst} has a bound from an earlier message ({b.text}), and no choice lets {b.dst} refuse a {b.label} that breaks it; add a branch that answers it with a refusal"

/-- A conjunct as a Lean proposition: the message's own fields through `v`, the earlier ones through
their ids. -/
partial def leanProp (own v : String) : Expr → String
  | .lit l => l.render
  | .path x f => ".".intercalate ((if x == own then v else x) :: f)
  | .neg e => s!"(-{leanProp own v e})"
  | .not e => s!"Not ({leanProp own v e})"
  | .unit e _ => leanProp own v e
  | .conv e a b => leanProp own v (Where.converted e a b)
  | .bin op a b =>
    let o := match op with | "and" => "/\\" | "or" => "\\/" | o => o
    if op == "!=" then s!"Not ({leanProp own v a} = {leanProp own v b})" else s!"({leanProp own v a} {o} {leanProp own v b})"

/-- The names an indexed type uses itself, so no earlier message's id may be one of them. -/
def reserved : List String := ["raw", "val", "h"]

/-- The indexed forms of the bounds from earlier messages, as Lean lines to put after the structures
(Types.withinLean writes them, as it writes each message's own form). A form carries the message's own
constraints too, so one typed value proves every bound on it. It is `Label.Within` when the message has
no own constraints and this one bound, else `Label.Within_id` beside the own `Label.Within`. `nameOf`
gives a label's Lean name, as the module writing the structures spells it. -/
def lean (env : Types.Env) (bs : List Bound) (nameOf : String → String := id) : List String :=
  let typed (l : String) := (Types.find env l).isSome
  -- a bound written twice alike (one protocol included in two places) is written once
  let sameAs (a b : Bound) := a.label == b.label && a.id == b.id && a.earlier == b.earlier && a.text == b.text
  let bs := bs.foldl (fun acc b => if acc.any (sameAs · b) then acc else acc ++ [b]) []
  let ownOf (b : Bound) : List (String × Where.Expr) := match Types.find env b.label with
    | some m => m.fieldChecks.map fun (n, _, ex) => (n, ex)
    | none => []
  let several (b : Bound) := !(ownOf b).isEmpty || (bs.filter (·.label == b.label)).length > 1
  let base (b : Bound) := if several b then s!"_{b.id}" else ""
  -- bounds that would share a name add the labels of the earlier messages they read, then a number
  let withEarlier (b : Bound) :=
    let clash := bs.filter fun c => c.label == b.label && base c == base b
    if clash.length ≤ 1 then base b
    else (if base b == "" then s!"_{b.id}" else base b) ++ String.join (b.earlier.map fun p => s!"_{nameOf p.2}")
  let suffixes : List String := (List.range bs.length).map fun i =>
    let b := bs[i]!
    let mine := withEarlier b
    let before := ((List.range i).filter fun j => bs[j]!.label == b.label && withEarlier bs[j]! == mine).length
    let total := (bs.filter fun c => c.label == b.label && withEarlier c == mine).length
    if total ≤ 1 then mine else s!"{mine}_{before + 1}"
  (bs.zip suffixes).flatMap fun (b, suffix) =>
    let own := ownOf b
    let label := nameOf b.label
    let name := s!"{label}.Within{suffix}"
    let ctor := s!"{label}.within{suffix}"
    if !(typed b.label && b.earlier.all (typed ·.2)) then
      ["", s!"-- {b.label} where {b.text}: a message here carries no fields, so no indexed type is written"] else
    if b.earlier.any (reserved.contains ·.1) then
      ["", s!"-- {b.label} where {b.text}: an earlier message is named {", ".intercalate reserved}, which the indexed type uses itself; rename it to get {name}"] else
    let params : List (String × String) := b.earlier.map fun p => (p.1, nameOf p.2)
    let dep : String → List String := fun v => b.conjuncts.map (leanProp b.id v)
    let f : Types.Form := { name := name, ctor := ctor, params := params, own := own, dep := dep, depText := b.text }
    Types.withinLean label f

end LeanFM.Session.Dependent
