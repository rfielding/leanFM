import LeanFM.Artifacts

/-!
# Global session types

The core of the session-typing library, and the only module a protocol has to pay for.

A global type is a grammar whose terminals are messages between roles. Roles are values of any
type the user chooses; message labels are the names of ordinary Lean structures (the protocol's
vocabulary), so a guard such as `p.amount = q.price` is type-checked Lean, not a string.

Nothing here knows about queues, networks or HTTP. Those live in `Physics`, `Topology` and `Http`,
and a protocol that never imports them never pays for them.
-/

namespace LeanFM.Session

/-! ## Payloads and typed guards -/

/-- A `where` clause. The `protocol` command type-checks the clause as a Lean proposition over the
typed payloads it names, so it is checked when the protocol is written; `text` is what conformance
runs over logged fields with LeanFM's interpreter (`Session.Where`) and what views show. -/
structure Guard where
  text : String

instance : Repr Guard := ⟨fun g _ => repr g.text⟩


/-- An include's bindings as written after `with`: `token`, or `token = sid` for a renamed one. -/
def Global.showBinds (binds : List (String × String)) : String :=
  ", ".intercalate (binds.map fun (g, x) => if g == x then g else s!"{g} = {x}")

/-- The name of an include's box: the protocol, and its bindings when it has any (`Order with
token`), so the interaction diagram shows how ids pass into the task (selfhost.session.identity.scopes). -/
def Global.boxName (name : String) (binds : List (String × String)) : String :=
  if binds.isEmpty then name else s!"{name} with {Global.showBinds binds}"

/-- What marks the box around the body of `accept until M { ... }` (selfhost.session.accept-until). -/
def Global.untilMark : String := "\u0001until "

/-- The name of that box, and the group the parser reads the block's body as. -/
def Global.untilName (label : String) : String := Global.untilMark ++ label

/-- The message whose sending ends the sessions of the block a box marks, or none. -/
def Global.untilOf? (n : String) : Option String :=
  if n.startsWith Global.untilMark then some (n.drop Global.untilMark.length).toString else none

/-- The box of `group Name { ... }` (selfhost.session.group): a bracket around statements no
cause links, drawn as a group frame. Its name is marked so it is never taken for an include. -/
def Global.groupName (name : String) : String :=
  if (Global.untilOf? name).isSome then name else "group " ++ name

/-- The group a box brackets, or none when the box is an include. -/
def Global.groupOf? (n : String) : Option String :=
  if n.startsWith "group " then some (n.drop 6).toString else none

/-- The protocol a box is an include of: its name without the bindings. -/
def Global.boxProtocol (n : String) : String := ((n.splitOn " with ").headD n)

/-! ## Interactions and global types -/

structure Interaction (R : Type) where
  id    : Option String := none
  label : String
  src   : R
  dst   : R
  cause : Option String := none
  /-- The status a response carries (an HTTP code, or a result tag of a function call), for
  people and generated views; no rule reads it. -/
  status : Option Nat := none
  /-- The operation a request invokes (an HTTP method and path such as `POST /orders`, or a
  function name), for people and generated views; no rule reads it. -/
  route : Option String := none
  /-- The media type of the message's body when it is not JSON (`image/png`): the body is raw
  bytes of that type (selfhost.session.openapi); no rule reads it. -/
  media : Option String := none
  guard : Option Guard := none
  /-- The innermost `group` the message is written in, a backpointer from the message to its bracket
  (selfhost.session.group); none outside every group. It changes no verdict. -/
  group : Option String := none
  /-- The fields it echoes from its cause (selfhost.session.identity.echo): each equals the field of
  its name in the message this one answers. A condition, like a where conjunct; set from the types. -/
  echoes : List String := []
  /-- marked breach (selfhost.logic.deontic): the atom violated holds after it; no other rule reads it -/
  breach : Bool := false
  /-- handled by (selfhost.session.handler-binding): the Lean function the receiving role handles
  this message with; the protocol's elaboration checks its type, and no rule of the protocol reads it -/
  handler : Option String := none
  /-- the sender has verified the receiver's identity on the connection this message travels on
  (selfhost.session.tls): set by Global.withTransport from the TLS the roles demand -/
  verifiedReceiver : Bool := false
  /-- the receiver has verified the sender's identity on that connection (selfhost.session.tls) -/
  verifiedSender : Bool := false
  /-- its sender and receiver run on different machines, by the text's deployment
  (selfhost.transport.plaintext): set by Global.withLinks -/
  onNet : Bool := false
  /-- every hop of its link is encrypted, by the deployment's interface kinds -/
  sealed : Bool := false
  deriving Repr

inductive Global (R : Type) where
  /-- One message from `i.src` to `i.dst`, then `k`. -/
  | msg    (i : Interaction R) (k : Global R)
  /-- An event at one role only, such as a timer firing; nobody else observes it. -/
  | act    (role : R) (label : String) (k : Global R)
  /-- Exactly one branch happens. Nobody names the role that decides: it is the one role that
  starts every branch, by sending its first message or by an event of its own (`decider`). -/
  | choice (branches : List (Global R)) (k : Global R)
  /-- All branches, interleaved, then `k`. -/
  | par    (branches : List (Global R)) (k : Global R)
  /-- Any `need` of the branches, then `k`; the rest are not cancelled unless a message says so. -/
  | join   (need : Nat) (branches : List (Global R)) (k : Global R)
  | loop   (name : String) (body : Global R)
  | var    (name : String)
  /-- Any number of instances of `body`, concurrently, then `k`. Each instance is a session of
  its own, as each HTTP request is: a thread is forked for it when its first message arrives, and
  it shares nothing with the other instances but the state behind them. -/
  | sessions (body : Global R) (k : Global R)
  /-- A named box around `body` (what `include` writes), then `k`. It changes nothing about the
  protocol: every check sees `body` followed by `k`. It is there for people, so that a diagram can
  draw the included protocol as a box to open and close. -/
  | box (name : String) (body : Global R) (k : Global R)
  | done
  deriving Repr, Inhabited

/-- One step of a linear run. -/
inductive Step (R : Type) where
  | msg (i : Interaction R)
  | act (role : R) (label : String)
  deriving Inhabited


/-! ## Projection to local types -/

inductive Local (R : Type) where
  | send   (to : R) (label : String) (k : Local R)
  | recv   (fromRole : R) (label : String) (k : Local R)
  | act    (label : String) (k : Local R)
  /-- This role chooses, then `k` (selfhost.session.choice-continuation: what follows is kept once). -/
  | select (branches : List (Local R)) (k : Local R)
  /-- Another role chose; this role learns which branch from what arrives, then `k`. -/
  | offer  (branches : List (Local R)) (k : Local R)
  | par    (branches : List (Local R)) (k : Local R)
  /-- Branches of which this role continues once `need` have ended (the rest keep running). -/
  | join   (need : Nat) (branches : List (Local R)) (k : Local R)
  | loop   (name : String) (body : Local R)
  | var    (name : String)
  /-- Serve (or start) any number of instances of `body`, each on its own thread, then `k`. -/
  | sessions (body : Local R) (k : Local R)
  | done
  deriving Repr, BEq, Inhabited


namespace Local

/-- The name prefix that marks a local loop entered again at a continue (Evolution.subst): it holds
what follows already, so nothing is appended to it (selfhost.session.no-path-listing). -/
def reentryMark : String := "\u0001"

/-- Sequential composition of local types: `g` runs wherever `l` reaches `done`; a choice's
continuation takes it, so no branch is copied (selfhost.session.choice-continuation). -/
partial def andThen {R : Type} : Local R → Local R → Local R
  | .loop n b, g => if n.startsWith reentryMark then .loop n b else .loop n (andThen b g)
  | .send t l k, g => .send t l (andThen k g)
  | .recv f l k, g => .recv f l (andThen k g)
  | .act l k, g => .act l (andThen k g)
  | .select bs k, g => .select bs (andThen k g)
  | .offer bs k, g => .offer bs (andThen k g)
  | .par bs k, g => .par bs (andThen k g)
  | .join n bs k, g => .join n bs (andThen k g)
  | .var n, _ => .var n
  | .sessions b k, g => .sessions b (andThen k g)
  | .done, g => g

/-- A local type as indented lines, in the protocol syntax's words: `send`, `receive`, `select`
(this role chooses) and `offer` (another role chose, and what arrives says which). -/
partial def lines {R : Type} [ToString R] [BEq R] (ind : String := "") : Local R → List String
  | .send to l k => s!"{ind}send {l} to {to};" :: lines ind k
  | .recv fr l k => s!"{ind}receive {l} from {fr};" :: lines ind k
  | .act l k => s!"{ind}{l};" :: lines ind k
  | .select bs k => block ind "select" "or" bs ++ lines ind k
  | .offer bs k => block ind "offer" "or" bs ++ lines ind k
  | .par bs k => block ind "parallel" "and" (bs.filter (· != .done)) ++ lines ind k
  | .join n bs k =>
    -- as the typestate reads it: a role in no more than n of the branches waits for all of its own
    let live := bs.filter (· != .done)
    block ind (if live.length ≤ n then "parallel" else s!"join {n} of") "and" live ++ lines ind k
  | .loop n b => (s!"{ind}loop {n} " ++ "{") :: lines (ind ++ "  ") b ++ [ind ++ "}"]
  | .var n => [s!"{ind}continue {n};"]
  | .sessions b k => (s!"{ind}accept " ++ "{") :: lines (ind ++ "  ") b ++ [ind ++ "}"] ++ lines ind k
  | .done => []
where
  block (ind word sep : String) (bs : List (Local R)) : List String :=
    match bs.map (lines (ind ++ "  ")) with
    | [] => []
    | [b] => if word == "parallel" then lines ind (bs.headD .done) else ((s!"{ind}{word} " ++ "{") :: b) ++ [ind ++ "}"]
    | b :: rest =>
      ((s!"{ind}{word} " ++ "{") :: b) ++ rest.flatMap (fun r => (ind ++ "} " ++ sep ++ " {") :: r) ++ [ind ++ "}"]

def render {R : Type} [ToString R] [BEq R] (l : Local R) : String := "\n".intercalate (lines "" l)

end Local

namespace Global

variable {R : Type}

/-- The box name that marks a loop entered again at a `continue` (Conform.subst): that loop carries
everything after it already, so nothing is appended to it (selfhost.session.choice-continuation). -/
def reentryName : String := "\u0001reentry"

/-- Sequential composition: `g` runs wherever `f` reaches `done`. This is how productions stack:
each one is written as if it were the whole protocol. -/
partial def andThen : Global R → Global R → Global R
  | .msg i k, g => .msg i (andThen k g)
  | .act r l k, g => .act r l (andThen k g)
  -- what follows a choice is its continuation, kept once, never copied into each branch
  -- (selfhost.session.choice-continuation)
  | .choice bs k, g => .choice bs (andThen k g)
  | .par bs k, g => .par bs (andThen k g)
  | .join n bs k, g => .join n bs (andThen k g)
  | .loop n b, g => .loop n (andThen b g)
  | .var n, _ => .var n
  | .sessions b k, g => .sessions b (andThen k g)
  -- a loop entered again at a continue already holds what follows: it takes no continuation
  | .box n b k, g => if n == reentryName then .box n b k else .box n b (andThen k g)
  | .done, g => g

partial def labels : Global R → List String
  | .msg i k => i.label :: labels k
  | .act _ l k => l :: labels k
  | .choice bs k => bs.flatMap labels ++ labels k
  | .par bs k | .join _ bs k => bs.flatMap labels ++ labels k
  | .loop _ b => labels b
  | .sessions b k => labels b ++ labels k
  | .box _ b k => labels b ++ labels k
  | .var _ | .done => []

/-- Every step a global type writes, each once, in the order written (what `runs` flattened to,
without listing the paths: selfhost.session.choice-continuation). -/
partial def steps : Global R → List (Step R)
  | .msg i k => .msg i :: steps k
  | .act r l k => .act r l :: steps k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap steps ++ steps k
  | .loop _ b => steps b
  | .sessions b k | .box _ b k => steps b ++ steps k
  | .var _ | .done => []

/-- Linear runs, each with whether it finished (reached done) or went back into its loop (reached
continue): every branch of every choice, then what follows it for the runs that finished; each loop
body once; parallel branches in order. It lists paths, so only the HTTP checks, which read whole
runs, use it (selfhost.session.choice-continuation). -/
partial def runsDone : Global R → List (List (Step R) × Bool)
  | .msg i k => (runsDone k).map fun (p, d) => (.msg i :: p, d)
  | .act r l k => (runsDone k).map fun (p, d) => (.act r l :: p, d)
  | .choice bs k => thenAll (bs.flatMap runsDone) k
  | .par bs k | .join _ bs k => thenAll (inOrder bs) k
  | .loop _ b => runsDone b
  | .sessions b k => runsDone k ++ thenAll (runsDone b) k
  | .box _ b k => thenAll (runsDone b) k
  | .var _ => [([], false)]
  | .done => [([], true)]
where
  thenAll (front : List (List (Step R) × Bool)) (k : Global R) : List (List (Step R) × Bool) :=
    front.flatMap fun (p, d) => if d then (runsDone k).map fun (q, e) => (p ++ q, e) else [(p, false)]
  inOrder : List (Global R) → List (List (Step R) × Bool)
    | [] => [([], true)]
    | b :: rest => thenAll (runsDone b) (rest.foldr (fun x acc => .par [x] acc) .done)

/-- The runs as lists of steps. -/
def runs (g : Global R) : List (List (Step R)) := (runsDone g).map (·.1)

/-- The steps a global type may begin with, and whether it can finish without a step, so that what
follows it begins it too. A `continue` neither begins with a step nor falls through: its path goes
back into its loop. Parallel and joined branches are taken in order, as the checks always read them;
each part is visited once, so the cost is linear in the type's size, not in its paths. -/
partial def firsts : Global R → List (Step R) × Bool
  | .msg i _ => ([.msg i], false)
  | .act r l _ => ([.act r l], false)
  | .choice bs k =>
    let fs := bs.map firsts
    let open_ := fs.any (·.2)
    let (fk, ek) := if open_ then firsts k else ([], false)
    (fs.flatMap (·.1) ++ fk, open_ && ek)
  | .par bs k | .join _ bs k => inOrder (bs ++ [k])
  | .loop _ b => firsts b
  | .sessions b k =>
    let (fk, ek) := firsts k
    let (fb, eb) := inOrder [b, k]
    (fk ++ fb, ek || eb)
  | .box _ b k => inOrder [b, k]
  | .var _ => ([], false)
  | .done => ([], true)
where
  inOrder : List (Global R) → List (Step R) × Bool
    | [] => ([], true)
    | g :: rest =>
      let (fg, eg) := firsts g
      if eg then let (fr, er) := inOrder rest; (fg ++ fr, er) else (fg, false)

def _root_.LeanFM.Session.Step.label : Step R → String
  | .msg i => i.label
  | .act _ l => l

/-- The role that takes a step: the sender of a message, or the role an event happens at. -/
def _root_.LeanFM.Session.Step.actor : Step R → R
  | .msg i => i.src
  | .act a _ => a

/-- The first steps of a branch, if it has any before looping or finishing. -/
def first (g : Global R) : List (Step R) := (firsts g).1

/-- The first steps of a branch of a choice whose continuation is `k`: an empty branch begins with
what follows the choice, as it did when that was copied into every branch. -/
def firstWith (b k : Global R) : List (Step R) :=
  let (fb, eb) := firsts b
  if eb then fb ++ first k else fb

/-! ## Well-formedness -/

/-- The role that decides a choice: the one role that starts every branch, by sending its first
message or by an event of its own. An empty branch (`or { }`) is that role choosing to do nothing;
whether the others can tell is projection's question. Branches started by different roles leave no
role to decide: that is a race (a non-local choice), since each could start its branch at once. -/
def decider [DecidableEq R] [ToString R] (bs : List (Global R)) (k : Global R := .done) : Except String R :=
  let firsts := (bs.map (firstWith · k)).filter (!·.isEmpty)
  if firsts.isEmpty then
    .error "a choice none of whose branches does anything, so no role decides it"
  else
    match (firsts.flatten.map Step.actor).eraseDups with
    | [r] => .ok r
    | rs =>
      let who := rs.map (fun r =>
        let ls := ((firsts.flatten.filter (·.actor == r)).map Step.label).eraseDups
        s!"{r} starts {" or ".intercalate ls}")
      .error s!"no single role decides a choice, so it is a race: {"; ".intercalate who}"

/-- LeanFM's choice rule: every choice is internal to one role, the one that starts every
branch (`decider`), and the branches must begin differently. Whether every other role can tell
which branch was taken is checked by projection. -/
partial def choiceIssues [DecidableEq R] [ToString R] : Global R → List String
  | .msg _ k | .act _ _ k => choiceIssues k
  | .choice bs k =>
    -- a branch may begin with a nested choice; count each branch's distinct first events once
    let ls := bs.flatMap (fun b => ((firstWith b k).map Step.label).eraseDups)
    (match decider bs k with
      | .error e => [e]
      | .ok c => if ls.eraseDups.length < ls.length then [s!"{c}'s choice: two branches start with the same event"] else []) ++
    bs.flatMap choiceIssues ++ choiceIssues k
  | .par bs k | .join _ bs k => bs.flatMap choiceIssues ++ choiceIssues k
  | .loop _ b => choiceIssues b
  | .sessions b k => choiceIssues b ++ choiceIssues k
  | .box _ b k => choiceIssues b ++ choiceIssues k
  | .var _ | .done => []

/-- The classic multiparty rule, for comparison: the chooser must *send* the first message of
every branch; there are no events at one role alone. -/
partial def classicChoiceIssues [DecidableEq R] [ToString R] : Global R → List String
  | .msg _ k | .act _ _ k => classicChoiceIssues k
  | .choice bs k =>
    let bad := (bs.flatMap (firstWith · k)).filter (fun s => match s with | .msg _ => false | .act _ _ => true)
    (match decider bs k with | .error e => [e] | .ok _ => []) ++
    (bad.map (fun s => s!"a choice starts with {s.label}, which is not a message")) ++ bs.flatMap classicChoiceIssues ++ classicChoiceIssues k
  | .par bs k | .join _ bs k => bs.flatMap classicChoiceIssues ++ classicChoiceIssues k
  | .loop _ b => classicChoiceIssues b
  | .sessions b k => classicChoiceIssues b ++ classicChoiceIssues k
  | .box _ b k => classicChoiceIssues b ++ classicChoiceIssues k
  | .var _ | .done => []

/-- A role may cause-point only to messages it sent or received: it decides from its own history.
Decided as a dataflow over the type, not path by path (selfhost.session.choice-continuation): what a
role has surely seen after a choice is what it saw on every branch that reaches what follows, so a
cause is reported when some path leaves its sender without it, as listing every path did. -/
partial def causeIssues [DecidableEq R] [ToString R] (g : Global R) : List String :=
  (go [] g).1.eraseDups
where
  /-- The issues found from `known` on, and what is surely known where `g` finishes (none when no
  path finishes: a `continue` goes back into its loop). -/
  go (known : List (R × String)) : Global R → List String × Option (List (R × String))
    | .msg i k =>
      let issue := match i.cause with
        | some c => if known.contains (i.src, c) then [] else [s!"{i.label}: {i.src} never saw {c}"]
        | none => []
      let known := match i.id with
        | some id => known ++ [(i.src, id), (i.dst, id)]
        | none => known
      let (rest, out) := go known k
      (issue ++ rest, out)
    | .act _ _ k => go known k
    | .choice bs k =>
      let rs := bs.map (go known)
      let issues := rs.flatMap (·.1)
      match (rs.filterMap (·.2)) with
      | [] => (issues, none)
      | a :: more =>
        let after := more.foldl (fun acc kn => acc.filter kn.contains) a
        let (ik, out) := go after k
        (issues ++ ik, out)
    | .par bs k | .join _ bs k => inOrder known (bs ++ [k])
    | .loop _ b => ((go known b).1, none)
    | .sessions b k =>
      let (ik, out) := go known k
      (ik ++ (inOrder known [b, k]).1, out)
    | .box _ b k => inOrder known [b, k]
    | .var _ => ([], none)
    | .done => ([], some known)
  inOrder (known : List (R × String)) : List (Global R) → List String × Option (List (R × String))
    | [] => ([], some known)
    | g :: rest =>
      let (ig, out) := go known g
      match out with
      | some kn => let (ir, o2) := inOrder kn rest; (ig ++ ir, o2)
      | none => (ig, none)

/-- The branches a role may find itself in, with nested offers flattened. -/
def _root_.LeanFM.Session.Local.alternatives {R : Type} : Local R → List (Local R)
  | .offer qs k => match k with
    | .done => qs
    -- a nested offer followed by more: each alternative with what follows, as the merge compares them
    | _ => qs.map (Local.andThen · k)
  | l => [l]

def _root_.LeanFM.Session.Local.firstReceived {R : Type} : Local R → Option String
  | .recv _ l _ => some l
  | _ => none

/-- The messages a role may receive before it does anything else, however deep they are; `none`
when on some path it would send or act first. -/
partial def _root_.LeanFM.Session.Local.firstReceives {R : Type} [BEq R] : Local R → Option (List String)
  | .recv _ l _ => some [l]
  | .send .. | .act .. => none
  | .select bs k | .offer bs k => do
    -- an empty branch begins with what follows the choice
    let fs ← bs.foldlM (fun acc b => do pure (acc ++ (← b.firstReceives))) []
    if bs.any (· == .done) then pure (fs ++ (← k.firstReceives)) else pure fs
  | .par bs k | .join _ bs k =>
    let live := bs.filter (· != .done)
    if live.isEmpty then k.firstReceives
    else live.foldlM (fun acc b => do pure (acc ++ (← b.firstReceives))) []
  | .loop _ b => b.firstReceives
  | .sessions b k => do pure ((← b.firstReceives) ++ (← k.firstReceives))
  | .var _ | .done => some []

/-- Merge what one role sees of the branches of a choice it does not make.

* Branches that look the same to the role need no merging.
* Branches that begin with different messages the role receives become an `offer`: the role
  learns the branch from what arrives. Two that begin with the same message must continue alike.
* A role that has not yet taken part in this session may be absent from some branches: its part
  of the session starts with the first message it receives, as a thread forked for that session,
  so a branch that never contacts it asks nothing of it. In a loop, a branch that only goes round
  again without contacting it is absent in the same way: the next round is a new session for it. -/
def mergeBranches [DecidableEq R] [ToString R] (r c : R) (started : Bool) (ps : List (Local R)) :
    Except String (Local R) := do
  let alts := ps.flatMap Local.alternatives
  match alts with
  | [] => pure .done
  | p :: rest =>
    if rest.all (· == p) then return p
    let isAbsent : Local R → Bool := fun l => match l with
      | .done => true
      | .var _ => !started
      | _ => false
    let absent := alts.filter isAbsent
    -- Whatever reaches the role first must tell the branches apart, looking inside `parallel`: a
    -- branch that runs concurrent work the role is not part of, or that starts with a `parallel`,
    -- is told apart by the first messages the role can receive in it. A role that has not
    -- started may also be absent from some branches; one that has started may not.
    if !started || absent.isEmpty then
      let live := (alts.filter (!isAbsent ·)).eraseDups
      let firsts := live.map Local.firstReceives
      if firsts.all (fun f => match f with | some (_ :: _) => true | _ => false) then
        let ls := firsts.filterMap id
        if (ls.flatten.eraseDups.length == ls.flatten.length) then
          return .offer (live ++ absent.eraseDups) .done
    let receiving := alts.filter (fun l => l.firstReceived.isSome)
    if absent.length + receiving.length < alts.length || (!absent.isEmpty && started) then
      throw s!"{r} cannot tell which branch {c} chose"
    let labels := (receiving.filterMap Local.firstReceived).eraseDups
    let merged ← labels.mapM (fun lbl => do
      let same := receiving.filter (·.firstReceived == some lbl)
      match same with
      | q :: qs => if qs.all (· == q) then pure q else throw s!"{r} cannot tell which branch {c} chose after {lbl}"
      | [] => throw s!"{r} cannot tell which branch {c} chose")
    return .offer (merged ++ absent.eraseDups) .done

/-- Whether a role takes part in a global type: sends, receives, acts or decides. A `continue`
to a loop outside the term counts, since it leads back into that loop; a whole loop the role never
appears in does not. -/
partial def involvesIn [DecidableEq R] (bound : List String) (r : R) : Global R → Bool
  | .msg i k => i.src == r || i.dst == r || involvesIn bound r k
  | .act a _ k => a == r || involvesIn bound r k
  -- the role that decides starts a branch, so it is involved in that branch
  | .choice bs k => bs.any (involvesIn bound r) || involvesIn bound r k
  | .par bs k | .join _ bs k => bs.any (involvesIn bound r) || involvesIn bound r k
  | .loop n b => involvesIn (n :: bound) r b
  | .sessions b k => involvesIn bound r b || involvesIn bound r k
  | .box _ b k => involvesIn bound r b || involvesIn bound r k
  | .var n => !bound.contains n
  | .done => false

def involves [DecidableEq R] (r : R) (g : Global R) : Bool := involvesIn [] r g

/-- Whether `r` takes part (sends, receives, acts or decides) on every finishing path of `g`
(`every`) or on some path (`!every`). A continue is no part: it leaves the paths that reach what
follows. Projection uses the two to project what follows a choice once, when the role's part does
not depend on the branch (selfhost.session.choice-continuation). -/
partial def takesPart [DecidableEq R] [ToString R] (every : Bool) (r : R) : Global R → Bool
  | .msg i k => i.src == r || i.dst == r || takesPart every r k
  | .act a _ k => a == r || takesPart every r k
  | .choice bs k =>
    (match decider bs k with | .ok c => c == r | .error _ => false) ||
    (if every then bs.all (takesPart every r) else bs.any (takesPart every r)) || takesPart every r k
  | .par bs k | .join _ bs k => bs.any (takesPart every r) || takesPart every r k
  | .loop _ b => takesPart every r b
  | .sessions _ k => takesPart every r k
  | .box _ b k => takesPart every r b || takesPart every r k
  | .var _ | .done => false

/-- Project the global type onto one role. `started` says whether the role has already taken
part in this session on the current path. Fails where the role would have to know a choice it is
never told about: the knowledge-of-choice condition. -/
partial def projectFrom [DecidableEq R] [ToString R] (r : R) (started : Bool) (g : Global R) :
    Except String (Local R) :=
  -- a role that takes no part in what follows has nothing left to do in it
  if !involves r g then pure .done else
  match g with
  | .msg i k => do
    let involved := i.src == r || i.dst == r
    let k' ← projectFrom r (started || involved) k
    if i.src == r then pure (.send i.dst i.label k')
    else if i.dst == r then pure (.recv i.src i.label k')
    else pure k'
  | .act a l k => do
    let k' ← projectFrom r (started || a == r) k
    pure (if a == r then .act l k' else k')
  | .choice bs k => do
    let c ← decider bs k
    let st := started || c == r
    -- what follows is projected once, when the role's part in it does not depend on the branch:
    -- it has started on every branch or on none (selfhost.session.choice-continuation); otherwise
    -- each branch is projected with what follows, which costs one copy per branch here
    -- the role's part in each branch, surely and possibly: what follows is projected once only
    -- when every branch leaves it surely started or surely not
    let surely := bs.map fun b => st || takesPart true r b
    let possibly := bs.map fun b => st || takesPart false r b
    let startedAfter := surely
    let uniform := surely == possibly && (surely.all id || surely.all (!·))
    let isDone := match k with | .done => true | _ => false
    if !uniform && !isDone then
      return ← projectFrom r started (.choice (bs.map (andThen · k)) .done)
    let k' ← projectFrom r (startedAfter.headD st) k
    let ps ← bs.mapM (projectFrom r st)
    -- a branch the role is absent from begins, for it, with what follows: the branches are told
    -- apart by what arrives first, so they are merged with what follows
    let absentSomewhere := (ps.flatMap Local.alternatives).any fun p => match p with | .done => true | _ => false
    if c != r && absentSomewhere && !isDone && involves r k then
      return ← projectFrom r started (.choice (bs.map (andThen · k)) .done)
    let here ← if c == r then pure (Local.select ps .done) else mergeBranches r c started ps
    pure (Local.andThen here k')
  | .par bs k => do pure (.par (← bs.mapM (projectFrom r started)) (← projectFrom r started k))
  | .join n bs k => do pure (.join n (← bs.mapM (projectFrom r started)) (← projectFrom r started k))
  | .loop n b => do pure (.loop n (← projectFrom r started b))
  | .var n => pure (.var n)
  -- an included protocol the role has no part in, and which only ends by going on to what follows
  -- (a continue out of it counts as a part), is nothing to it: it need not follow the loops in there
  | .box _ b k => if involves r b then projectFrom r started (andThen b k) else projectFrom r started k
  -- every instance is a fresh session: nobody has taken part in it yet
  | .sessions b k => do
    let k' ← projectFrom r started k
    if involves r b then pure (.sessions (← projectFrom r false b) k') else pure k'
  | .done => pure .done

/-- The protocol with its nested `accept` blocks taken out: what the roles of one session do in
it themselves. -/
partial def withoutNested : Global R → Global R
  | .msg i k => .msg i (withoutNested k)
  | .act a l k => .act a l (withoutNested k)
  | .choice bs k => .choice (bs.map withoutNested) (withoutNested k)
  | .par bs k => .par (bs.map withoutNested) (withoutNested k)
  | .join n bs k => .join n (bs.map withoutNested) (withoutNested k)
  | .loop n b => .loop n (withoutNested b)
  | .var n => .var n
  | .sessions _ k => withoutNested k
  | .box _ b k => withoutNested (andThen b k)
  | .done => .done

/-- The bodies of the `accept` blocks nested directly in a protocol (not inside one another). -/
partial def nestedSessions : Global R → List (Global R)
  | .msg _ k | .act _ _ k => nestedSessions k
  | .choice bs k => bs.flatMap nestedSessions ++ nestedSessions k
  | .par bs k | .join _ bs k => bs.flatMap nestedSessions ++ nestedSessions k
  | .loop _ b => nestedSessions b
  | .var _ | .done => []
  | .sessions b k => b :: nestedSessions k
  | .box _ b k => nestedSessions (andThen b k)

/-- Project the global type onto one role. A role that takes part only in nested `accept` blocks
is a service, such as a text-message gateway: it handles each of those sessions on its own and never
sees the conversation around them, so its local type serves them (`accept { ... }`) and is not
projected through the choices of the enclosing session. When it serves different sessions, each
must start with a message of its own, so it can tell which one has begun. -/
def project [DecidableEq R] [ToString R] (r : R) (g : Global R) : Except String (Local R) := do
  let (body, after) := match g with | .sessions b k => (b, k) | other => (other, Global.done)
  let inner := (nestedSessions body).filter (involves r)
  if inner.isEmpty || involves r (withoutNested body) || involves r after then
    projectFrom r false g
  else
    let served ← inner.mapM (projectFrom r false)
    match served.eraseDups with
    | [l] => pure (.sessions l .done)
    | ls =>
      let firsts := ls.map Local.firstReceives
      let all := firsts.filterMap id
      if all.length == ls.length && all.all (fun f => !f.isEmpty) &&
          (all.flatten).eraseDups.length == all.flatten.length then
        pure (.sessions (.offer ls .done) .done)
      else
        throw s!"{r} serves sessions that it cannot tell apart from their first message"

/-! ### Accept blocks that end (selfhost.session.accept-until) -/

/-- The messages that end the sessions of an accept block with this body, and the body without the marks. -/
partial def peel : Global R → List String × Global R
  | .box n b .done => match Global.untilOf? n with
    | some l => let (ls, g) := peel b; (l :: ls, g)
    | none => ([], .box n b .done)
  | g => ([], g)

/-- A body marked as ended by each of `ls` that does not mark it already. -/
def untilEach (ls : List String) (b : Global R) : Global R :=
  let own := (peel b).1
  (ls.filter (!own.contains ·)).foldr (fun l g => .box (Global.untilName l) g .done) b

/-- The first messages `a` and `b` may exchange from here, whatever other roles do first, and whether
the protocol can end without one. -/
partial def firstBetween [BEq R] (a b : R) : Global R → List (Interaction R) × Bool
  | .done => ([], true)
  | .var _ => ([], false)
  | .msg i k => if (i.src == a && i.dst == b) || (i.src == b && i.dst == a) then ([i], false) else firstBetween a b k
  | .act _ _ k | .sessions _ k => firstBetween a b k
  | .choice bs k => after ((bs.map (firstBetween a b)).any (·.2)) bs k
  | .par bs k => after ((bs.map (firstBetween a b)).all (·.2)) bs k
  | .join n bs k => after (((bs.map (firstBetween a b)).filter (·.2)).length ≥ n) bs k
  | .loop _ b' => firstBetween a b b'
  | .box _ b' k => firstBetween a b (andThen b' k)
where
  after (ends : Bool) (bs : List (Global R)) (k : Global R) : List (Interaction R) × Bool :=
    let firsts := bs.flatMap fun x => (firstBetween a b x).1
    if ends then let (more, e) := firstBetween a b k; (firsts ++ more, e) else (firsts, false)

/-- Every accept block of `g` at any depth, outermost first: the messages that end its sessions, its
own and those of the blocks around it, its body, and the conversations around it, innermost first. -/
partial def nests (g : Global R) (untils : List String := []) (around : List (Global R) := []) :
    List (List String × Global R × List (Global R)) :=
  (nestedSessions g).flatMap fun b =>
    let (ls, inner) := peel b
    let ls := (ls ++ untils).eraseDups
    (ls, inner, g :: around) :: nests inner ls (g :: around)

/-- The loops a protocol continues into without entering them. -/
partial def continues : Global R → List String
  | .var n => [n]
  | .msg _ k | .act _ _ k | .sessions _ k => continues k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap continues ++ continues k
  | .loop n b => (continues b).filter (· != n)
  | .box _ b k => continues b ++ continues k
  | .done => []

/-- Whether `g` can reach an accept block `l` ends after it has sent `l`. -/
partial def reachedAfter (l : String) (loops : List (String × Global R)) (after : List (Global R)) : Global R → Bool
  | .msg i k => (i.label == l && reaches [] (k :: after)) || reachedAfter l loops after k
  | .act _ _ k | .sessions _ k => reachedAfter l loops after k
  | .choice bs k | .par bs k | .join _ bs k => bs.any (reachedAfter l loops (k :: after)) || reachedAfter l loops after k
  | .loop n b => reachedAfter l ((n, b) :: loops) after b
  | .box _ b k => reachedAfter l loops (k :: after) b || reachedAfter l loops after k
  | .var _ | .done => false
where
  reaches (seen : List String) (gs : List (Global R)) : Bool :=
    gs.any (fun g => (nestedSessions g).any fun b => (peel b).1.contains l) ||
      match (gs.flatMap continues).find? (fun n => !seen.contains n) with
      | some n => reaches (n :: seen) ((loops.lookup n).toList ++ gs)
      | none => false

/-- What is wrong with the ending messages of accept blocks: each must be one the conversation around
the block sends, and its sender must be able to know that nothing is on its way to it. -/
def untilIssues [DecidableEq R] [ToString R] (g : Global R) : List String :=
  let (body, whole) := match g with | .sessions b _ => ((peel b).2, (peel b).1) | other => (other, [])
  let msgs := fun (x : Global R) => (steps (withoutNested x)).filterMap fun | .msg i => some i | .act .. => none
  let conversations := body :: (nests body).map (·.2.1)
  whole.map (fun l => s!"accept until {l}: an accept block a protocol begins with is read as the whole protocol, so no conversation around it sends {l}; write the message that opens the conversation before the block") ++
  conversations.flatMap fun conv => (nestedSessions conv).flatMap fun b =>
    let (ls, inner) := peel b
    ls.flatMap fun l =>
      let here := s!"accept until {l}: "
      let ends := (msgs conv).filter (·.label == l)
      match ends with
      | [] => if (labels (withoutNested conv)).contains l
          then [here ++ s!"{l} is an event at one role; name a message, which says between whom the sessions end"]
          else [here ++ s!"the conversation around the block never sends {l}"]
      | m :: more =>
        let bodies := inner :: (nests inner).map (·.2.1)
        let all := bodies.flatMap fun x => (steps x).filterMap fun | .msg i => some i | .act .. => none
        let pair := all.filter fun i => (i.src == m.src && i.dst == m.dst) || (i.src == m.dst && i.dst == m.src)
        let begins := bodies.flatMap fun x => (firstBetween m.src m.dst x).1
        -- a message from the other role that answers nothing, or that starts a session, may be on its way
        let own := (pair.filter fun i => i.src != m.src && (i.cause.isNone || begins.any (·.label == i.label))).map (·.label) |>.eraseDups
        (if more.any fun i => i.src != m.src || i.dst != m.dst then
          [here ++ s!"{l} is not always sent from {m.src} to {m.dst}, so it does not say between whom the sessions end"] else []) ++
        (if (conversations.filter fun x => (labels (withoutNested x)).contains l).length > 1 then
          [here ++ s!"another conversation also sends {l}, so it does not say which one's sessions end"] else []) ++
        (if pair.isEmpty then [here ++ s!"it ends nothing: {m.src} and {m.dst} exchange no message in the block"] else []) ++
        (if own.isEmpty then [] else
          [here ++ s!"{m.src} sends {l}, but {m.dst} may send it {" or ".intercalate own} unasked in the block, so {m.src} cannot know that none is on its way; let {m.dst} send the message that ends them, or name what {" and ".intercalate own} answers as its cause"]) ++
        (if reachedAfter l [] [] conv then
          [here ++ s!"the conversation can reach the block again after {l}, but its sessions have ended for good"] else [])

/-- Every issue of the core rules, for the given roles. -/
def issues [DecidableEq R] [ToString R] (g : Global R) (roles : List R) : List String :=
  (choiceIssues g ++ causeIssues g ++ untilIssues g ++
    roles.filterMap (fun r => match (project r g : Except String (Local R)) with | .error e => some e | .ok _ => none)).eraseDups

/-! ## Bridge to the durable artifact format -/

instance : Inhabited GrammarExpr := ⟨.empty⟩

/-- Translate to the `GrammarExpr` that LeanFM's existing artifacts and checks consume. -/
partial def toGrammarExpr [ToString R] (task : String) : Global R → GrammarExpr
  | .msg i k => .seq (.event ⟨task, toString i.src, toString i.dst, i.label⟩) (toGrammarExpr task k)
  | .act r l k => .seq (.event ⟨task, toString r, toString r, l⟩) (toGrammarExpr task k)
  | .choice bs k => match k with
    | .done => .choice (bs.map (toGrammarExpr task))
    | _ => .seq (.choice (bs.map (toGrammarExpr task))) (toGrammarExpr task k)
  | .par bs k => .seq (bs.foldl (fun acc b => .parallel acc (toGrammarExpr task b)) .empty) (toGrammarExpr task k)
  | .join n bs k => .seq (.thresholdJoin n (bs.map (toGrammarExpr task))) (toGrammarExpr task k)
  | .loop n b => .seq (.repeat (toGrammarExpr task b)) (.ref n)
  | .sessions b k => .seq (.repeat (toGrammarExpr task b)) (toGrammarExpr task k)
  | .box _ b k => toGrammarExpr task (andThen b k)
  | .var _ => .empty
  | .done => .empty

/-! ## Who has verified whom (selfhost.session.tls) -/

/-- Every message id with its sender and receiver, in the order written. -/
partial def idEnds : Global String → List (String × String × String)
  | .msg i k => (match i.id with | some x => [(x, i.src, i.dst)] | none => []) ++ idEnds k
  | .act _ _ k => idEnds k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap idEnds ++ idEnds k
  | .loop _ b => idEnds b
  | .sessions b k | .box _ b k => idEnds b ++ idEnds k
  | .var _ | .done => []

/-- Each message marked with who has verified whom, from the TLS each role demands (`tls` or
`mtls`; none when it is not listed). A message travels on a connection its sender opens to its
receiver, except a reply: one whose cause names a message from its receiver to its sender, and
that names no route of its own, travels back on that message's connection. A message with a route is
a new request on a connection its sender opens, whatever its cause (selfhost.transport.reply). On a connection the opener has verified the acceptor when the
acceptor demands tls or mtls, and the acceptor has verified the opener when it demands mtls. -/
partial def withTransport (transport : List (String × String)) (g : Global String) : Global String :=
  let ends := idEnds g
  let demands (r : String) : String := (transport.lookup r).getD ""
  let mark (i : Interaction String) : Interaction String :=
    let reply : Bool := i.route.isNone && match i.cause with
      | some c => match ends.find? (·.1 == c) with
        | some (_, a, b) => a == i.dst && b == i.src
        | none => false
      | none => false
    -- the opener and the acceptor of the connection this message travels on
    let acceptor : String := if reply then i.src else i.dst
    let openerSees : Bool := demands acceptor == "tls" || demands acceptor == "mtls"
    let acceptorSees : Bool := demands acceptor == "mtls"
    let senderSees : Bool := if reply then acceptorSees else openerSees
    let receiverSees : Bool := if reply then openerSees else acceptorSees
    { i with verifiedReceiver := senderSees, verifiedSender := receiverSees }
  let rec go : Global String → Global String
    | .msg i k => .msg (mark i) (go k)
    | .act r l k => .act r l (go k)
    | .choice bs k => .choice (bs.map go) (go k)
    | .par bs k => .par (bs.map go) (go k)
    | .join n bs k => .join n (bs.map go) (go k)
    | .loop n b => .loop n (go b)
    | .sessions b k => .sessions (go b) (go k)
    | .box n b k => .box n (go b) (go k)
    | other => other
  go g

/-- Each message marked with what a deployment says of its link: `facts src dst` is (onNet, sealed)
for the link from `src` to `dst`, none when the deployment has no such link (selfhost.transport.plaintext).
A link on one machine is verified both ways, by the host that runs both roles. Changes no message,
order or state. -/
partial def withLinks (facts : String → String → Option (Bool × Bool)) : Global String → Global String
  | .msg i k =>
    let i' := match facts i.src i.dst with
      | some (n, s) => if n then { i with onNet := true, sealed := s }
          else { i with onNet := false, sealed := s, verifiedReceiver := true, verifiedSender := true }
      | none => i
    .msg i' (withLinks facts k)
  | .act r l k => .act r l (withLinks facts k)
  | .choice bs k => .choice (bs.map (withLinks facts)) (withLinks facts k)
  | .par bs k => .par (bs.map (withLinks facts)) (withLinks facts k)
  | .join n bs k => .join n (bs.map (withLinks facts)) (withLinks facts k)
  | .loop n b => .loop n (withLinks facts b)
  | .sessions b k => .sessions (withLinks facts b) (withLinks facts k)
  | .box n b k => .box n (withLinks facts b) (withLinks facts k)
  | other => other

end Global
end LeanFM.Session
