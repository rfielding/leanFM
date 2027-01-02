import LeanFM.SessionCtl.Faithful

/-!
# Each thread runs its own instance of the protocol (clause selfhost.session.threads)

A protocol is not one machine that every thread shares. The protocol's own thread, and each branch
of a `parallel` or `join` block, runs its own copy, with its own place in it. In the thread that
writes a block, the block is one step, from the fork to the join; each branch is a thread of its own.
Interleaving the threads never changes what any of them may do next, so a thread's typestates, its
faithful rules and the questions about its own messages are decided over that thread's own machine:
the sizes add up, they never multiply.
-/

namespace LeanFM.SessionCtl.Threads
open LeanFM.Session
open Lean LeanFM.Session

/-- One thread: its name and its own steps, each block it forks one step. -/
structure Thread where
  name : String
  body : Global String
  /-- How the thread is started: each ancestor thread's body with the fork step that starts the next,
  the protocol's own first; empty for the protocol's own thread. -/
  forks : List (Global String × String) := []
  /-- the messages that can end its session, which its body then holds (`cut`) -/
  endedBy : List String := []

/-- The role a fork step is written at: no participant, since the step only stands for the block. -/
def forkRole : String := "(fork)"

/-- The fork step of block `n` of a thread: a parallel or join block, or an accept block. -/
def forkLabel (sessions : Bool) (n : Nat) : String :=
  if sessions then s!"accept block {n}" else s!"parallel block {n}"

/-- A block a thread forks: whether it is an accept block, and its branches (one for sessions). -/
abbrev Block := Bool × List (Global String)

/-- A thread's own body, each parallel, join or accept block replaced by one fork step, and the
blocks in the order they are written. An accept block is a thread of its own as much as a branch
is: each instance is a session, with its own place in its own protocol. -/
partial def own : Global String → StateM (List Block) (Global String)
  | .msg i k => .msg i <$> own k
  | .act r l k => .act r l <$> own k
  | .choice bs k => do
    let bs' ← bs.mapM own
    pure (.choice bs' (← own k))
  | .par bs k => do
    modify (· ++ [(false, bs)])
    let n := (← get).length
    .act forkRole (forkLabel false n) <$> own k
  | .join _ bs k => do
    modify (· ++ [(false, bs)])
    let n := (← get).length
    .act forkRole (forkLabel false n) <$> own k
  | .sessions b k => do
    modify (· ++ [(true, [b])])
    let n := (← get).length
    .act forkRole (forkLabel true n) <$> own k
  | .loop n b => .loop n <$> own b
  | .var n => pure (.var n)
  | .box n b k => do pure (.box n (← own b) (← own k))
  | .done => pure .done

/-- Every thread of a protocol, the protocol's own first: each branch of each parallel or join block
and the body of each accept block a thread named for its place (`P / branch 2`, `P / accept`,
with `block 1` before it when a thread forks more than one block), nested as the blocks nest. -/
partial def threadsFrom (name : String) (g : Global String) (forks : List (Global String × String)) : List Thread :=
  let (body, blocks) := (own g).run []
  let child := fun (j i : Nat) (sess : Bool) =>
    let place := if sess then "accept" else s!"branch {i + 1}"
    if blocks.length == 1 then s!"{name} / {place}" else s!"{name} / block {j + 1} {place}"
  { name, body, forks } :: (blocks.zipIdx.flatMap fun ((sess, bs), j) => bs.zipIdx.flatMap fun (b, i) =>
    threadsFrom (child j i sess) b (forks ++ [(body, forkLabel sess (j + 1))]))

partial def threads (name : String) (g : Global String) : List Thread := threadsFrom name g []

/-- Steps that send the messages labelled `ls` of `g`, any number of times: the conversation around an
accept block as the block's sessions see it (selfhost.session.accept-until). -/
def enders (g : Global String) (ls : List String) : Global String :=
  let sent := (g.steps.filterMap fun | .msg i => if ls.contains i.label then some i else none | .act .. => none)
  let once := sent.foldl (fun acc i => if acc.any (fun (x : Interaction String) => x.label == i.label) then acc else acc ++ [i]) []
  .loop "(ends)" (.choice (once.map (fun i => .msg { src := i.src, dst := i.dst, label := i.label } (.var "(ends)")) ++ [.done]) .done)

/-- The threads that are sessions a message ends, their own blocks and those around them counted, each
with that message able to come: its machine beside `enders`. -/
def cut (g : Global String) (ts : List Thread) : List Thread := ts.filterMap fun t =>
  let ls := ((Global.peel t.body).1 ++ t.forks.flatMap fun (x, _) => (Global.peel x).1).eraseDups
  if ls.isEmpty then none else
    some { t with endedBy := ls, name := s!"{t.name}, ended by {" or ".intercalate ls}", body := .par [.sessions (Global.untilEach ls t.body) .done, enders g ls] .done }

/-- Why a thread's own machine answers for the whole protocol, of `count` threads. -/
def Thread.alone (t : Thread) (count : Nat) : String :=
  s!" (decided over the own machine of thread {t.name}: " ++
    (if count == 2 then "the protocol's other thread cannot" else s!"the protocol's other {count - 1} threads cannot") ++
    " change what it may do next" ++
    (if t.endedBy.isEmpty then "" else s!" except by {" or ".intercalate t.endedBy}, which may come at any step of this machine") ++ ")"

/-- The threads as verdicts are decided over them: one a message can end is never decided as if none could. -/
def deciding (g : Global String) (ts : List Thread) : List Thread :=
  let ended := cut g ts
  ts.map fun t => (ended.find? fun e => e.forks.length == t.forks.length && e.name.startsWith (t.name ++ ", ended by ")).getD t

/-- Whether the thread is ever started: in each ancestor thread its fork step can happen. A thread
that is never started has no runs, so its own machine says nothing about what may happen. -/
def Thread.started (t : Thread) (b : LeanFM.Logic.Bounds) : Bool :=
  t.forks.all fun (body, lbl) =>
    match body.checkFormula "fork" (Json.mkObj [("EF", Json.mkObj [("on", Json.str lbl)])]) (b := b) with
    | .ok a => (a.getObjValAs? String "verdict").toOption == some "proved"
    | .error _ => false

/-- The message and event labels a thread writes itself, not its branches' and not its fork steps. -/
def Thread.labels (t : Thread) : List String :=
  (LeanFM.Session.Global.labels t.body).filter fun l => !l.startsWith "parallel block " && !l.startsWith "accept block "

/-- A thread's own machine and its typestates. -/
def Thread.typestates (t : Thread) (b : LeanFM.Logic.Bounds) : Except String Faithful.Typestates := do
  let (draft, _) ← t.body.draft t.name (maxStates := b.maxDraftStates)
  return Faithful.typestates (← Faithful.modelOfDraft draft b)

/-- The message labels a formula names with on, when every atom it reads is on, stop, true or false;
none when it reads anything else (a state of the whole model, a field, a secret, knowledge). -/
def onLabels (formula : Json) (b : LeanFM.Logic.Bounds) (drops : Bool := false) : Option (List String) :=
  match LeanFM.Logic.parseShared formula b with
  | .error _ => none
  | .ok f =>
    let atoms := f.atoms
    -- with drops (selfhost.mcp.logic.assumptions-dropped), (crashed R) names no message and (lost M) names M
    if atoms.all (fun a => match a with | .after _ | .terminal | .tt | .ff => true | .cut .. => drops | _ => false) then
      some (atoms.filterMap fun a => match a with | .after m | .cut "lost" m => some m | _ => none).eraseDups
    else none

/-- Whether a formula's claim is one a thread answers alone: an always about every point of it, a
possibly reached once it is running, or several of those together (never, stronglyImplies, leadsTo
and weaklyImplies unfold to these). A claim made at the protocol's start that something inevitably
happens, or holds on some path forever, depends on whether the thread is started at all, which is a
question about the threads above it; it is left to the interleaved model. -/
partial def oneThreadShape : LeanFM.Logic.Formula → Bool
  | .ag _ | .ef _ => true
  | .not (.ef _) => true
  -- an order between the thread's own messages (precedes): interleaving never reorders one thread's events
  | .not (.eu _ _) => true
  | .and fs => fs.all oneThreadShape
  | _ => false

/-- The one thread a formula is about: every message it names belongs to that thread and to no
other, and that thread is started. None for a protocol of one thread, a formula naming no message,
one naming messages of several threads, or a thread that is never started; those are decided over the
interleaved model. -/
def ownerOf (ts : List Thread) (formula : Json) (b : LeanFM.Logic.Bounds) : Option Thread := do
  if ts.length ≤ 1 then none
  let f ← (LeanFM.Logic.parseShared formula b).toOption
  if !oneThreadShape f.unfold then none
  let ls ← onLabels formula b
  if ls.isEmpty then none
  let holders := ts.filter fun t => ls.any t.labels.contains
  match holders with
  -- a thread that is never started is left to the interleaved model, which knows it has no runs
  | [t] => if ls.all t.labels.contains && t.started b then some t else none
  | _ => none

/-- The one thread a formula over a model with crashes is about (selfhost.mcp.logic.assumptions-dropped):
as ownerOf, reading (lost M) as naming M, and only when every crashed role sends or receives in that
thread, so the crash steps are in its own machine. Threads share no state, so a crash seen by one
thread's formula is decided there; the interleaved model would let another thread's loop starve it. -/
def ownerOfDropping (ts : List Thread) (formula : Json) (crashed : List String) (b : LeanFM.Logic.Bounds) : Option Thread := do
  if ts.length ≤ 1 then none
  let f ← (LeanFM.Logic.parseShared formula b).toOption
  if !oneThreadShape f.unfold then none
  let ls ← onLabels formula b (drops := true)
  if ls.isEmpty then none
  let holders := ts.filter fun t => ls.any t.labels.contains
  match holders with
  | [t] =>
    let roles := t.body.messages.flatMap fun i => [i.src, i.dst]
    if ls.all t.labels.contains && t.started b && crashed.all roles.contains then some t else none
  | _ => none

/-- The claim a composed formula makes, in words: (always (possibly stop)) can always end, (possibly
stop) can end; none for any other formula. -/
def composedClaim (formula : Json) (b : LeanFM.Logic.Bounds) : Option String :=
  match LeanFM.Logic.parseShared formula b with
  | .ok f => match f.unfold with
    | .ag (.ef .terminal) => some "can always end"
    | .ef .terminal => some "can end"
    | _ => none
  | .error _ => none

/-- Whether a formula is one the composition theorem decides from each thread's own machine: (always
(possibly stop)) or (possibly stop) (clause selfhost.session.threads-compose). -/
def alwaysCanEnd (formula : Json) (b : LeanFM.Logic.Bounds) : Bool :=
  (composedClaim formula b).isSome



/-- The theorem a composed verdict names as its evidence. -/
def compositionTheorem : String := "LeanFM.CompositionProofs.composition"

end LeanFM.SessionCtl.Threads
