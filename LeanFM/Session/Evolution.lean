import LeanFM.Session.Calls
import LeanFM.CallLimits
import Std.Data.HashSet

/-!
# Protocol evolution: which roles can change independently (clause selfhost.session.evolution)

When a protocol changes, a deployed system runs a mix of versions for a while. For each role in
both versions, `Global.compat` answers two questions on the composed system itself:

* Can it upgrade first? Its new local type runs with the old local type of every role of the old
  protocol.
* Can it stay behind? Its old local type runs with the new local type of every role of the new
  protocol.

The composed system is explored to every reachable state (`explore`): a message is taken when the
sender may send it and the receiver may receive it there, an event when its role may perform it,
and a role with several choices of its own may commit to one, so a choice nobody else accepts is
found. A state where nothing can happen and some role cannot stop is stuck; the answer is the path
to it and what each role still expects. This is the multiparty question itself, so it accepts
changes that a role-by-role subtyping check would refuse (a Desk that answers Refused at once is
fine when the old Member accepts Refused there).

Negative requirements: a deadlock, a message nobody will accept, and a role left waiting are each
reported with the path to them; only roles of the versions being composed take part; the search is
bounded (`maxStates` states) and says so rather than answering yes when it runs out.
-/

namespace LeanFM.Session
namespace Evolution

/-- A step of a local type: a send (`!`), a receive (`?`) or an event (`#`) of this role. -/
structure Step where
  kind  : Char
  peer  : String
  label : String
  deriving BEq, Inhabited, Repr

def Step.text (s : Step) : String :=
  match s.kind with
  | '!' => s!"send {s.label} to {s.peer}"
  | '?' => s!"receive {s.label} from {s.peer}"
  | _ => s!"{s.label}"

/-- Sends and events are this role's own choice; receives are the others'. -/
def Step.own (s : Step) : Bool := s.kind != '?'

/-- A continue becomes the loop entered again, its name marked so that a choice's continuation is
never appended to it: it holds what follows already (selfhost.session.no-path-listing). -/
partial def subst (n : String) (body : Local String) : Local String → Local String
  | .var m => if m == n then .loop (Local.reentryMark ++ n) body else .var m
  | .loop m b => if m == n || m == Local.reentryMark ++ n then .loop m b else .loop m (subst n body b)
  | .send t l k => .send t l (subst n body k)
  | .recv f l k => .recv f l (subst n body k)
  | .act l k => .act l (subst n body k)
  | .select bs k => .select (bs.map (subst n body)) (subst n body k)
  | .offer bs k => .offer (bs.map (subst n body)) (subst n body k)
  | .par bs k => .par (bs.map (subst n body)) (subst n body k)
  | .join m bs k => .join m (bs.map (subst n body)) (subst n body k)
  | .sessions b k => .sessions (subst n body b) (subst n body k)
  | .done => .done

/-- Whether the role may stop here. -/
partial def nullable : Local String → Bool
  | .done => true
  | .send .. | .recv .. | .act .. | .var _ => false
  | .select bs k | .offer bs k => bs.any nullable && nullable k
  | .par bs k => bs.all nullable && nullable k
  | .join n bs k => (bs.filter nullable).length ≥ n && nullable k
  | .loop _ b => nullable b
  | .sessions b k => nullable b && nullable k

/-- Every step the role may take next, with what remains after it. -/
partial def moves (fuel : Nat := 32) : Local String → List (Step × Local String)
  | .send t l k => [({ kind := '!', peer := t, label := l }, k)]
  | .recv f l k => [({ kind := '?', peer := f, label := l }, k)]
  | .act l k => [({ kind := '#', peer := "", label := l }, k)]
  -- a branch's moves, then what follows the choice (selfhost.session.choice-continuation)
  | .select bs k | .offer bs k =>
    bs.flatMap (fun b => (moves fuel b).map fun (s, r) => (s, Local.andThen r k)) ++
      (if bs.any nullable then moves fuel k else [])
  | .par bs k =>
    let inner := (List.range bs.length).flatMap fun i =>
      (moves fuel bs[i]!).map fun (s, r) => (s, Local.par (bs.set i r) k)
    inner ++ (if bs.all nullable then moves fuel k else [])
  | .join n bs k =>
    let inner := (List.range bs.length).flatMap fun i =>
      (moves fuel bs[i]!).map fun (s, r) => (s, Local.join n (bs.set i r) k)
    let fired := if (bs.filter nullable).length ≥ n then moves fuel (.par (k :: bs.filter (!nullable ·)) .done) else []
    inner ++ fired
  | .loop n b =>
    let n0 := if n.startsWith Local.reentryMark then (n.drop Local.reentryMark.length).toString else n
    if fuel == 0 then [] else moves (fuel - 1) (subst n0 (.loop n0 b) b)
  | .sessions b k => moves fuel (Typestate.append b k)
  | .var _ | .done => []

def key (l : Local String) : String := l.render

/-- Numbers for local types (selfhost.session.long-protocols): a node is numbered by its
constructor, data and children's numbers, so two local types get the same number exactly when
they are the same tree, as `key` renders them; a state is compared by its roles' numbers, which
cost O(1) to hash, where its rendered text grew with the protocol. -/
structure Numbers where
  index : Std.HashMap (String × String × Array Nat) Nat := {}
  memo : Std.HashMap USize Nat := {}
  keep : Array (Local String) := #[]
  deriving Inhabited

def Numbers.node (it : Numbers) (tag data : String) (kids : Array Nat) : Numbers × Nat :=
  match it.index.get? (tag, data, kids) with
  | some i => (it, i)
  | none => let i := it.index.size; ({ it with index := it.index.insert (tag, data, kids) i }, i)

/-- The plain definition: every part walked, shared or not (used for its meaning). -/
partial def Numbers.numberRef (it : Numbers) : Local String → Numbers × Nat
  | l => step it l numberRef
where
  step (it : Numbers) (l : Local String) (rec : Numbers → Local String → Numbers × Nat) : Numbers × Nat :=
    let many := fun (it : Numbers) (ls : List (Local String)) =>
      ls.foldl (fun (acc : Numbers × Array Nat) x => let (it, i) := rec acc.1 x; (it, acc.2.push i)) (it, #[])
    match l with
    | .done => it.node "." "" #[]
    | .send r lab k => let (it, a) := rec it k; it.node "!" s!"{r},{lab}" #[a]
    | .recv r lab k => let (it, a) := rec it k; it.node "?" s!"{r},{lab}" #[a]
    | .act lab k => let (it, a) := rec it k; it.node "#" lab #[a]
    | .select bs k => let (it, ids) := many it (bs ++ [k]); it.node "+" (toString bs.length) ids
    | .offer bs k => let (it, ids) := many it (bs ++ [k]); it.node "&" (toString bs.length) ids
    | .par bs k => let (it, ids) := many it (bs ++ [k]); it.node "p" (toString bs.length) ids
    | .join n bs k => let (it, ids) := many it (bs ++ [k]); it.node "j" s!"{n},{bs.length}" ids
    | .loop n b => let (it, a) := rec it b; it.node "l" n #[a]
    | .var n => it.node "v" n #[]
    | .sessions b k => let (it, ids) := many it [b, k]; it.node "s" "" ids

/-- The same, numbering each part shared in memory once, and holding it so its address stays its own. -/
unsafe def Numbers.numberUnsafe (it : Numbers) (l : Local String) : Numbers × Nat :=
  let rec go (it : Numbers) (l : Local String) : Numbers × Nat :=
    let p := ptrAddrUnsafe l
    match it.memo.get? p with
    | some i => (it, i)
    | none =>
      let (it, i) := numberRef.step it l go
      ({ it with memo := it.memo.insert p i, keep := it.keep.push l }, i)
  go it l

@[implemented_by Numbers.numberUnsafe]
def Numbers.number (it : Numbers) (l : Local String) : Numbers × Nat := it.numberRef l

def maxStates : Nat := 5000

structure Failure where
  path   : List String
  reason : String
  deriving Inhabited

def list (ss : List Step) : String := ", ".intercalate (ss.map Step.text)

/-- A role commits to one of its own steps: its local type narrowed to that step. -/
def commit (s : Step) (k : Local String) : Local String :=
  if s.kind == '!' then .send s.peer s.label k else .act s.label k

/-- The steps the composed system can take from `st` (one local type per role), each with a text
for the path: a message both sides take together, an event, or a role committing to one of its
own choices. -/
def transitions (roles : List String) (st : List (Local String)) : List (String × List (Local String)) :=
  (List.range roles.length).flatMap fun i =>
    let me := roles[i]!
    let ms := moves 32 st[i]!
    let own := ms.filter (·.1.own)
    let steps := own.flatMap fun (s, k) =>
      if s.kind == '#' then [(s!"{me}: {s.label}", st.set i k)]
      else match roles.idxOf? s.peer with
        | none => []
        | some j =>
          (moves 32 st[j]!).filterMap fun (r, k2) =>
            if r.kind == '?' && r.peer == me && r.label == s.label
            then some (s!"{me} -> {s.peer}: {s.label}", (st.set i k).set j k2) else none
    let commits := if (own.map (·.1)).eraseDups.length > 1 || (own.length ≥ 1 && own.length < ms.length)
      then own.map fun (s, k) => (s!"{me} chooses to {s.text}", st.set i (commit s k)) else []
    steps ++ commits

/-- Why a state with nothing left to do is stuck: what each role still expects. -/
def stuck (roles : List String) (st : List (Local String)) : String :=
  let parts := (List.range roles.length).filterMap fun i =>
    if nullable st[i]! then none else
    let ms := (moves 32 st[i]!).map (·.1)
    let own := ms.filter (·.own)
    let rest := ms.filter (!·.own)
    let what := (if own.isEmpty then [] else [s!"is stuck trying to {list own.eraseDups}"]) ++
      (if rest.isEmpty then [] else [s!"waits to {list rest.eraseDups}"])
    some s!"{roles[i]!} {" and ".intercalate what}"
  "; ".intercalate parts

/-- Explore every state the composed system can reach; the first stuck one, with its path. -/
partial def explore (roles : List String) (start : List (Local String)) (maxStates : Nat := maxStates) : Except String (Option Failure) := Id.run do
  -- a state is its roles' numbers (Numbers), not their rendered text, which grew with the protocol
  let keyOf (nums : Numbers) (st : List (Local String)) : Numbers × List Nat :=
    st.foldr (fun l (acc : Numbers × List Nat) => let (n, i) := acc.1.number l; (n, i :: acc.2)) (nums, [])
  let (n0, k0) := keyOf {} start
  let mut nums := n0
  -- a set, not a list: membership in a list made exploring n states cost n² comparisons
  let mut seen : Std.HashSet (List Nat) := ({} : Std.HashSet (List Nat)).insert k0
  let mut frontier : List (List String × List (Local String)) := [([], start)]
  while !frontier.isEmpty do
    let mut next := []
    for (path, st) in frontier do
      let ts := transitions roles st
      if ts.isEmpty && !(st.all nullable) then
        return .ok (some { path := path.reverse, reason := stuck roles st })
      for (label, st') in ts do
        let (n', k) := keyOf nums st'
        nums := n'
        if !seen.contains k then
          if seen.size ≥ maxStates then
            return .error s!"more than {maxStates} states to explore; the check stopped without an answer ({CallLimits.raise "evolutionStates" maxStates})"
          seen := seen.insert k
          next := (label :: path, st') :: next
    frontier := next.reverse
  return .ok none

end Evolution

/-- For one role of two versions of a protocol. -/
structure RoleCompat where
  role : String
  /-- the new version of this role runs with the others' old versions without getting stuck -/
  upgradeFirst : Except String (Option Evolution.Failure)
  /-- the old version of this role runs with the others' new versions without getting stuck -/
  stayBehind : Except String (Option Evolution.Failure)

/-- Each role present in both versions: can it upgrade before the others, and can it stay on the
old version after the others upgrade? Upgrading first runs its new version with the old version of
every role of the old protocol; staying behind runs its old version with the new version of every
role of the new protocol. Each composed system is explored to every reachable state. -/
def Global.compat (new old : Global String) (newRoles oldRoles : List String) (maxStates : Nat := Evolution.maxStates) : Except String (List RoleCompat) := do
  let ln ← newRoles.mapM fun r => (new.project r).mapError (s!"the new {r}: " ++ ·)
  let lo ← oldRoles.mapM fun r => (old.project r).mapError (s!"the old {r}: " ++ ·)
  let shared := newRoles.filter oldRoles.contains
  pure <| shared.map fun r =>
    let i := oldRoles.idxOf r
    let j := newRoles.idxOf r
    { role := r
      upgradeFirst := Evolution.explore oldRoles (lo.set i ln[j]!) maxStates
      stayBehind := Evolution.explore newRoles (ln.set j lo[i]!) maxStates }

end LeanFM.Session
