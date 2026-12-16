import LeanFM.Refinement
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# From state search to proof (selfhost.logic.search-to-proof)

A TLA-style specification is a state, its initial states and its steps, each step a named action.
TLC checks one by listing every reachable state of one small instance, so its cost multiplies with
every process and every value. A proof costs its own size instead, and holds for every instance:
an invariant that holds initially and is kept by each action holds in every reachable state
(`invariant`).

The two meet here. `explore` searches a small instance, as TLC does: it finds bugs, with the
shortest run that reaches one. `houdini` takes candidate invariants, keeps those true in every
state the search reached, and checks the survivors together for induction over a bounded domain;
a state where they hold with a successor where some do not is a counterexample to induction (CTI),
and the candidates it breaks are dropped. What survives is what a proof can be built from: one
`Init → Inv` and one `Inv ∧ action → Inv'` per action, proved once for every instance.
-/

namespace LeanFM.Inductive

/-- A specification over states `σ`, executable on a small instance: its initial states, its
actions (each giving the successors of a state), and a key that tells states apart. -/
structure Search (σ : Type) where
  init : List σ
  actions : List (String × (σ → List σ))
  key : σ → String

/-- The specification as a relation, as `LeanFM.Refinement` states one. -/
def Search.toSpec (S : Search σ) : LeanFM.Refinement.Spec σ where
  init s := s ∈ S.init
  next s t := ∃ a ∈ S.actions, t ∈ a.2 s

/-- An invariant that holds initially and that each action keeps holds in every reachable state. -/
theorem invariant (S : Search σ) (inv : σ → Prop) (hinit : ∀ s ∈ S.init, inv s)
    (hstep : ∀ a ∈ S.actions, ∀ s, inv s → ∀ t ∈ a.2 s, inv t) :
    ∀ s, S.toSpec.Reachable s → inv s := by
  intro s h
  induction h with
  | init hi => exact hinit _ hi
  | step _ hn ih =>
    obtain ⟨a, ha, ht⟩ := hn
    exact hstep a ha _ ih _ ht

/-- One step of a run: the action taken and the state it led to. -/
structure Step (σ : Type) where
  action : String
  state : σ

/-- What a search found: the states and transitions, the depth reached, whether it stopped at
the limit, the states themselves, and the first property broken with the run to it. -/
structure Report (σ : Type) where
  states : Nat
  transitions : Nat
  depth : Nat
  limited : Bool
  reached : Array σ
  violation : Option (String × List (Step σ))

/-- Breadth-first search from the initial states through every action, each state kept once by
its key, up to `limit` states. The first state breaking a property in `props` stops it, answered
with the shortest run reaching it. -/
def explore (S : Search σ) (props : List (String × (σ → Bool))) (limit : Nat := 1000000) : Report σ := Id.run do
  let mut seen : Std.HashMap String (Option (String × String)) := {}
  let mut byKey : Std.HashMap String σ := {}
  let mut frontier : Array σ := #[]
  let mut reached : Array σ := #[]
  let mut transitions := 0
  let mut depth := 0
  -- the run to a state: follow each key back to the state it came from
  let runTo := fun (seen : Std.HashMap String (Option (String × String))) (byKey : Std.HashMap String σ) (k : String) =>
    Id.run do
      let mut out : List (String × String) := []
      let mut cur := k
      for _ in [0:limit + 1] do
        match seen.get? cur with
        | some (some (act, prev)) =>
          out := (act, cur) :: out
          cur := prev
        | _ =>
          out := ("Init", cur) :: out
          break
      return out.filterMap fun (act, key) => (byKey.get? key).map fun s => ({ action := act, state := s } : Step σ)
  for s in S.init do
    let k := S.key s
    unless seen.contains k do
      seen := seen.insert k none
      byKey := byKey.insert k s
      frontier := frontier.push s
      reached := reached.push s
      for (name, p) in props do
        if !p s then
          return { states := reached.size, transitions, depth, limited := false, reached,
                   violation := some (name, runTo seen byKey k) }
  while !frontier.isEmpty do
    let mut next : Array σ := #[]
    for s in frontier do
      for (act, step) in S.actions do
        for t in step s do
          transitions := transitions + 1
          let k := S.key t
          unless seen.contains k do
            if reached.size ≥ limit then
              return { states := reached.size, transitions, depth, limited := true, reached, violation := none }
            seen := seen.insert k (some (act, S.key s))
            byKey := byKey.insert k t
            next := next.push t
            reached := reached.push t
            for (name, p) in props do
              if !p t then
                return { states := reached.size, transitions, depth := depth + 1, limited := false, reached,
                         violation := some (name, runTo seen byKey k) }
    if !next.isEmpty then depth := depth + 1
    frontier := next
  return { states := reached.size, transitions, depth, limited := false, reached, violation := none }

/-- A candidate dropped, and why: false in a reached state, or broken by a CTI (a state where the
survivors all held, the action, and the successor where this candidate does not), saying whether
search reached the CTI's state. -/
inductive Dropped (σ : Type) where
  | unreached (name : String) (state : σ)
  | cti (name : String) (state : σ) (action : String) (successor : σ) (reachable : Bool)

def Dropped.name : Dropped σ → String
  | .unreached n _ => n
  | .cti n _ _ _ _ => n

/-- Houdini: keep the candidates true in every reached state, then drop, one CTI at a time, those
a step from a state of `domain` where all survivors hold can break, until none can. Answers the
survivors (an inductive invariant over `domain`) and each candidate dropped with its reason. -/
def houdini (S : Search σ) (reached : Array σ) (domain : Array σ) (cands : List (String × (σ → Bool))) :
    List String × List (Dropped σ) := Id.run do
  let reachedKeys : Std.HashSet String := reached.foldl (fun h s => h.insert (S.key s)) {}
  let mut live := cands
  let mut dropped : Array (Dropped σ) := #[]
  for (name, p) in cands do
    if let some s := reached.find? (fun s => !p s) then
      live := live.filter (·.1 != name)
      dropped := dropped.push (.unreached name s)
  -- each pass finds one CTI and drops what it breaks; at most one pass per candidate drops anything
  for _ in [0:cands.length + 1] do
    let mut found : Option (σ × String × σ) := none
    for s in domain do
      if found.isSome then break
      if live.all (fun (_, p) => p s) then
        for (act, step) in S.actions do
          if found.isSome then break
          for t in step s do
            if !live.all (fun (_, p) => p t) then
              found := some (s, act, t)
              break
    match found with
    | none => break
    | some (s, act, t) =>
      let broken := live.filter (fun (_, p) => !p t)
      live := live.filter (fun (_, p) => p t)
      for (name, _) in broken do
        dropped := dropped.push (.cti name s act t (reachedKeys.contains (S.key s)))
  return (live.map (·.1), dropped.toList)

end LeanFM.Inductive
