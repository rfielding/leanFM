import LeanFM.Session.Conform

/-! An API's grammar followed (clause selfhost.session.api-grammar): in every run of a protocol, the
messages between the two roles that play an API's caller and callee form a sequence the API's
grammar allows, and wherever the protocol may stop the grammar may stop too. The product of the two
state graphs, explored breadth first: bounded by the product of their sizes (a deterministic grammar
keeps one state of its own per product state), never by interleaving independent sessions. Pure. -/

namespace LeanFM.Session.Follows

/-- Where following the grammar fails: the shortest run up to it, and why. -/
structure Failure where
  path : List String
  why : String
  deriving Repr, BEq

/-- Check `main` against the grammar `api`, whose roles `apiRoles` are played by `playedBy` (in
order) in `main`. Answers the failure, if any, and how many product states were explored. -/
def check (main api : Global String) (apiRoles playedBy : List String) (maxStates : Nat := Conform.graphMaxStates) :
    Except String (Option Failure × Nat) := do
  -- each accept block's session where its block stands: overlapping calls of different sessions are not compared
  let mg ← main.stateGraphInPlace maxStates
  let ag ← api.stateGraphInPlace maxStates
  let roleOf : List (String × String) := playedBy.zip apiRoles  -- main role ↦ api role
  let relevant (n : Conform.NextStep) : Option (String × String) :=
    if n.isAct then none else
    match roleOf.lookup n.src, roleOf.lookup n.dst with
    | some a, some b => some (a, b)
    | _, _ => none
  -- steps indexed by their source, so each product state reads only its own
  let index (es : List (String × String × Conform.NextStep)) : Std.HashMap String (List (String × String × Conform.NextStep)) :=
    es.foldl (fun acc e => acc.insert e.1 (acc.getD e.1 [] ++ [e])) {}
  let mainIx := index mg.edges
  let apiIx := index ag.edges
  let mainOut (st : String) := mainIx.getD st []
  let apiOut (st : String) := apiIx.getD st []
  let key (m : String) (as : List String) : String := m ++ "|" ++ ",".intercalate as
  let start := ("s0", ["s0"])
  let mut seen : Std.HashMap String (Option (String × String)) := ({} : Std.HashMap String _).insert (key start.1 start.2) none
  let mut labelOf : Std.HashMap String String := {}
  let mut queue : Array (String × List String) := #[start]
  let mut head := 0
  -- the run that reached a product state, read back through its parents
  let pathTo (seen : Std.HashMap String (Option (String × String))) (labelOf : Std.HashMap String String) (k : String) : List String := Id.run do
    let mut out : List String := []
    let mut cur := k
    for _ in [0:100000] do
      match seen.get? cur with
      | some (some (parent, _)) =>
        out := (labelOf.getD cur "") :: out
        cur := parent
      | _ => break
    return out
  while head < queue.size do
    let (m, as) := queue[head]!
    head := head + 1
    let k := key m as
    if mg.terminals.contains m && !as.any ag.terminals.contains then
      return (some { path := pathTo seen labelOf k,
                     why := s!"the protocol may stop here, but the grammar cannot: it is left in {", ".intercalate as}, waiting for {", ".intercalate ((as.flatMap fun a => (apiOut a).map (·.2.2.label)).eraseDups)}" }, seen.size)
    for (_, b, n) in mainOut m do
      let next ← match relevant n with
        | none => pure as
        | some (sa, da) =>
          let nexts := (as.flatMap fun a => (apiOut a).filterMap fun (_, d, e) =>
            if e.label == n.label && e.src == sa && e.dst == da && !e.isAct then some d else none).eraseDups
          if nexts.isEmpty then
            return (some { path := pathTo seen labelOf k ++ [n.label],
                           why := s!"the grammar does not allow {n.label} from {n.src} to {n.dst} here; it allows {", ".intercalate ((as.flatMap fun a => (apiOut a).map (·.2.2.label)).eraseDups)}" }, seen.size)
          pure (nexts.mergeSort (· ≤ ·))
      let k2 := key b next
      if !seen.contains k2 then
        if seen.size ≥ maxStates then throw s!"following the grammar explored more than {maxStates} states"
        seen := seen.insert k2 (some (k, n.label))
        labelOf := labelOf.insert k2 n.label
        queue := queue.push (b, next)
  return (none, seen.size)

end LeanFM.Session.Follows
