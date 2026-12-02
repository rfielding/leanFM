import LeanFM.CTL

/-! The depth-first CTL checker LeanFM used before the labelling checker (clause
selfhost.mcp.logic.checker), over the same six constructors (the derived operators reach it through
their definitions): kept for tests only, which compare its depth-first search with the labelling. -/

namespace LeanFM.CTL.Dfs
open LeanFM.CTL

variable {S : Type}

partial def existsUntil [DecidableEq S]
    (succ : S -> List S) (p q : S -> Bool) (seen : List S) (s : S) : Bool :=
  if q s then
    true
  else if seen.contains s then
    false
  else if !p s then
    false
  else
    (succ s).any (existsUntil succ p q (s :: seen))

partial def allUntilFrom [DecidableEq S]
    (succ : S -> List S) (p q : S -> Bool) (seen : List S) (s : S) : Bool :=
  if q s then
    true
  else if seen.contains s then
    false
  else if !p s then
    false
  else
    match succ s with
    | [] => false
    | next => next.all (allUntilFrom succ p q (s :: seen))

partial def holds [DecidableEq S] (succ : S -> List S) (s : S) : CTL S -> Bool
  | .atom p => p s
  | .neg p => !(holds succ s p)
  | .and p q => holds succ s p && holds succ s q
  | .ex p => (succ s).any (fun s' => holds succ s' p)
  | .eu p q => existsUntil succ (fun s' => holds succ s' p) (fun s' => holds succ s' q) [] s
  | .au p q => allUntilFrom succ (fun s' => holds succ s' p) (fun s' => holds succ s' q) [] s

end LeanFM.CTL.Dfs
