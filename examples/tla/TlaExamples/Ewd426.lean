import TlaExamples.Model

/-! Transliterated from specifications/ewd426 of github.com/tlaplus/Examples (MIT licence):
TokenRing.tla, Dijkstra's self-stabilizing token ring, with N = 6 nodes and M = 6 counter values. -/

namespace TlaExamples.Ewd426
open LeanFM.Inductive

def N := 6
def M := 6

/-- c[i] for node i in 0..N-1. -/
abbrev St := List Nat

def counters : Nat → List St
  | 0 => [[]]
  | k + 1 => (counters k).flatMap fun l => (List.range M).map (· :: l)

def spec : Search St where
  init := counters N
  actions :=
    [("CreateToken", fun c => if c[0]! = c[N - 1]! then [c.set 0 ((c[N - 1]! + 1) % M)] else [])] ++
    (List.range' 1 (N - 1)).map fun i => (s!"PassToken({i})", fun (c : St) =>
      if c[i]! ≠ c[i - 1]! then [c.set i c[i - 1]!] else [])
  key := fun c => s!"{c}"

def models : List Model :=
  [Model.ofSearch "ewd426" "TokenRing.tla" "TokenRing.cfg" spec
    [("TypeOK", fun c => c.length = N && c.all (· < M))] (deadlock := false) (manifest := some 46656)
    (note := "PROPERTY Stab is not checked; ALIAS Alias only renames the printed states.")]

end TlaExamples.Ewd426
-- not included: APTokenRing.cfg: a symbolic (Apalache) model
-- not included: SimTokenRing.cfg: generation, not exhaustive search
