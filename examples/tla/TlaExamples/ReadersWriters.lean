import TlaExamples.Model

/-! Transliterated from specifications/ReadersWriters of github.com/tlaplus/Examples (MIT licence):
ReadersWriters.tla as MC.tla instantiates it (NumActors = 3). Actors are numbered from 0;
`readers` and `writers` are membership flags; a waiting entry is (true for "read", actor). -/

namespace TlaExamples.ReadersWriters
open LeanFM.Inductive

structure St where
  readers : List Bool
  writers : List Bool
  waiting : List (Bool × Nat)

def spec (n : Nat) : Search St where
  init := [⟨List.replicate n false, List.replicate n false, []⟩]
  actions :=
    let actors := List.range n
    [("TryRead", fun s => actors.filterMap fun a =>
        if (true, a) ∉ s.waiting then some { s with waiting := s.waiting ++ [(true, a)] } else none),
     ("TryWrite", fun s => actors.filterMap fun a =>
        if (false, a) ∉ s.waiting then some { s with waiting := s.waiting ++ [(false, a)] } else none),
     ("ReadOrWrite", fun s => match s.waiting with
        | [] => []
        | (isRead, a) :: rest =>
          if s.writers.any id then []
          else if isRead then [{ s with readers := s.readers.set a true, waiting := rest }]
          else if s.readers.any id then []
          else [{ s with writers := s.writers.set a true, waiting := rest }]),
     ("Stop", fun s => actors.filterMap fun a =>
        if s.readers[a]! then some { s with readers := s.readers.set a false }
        else if s.writers[a]! then some { s with writers := s.writers.set a false }
        else none)]
  key := fun s => s!"{s.readers}{s.writers}{s.waiting}"

def typeOK (n : Nat) (s : St) : Bool :=
  s.readers.length = n && s.writers.length = n && s.waiting.all (·.2 < n)

def safety (s : St) : Bool :=
  !(s.readers.any id && s.writers.any id) && (s.writers.filter id).length ≤ 1

def models : List Model :=
  [Model.ofSearch "ReadersWriters" "MC.tla" "MC.cfg" (spec 3) [("TypeOK", typeOK 3), ("Safety", safety)]
    (manifest := some 21527) (note := "PROPERTY Liveness is temporal and not checked by explore.")]

end TlaExamples.ReadersWriters

-- not included: APReadersWriters.cfg: an Apalache (symbolic) model, not an exhaustive TLC search.
