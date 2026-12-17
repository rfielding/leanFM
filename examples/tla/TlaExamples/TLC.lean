import TlaExamples.Model

/-! Transliterated from specifications/TLC of github.com/tlaplus/Examples (MIT licence):
TLCMC.tla as TestGraphs.tla instantiates it over StateGraphs.tla's graph G7 (the default when the
environment sets no GRAPH), with one worker (K = 1, no K in the environment) and Constraint TRUE. Sets are sorted lists;
a function L is a sorted list of pairs; `state = null` is `none`. -/

namespace TlaExamples.TLC
open LeanFM.Inductive

/-- Insert into a sorted list without duplicates. -/
def ins [Ord α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => match compare x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: ins x ys

instance : Ord (Nat × Nat) := lexOrd

/-- `(s :> l) @@ L`: `L` with `s` mapped to `l` (the left function wins where both are defined). -/
def extend (L : List (Nat × Nat)) (s l : Nat) : List (Nat × Nat) :=
  (L.filter (·.1 != s)).foldl (fun acc p => ins p acc) [(s, l)]

def lookup (L : List (Nat × Nat)) (s : Nat) : Nat := ((L.find? (·.1 == s)).map (·.2)).getD 0

/-- G7: `actions[s - 1]` are the arcs of state `s`. -/
def g7 : List (List Nat) :=
  [[8,35],[15,46,22,23,50],[20,26,34],[5,18,28,37,43],[18,28],[44],[14,29],[42,45],[20,49],[10,12,31,47],
   [1,8,29,30,35,42],[22,31],[10,12,22,27],[23,24,48],[9,22,49],[9,35,50],[10],[21,25,39],[7,29,33,43],[16,41],[],
   [4,36,39,47],[7],[12,22,23],[5,6,39,44],[3,35],[10,13,17],[6,25,33,32,43],[23,30,40,45],[23,50],[24,38],
   [19,33],[6,7,14,38,48],[3,9,20],[3,20,41],[10,38,47],[21,43],[6,10,36,48],[36,38,39],[19,43],[16],
   [29,45],[32],[38,39],[40],[9,15,16,50],[17],[24,31],[13,22,34],[35,23,50]]
def initials7 : List Nat := [1]
def violations7 : List Nat := [50]

/-- SuccessorsOf: the arcs of `s` other than to itself, sorted. -/
def successorsOf (s : Nat) : List Nat := (g7[s - 1]!.filter (· ≠ s)).foldl (fun acc t => ins t acc) []

/-! ## TLCMC -/

inductive Pc where
  | init | initPost | scsr | each | trc | done
  deriving DecidableEq, Repr

structure Mc where
  pc : Pc
  S : List Nat
  C : List Nat
  state : Option Nat
  successors : List Nat
  i : Nat
  counterexample : List Nat
  T : List (Nat × Nat)
  L : List (Nat × Nat)

def predecessor (T : List (Nat × Nat)) (v : Nat) : Nat := ((T.find? (·.2 == v)).map (·.1)).getD 0

def tlcmc : Search Mc where
  init := [⟨.init, initials7, [], none, [], 1, [], [], []⟩]
  actions :=
    [("init", fun s => if s.pc ≠ .init then [] else
        if s.i ≤ s.S.length then
          let st := s.S[s.i - 1]!
          let s' := { s with state := some st, C := ins st s.C, L := extend s.L st 0, i := s.i + 1 }
          [if violations7.contains st then { s' with counterexample := [st], pc := .trc } else { s' with pc := .init }]
        else [{ s with pc := .initPost }]),
     ("initPost", fun s => if s.pc = .initPost then [{ s with pc := .scsr }] else []),
     ("scsr", fun s => if s.pc ≠ .scsr then [] else
        if s.S.length ≠ 0 then
          -- K = 1: idx \in 1..1
          let st := s.S[0]!
          let s' := { s with state := some st, S := s.S.drop 1,
                             successors := (successorsOf st).filter fun t => !s.C.contains t }
          [if (successorsOf st).isEmpty then { s' with counterexample := [st], pc := .trc } else { s' with pc := .each }]
        else [{ s with pc := .done }]),
     ("each", fun s => if s.pc ≠ .each then [] else
        if s.successors.isEmpty then [{ s with pc := .scsr }] else
        let st := s.state.getD 0
        s.successors.map fun succ =>
          let s' := { s with successors := s.successors.erase succ, C := ins succ s.C, S := s.S ++ [succ],
                             T := s.T ++ [(st, succ)], L := extend s.L succ (lookup s.L st + 1) }
          if violations7.contains succ then { s' with counterexample := [st, succ], pc := .trc }
          else { s' with pc := .each }),
     ("trc", fun s => if s.pc ≠ .trc then [] else
        let h := s.counterexample.headD 0
        if !initials7.contains h then [{ s with counterexample := predecessor s.T h :: s.counterexample }]
        else [{ s with pc := .done }]),
     ("Terminating", fun s => if s.pc = .done then [s] else [])]
  key := fun s =>
    s!"{repr s.pc}|{s.S}|{s.C}|{s.state}|{s.successors}|{s.i}|{s.counterexample}|{s.T}|{s.L}"

def models : List Model :=
  [Model.ofSearch "TLC" "TestGraphs.tla" "TestGraphs.cfg" tlcmc [] (manifest := some 2590)
    (note := "graph G7 and K = 1, the defaults with no GRAPH or K in the environment; PROPERTIES Termination, Live and Refinement (temporal) are not checked")]

end TlaExamples.TLC

-- not included: TestMCReachability.cfg: over 11 million distinct states (TLC run here stopped at 600 s), too large for explore
