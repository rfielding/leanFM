import TlaExamples.Model

/-! Transliterated from specifications/TeachingConcurrency of github.com/tlaplus/Examples (MIT licence):
Simple.tla (N = 5) and SimpleRegular.tla (N = 8), the PlusCal translations of Lamport's
"Teaching Concurrency" algorithm with atomic and with regular registers. -/

namespace TlaExamples.TeachingConcurrency
open LeanFM.Inductive

/-! ## Simple: pc 0 = "a", 1 = "b", 2 = "Done" -/

structure St where
  x : List Nat
  y : List Nat
  pc : List Nat

def simple (N : Nat) : Search St where
  init := [⟨List.replicate N 0, List.replicate N 0, List.replicate N 0⟩]
  actions :=
    [("a", fun s => (List.range N).filterMap fun i =>
        if s.pc[i]! = 0 then some { s with x := s.x.set i 1, pc := s.pc.set i 1 } else none),
     ("b", fun s => (List.range N).filterMap fun i =>
        if s.pc[i]! = 1 then some { s with y := s.y.set i s.x[(i + N - 1) % N]!, pc := s.pc.set i 2 }
        else none),
     ("Terminating", fun s => if s.pc.all (· = 2) then [s] else [])]
  key := fun s => s!"{s.x}{s.y}{s.pc}"

def simplePCorrect (N : Nat) (s : St) : Bool :=
  !((List.range N).all fun i => s.pc[i]! = 2) || (List.range N).any fun i => s.y[i]! = 1

def simpleTypeOK (N : Nat) (s : St) : Bool :=
  s.x.length = N && s.y.length = N && s.pc.length = N &&
  s.x.all (· ≤ 1) && s.y.all (· ≤ 1) && s.pc.all (· ≤ 2)

def simpleInv (N : Nat) (s : St) : Bool :=
  simpleTypeOK N s &&
  ((List.range N).all fun i => s.pc[i]! = 0 || s.x[i]! = 1) &&
  (((List.range N).any fun i => s.pc[i]! ≠ 2) || (List.range N).any fun i => s.y[i]! = 1)

/-! ## SimpleRegular: x[i] a nonempty subset of {0, 1} coded 1 = {0}, 2 = {1}, 3 = {0, 1};
pc 0 = "a1", 1 = "a2", 2 = "b", 3 = "Done" -/

def regular (N : Nat) : Search St where
  init := [⟨List.replicate N 1, List.replicate N 0, List.replicate N 0⟩]
  actions :=
    [("a1", fun s => (List.range N).filterMap fun i =>
        if s.pc[i]! = 0 then some { s with x := s.x.set i 3, pc := s.pc.set i 1 } else none),
     ("a2", fun s => (List.range N).filterMap fun i =>
        if s.pc[i]! = 1 then some { s with x := s.x.set i 2, pc := s.pc.set i 2 } else none),
     ("b", fun s => (List.range N).flatMap fun i =>
        if s.pc[i]! = 2 then
          let r := s.x[(i + N - 1) % N]!
          ([0, 1].filter fun v => (r >>> v) % 2 = 1).map fun v =>
            { s with y := s.y.set i v, pc := s.pc.set i 3 }
        else []),
     ("Terminating", fun s => if s.pc.all (· = 3) then [s] else [])]
  key := fun s => s!"{s.x}{s.y}{s.pc}"

def regularPCorrect (N : Nat) (s : St) : Bool :=
  !((List.range N).all fun i => s.pc[i]! = 3) || (List.range N).any fun i => s.y[i]! = 1

def regularTypeOK (N : Nat) (s : St) : Bool :=
  s.x.length = N && s.y.length = N && s.pc.length = N &&
  s.x.all (fun r => 1 ≤ r && r ≤ 3) && s.y.all (· ≤ 1) && s.pc.all (· ≤ 3)

def regularInv (N : Nat) (s : St) : Bool :=
  regularTypeOK N s &&
  ((List.range N).all fun i => s.pc[i]! < 2 || s.x[i]! = 2) &&
  (((List.range N).any fun i => s.pc[i]! ≠ 3) || (List.range N).any fun i => s.y[i]! = 1)

def models : List Model :=
  [Model.ofSearch "TeachingConcurrency" "Simple.tla" "Simple.cfg" (simple 5)
    [("PCorrect", simplePCorrect 5), ("TypeOK", simpleTypeOK 5), ("Inv", simpleInv 5)]
    (manifest := some 723),
   Model.ofSearch "TeachingConcurrency" "SimpleRegular.tla" "SimpleRegular.cfg" (regular 8)
    [("PCorrect", regularPCorrect 8), ("TypeOK", regularTypeOK 8), ("Inv", regularInv 8)]
    (manifest := some 277726)]

end TlaExamples.TeachingConcurrency
