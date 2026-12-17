import TlaExamples.Model

/-! Transliterated from specifications/DiningPhilosophers of github.com/tlaplus/Examples (MIT licence):
DiningPhilosophers.tla (also as DiningPhilosophers_anim.tla extends it, an animation alias only) and
DiningPhilosophersPCal.tla (the PlusCal translation, Chandy and Misra's clean and dirty forks).
Philosophers and forks are 1 … N; a set of them is a sorted list. -/

namespace TlaExamples.DiningPhilosophers
open LeanFM.Inductive

/-! ## DiningPhilosophers.tla -/

structure St where
  /-- `philosophers[p - 1]`, the forks p holds. -/
  philosophers : List (List Nat)
  forks : List Nat

def ins (x : Nat) (l : List Nat) : List Nat := if l.contains x then l else (x :: l).mergeSort
def del (x : Nat) (l : List Nat) : List Nat := l.erase x

def spec (n : Nat) : Search St :=
  let left (p : Nat) := p
  let right (p : Nat) := p % n + 1
  let held (s : St) (p : Nat) := s.philosophers.getD (p - 1) []
  let take (f : Nat) (s : St) (p : Nat) : List St :=
    if s.forks.contains f then
      [{ forks := del f s.forks, philosophers := s.philosophers.set (p - 1) (ins f (held s p)) }]
    else []
  let takeLeft (p : Nat) (s : St) : List St :=
    if p % 2 = 0 → held s p = [right p] then take (left p) s p else []
  let takeRight (p : Nat) (s : St) : List St :=
    if p % 2 = 1 → held s p = [left p] then take (right p) s p else []
  let release (p : Nat) (s : St) : List St :=
    if held s p = ins (left p) [right p] then
      [{ forks := ins (left p) (ins (right p) s.forks), philosophers := s.philosophers.set (p - 1) [] }]
    else []
  { init := [⟨List.replicate n [], (List.range n).map (· + 1)⟩]
    actions := (List.range n).flatMap fun i => let p := i + 1
      [(s!"TakeLeft({p})", takeLeft p), (s!"TakeRight({p})", takeRight p), (s!"Release({p})", release p)]
    key := fun s => s!"{s.philosophers}|{s.forks}" }

def invariants (n : Nat) : List (String × (St → Bool)) :=
  [("TypeOK", fun s => s.philosophers.length = n &&
      (s.philosophers.flatten ++ s.forks).all fun f => 1 ≤ f && f ≤ n),
   ("NoDeadlock", fun s => (spec n).actions.any fun (_, f) => !(f s).isEmpty)]

/-! ## DiningPhilosophersPCal.tla -/

inductive Pc where
  | loop | eat | think
  deriving DecidableEq, Repr

def Pc.name : Pc → String
  | .loop => "Loop" | .eat => "Eat" | .think => "Think"

structure Fork where
  holder : Nat
  clean : Bool

structure PSt where
  /-- `forks[f - 1]`. -/
  forks : List Fork
  pc : List Pc
  hungry : List Bool

def pcalSpec (np : Nat) : Search PSt :=
  let leftFork (p : Nat) := p
  let rightFork (p : Nat) := if p = np then 1 else p + 1
  let leftPhil (p : Nat) := if p = 1 then np else p - 1
  let rightPhil (p : Nat) := if p = np then 1 else p + 1
  let fork (s : PSt) (f : Nat) : Fork := s.forks.getD (f - 1) ⟨0, false⟩
  let canEat (s : PSt) (p : Nat) :=
    (fork s (leftFork p)).holder = p && (fork s (rightFork p)).holder = p &&
      (fork s (leftFork p)).clean && (fork s (rightFork p)).clean
  let pcOf (s : PSt) (p : Nat) := s.pc.getD (p - 1) .loop
  let loop (p : Nat) (s : PSt) : List PSt :=
    if pcOf s p = .loop then
      let lf := fork s (leftFork p)
      let rf := fork s (rightFork p)
      let forks :=
        if lf.holder = p && !lf.clean then s.forks.set (leftFork p - 1) ⟨leftPhil p, true⟩
        else if rf.holder = p && !rf.clean then s.forks.set (rightFork p - 1) ⟨rightPhil p, true⟩
        else s.forks
      let next : Pc := if s.hungry.getD (p - 1) false then (if canEat s p then .eat else .loop) else .think
      [{ s with forks, pc := s.pc.set (p - 1) next }]
    else []
  let think (p : Nat) (s : PSt) : List PSt :=
    if pcOf s p = .think then
      [{ s with hungry := s.hungry.set (p - 1) true, pc := s.pc.set (p - 1) .loop }]
    else []
  let eat (p : Nat) (s : PSt) : List PSt :=
    if pcOf s p = .eat then
      let dirty (fs : List Fork) (f : Nat) := fs.set (f - 1) { (fs.getD (f - 1) ⟨0, false⟩) with clean := false }
      [{ hungry := s.hungry.set (p - 1) false, forks := dirty (dirty s.forks (leftFork p)) (rightFork p),
         pc := s.pc.set (p - 1) .loop }]
    else []
  { init := [⟨(List.range np).map (fun i => let f := i + 1; ⟨if f = 2 then 1 else f, false⟩),
              List.replicate np .loop, List.replicate np true⟩]
    actions := (List.range np).flatMap fun i => let p := i + 1
      [(s!"Loop({p})", loop p), (s!"Think({p})", think p), (s!"Eat({p})", eat p)]
    key := fun s => s!"{s.forks.map fun f => (f.holder, f.clean)}|{s.pc.map Pc.name}|{s.hungry}" }

def pcalInvariants (np : Nat) : List (String × (PSt → Bool)) :=
  let leftFork (p : Nat) := p
  let rightFork (p : Nat) := if p = np then 1 else p + 1
  let share (p q : Nat) := [leftFork p, rightFork p].any fun f => [leftFork q, rightFork q].contains f
  [("TypeOK", fun s => s.forks.length = np && s.forks.all (fun f => 1 ≤ f.holder && f.holder ≤ np) &&
      s.hungry.length = np && s.pc.length = np),
   ("ExclusiveAccess", fun s => (List.range np).all fun i => (List.range np).all fun j =>
      let p := i + 1; let q := j + 1
      !(p ≠ q && share p q) || !(s.pc.getD i .loop = .eat && s.pc.getD j .loop = .eat))]

def models : List Model :=
  [Model.ofSearch "DiningPhilosophers" "DiningPhilosophers.tla" "DiningPhilosophers.cfg" (spec 5)
    (invariants 5) (manifest := some 58)
    (note := "PROPERTY NoLivelock NoStarvation (temporal) is not checked by explore"),
   Model.ofSearch "DiningPhilosophers" "DiningPhilosophers_anim.tla" "DiningPhilosophers_anim.cfg" (spec 5)
    [] (manifest := some 58)
    (note := "the module adds only an animation ALIAS (SVG community module) to DiningPhilosophers.tla"),
   Model.ofSearch "DiningPhilosophers" "DiningPhilosophersPCal.tla" "DiningPhilosophersPCal.cfg"
    (pcalSpec 5) (pcalInvariants 5) (manifest := some 67)
    (note := "PROPERTY NobodyStarves (temporal) is not checked by explore")]

end TlaExamples.DiningPhilosophers
