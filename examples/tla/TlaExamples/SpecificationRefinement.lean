import TlaExamples.Model

/-! Transliterated from specifications/SpecificationRefinement of github.com/tlaplus/Examples (MIT licence):
abstract.tla, good.tla and bad.tla, two threads (`Threads == 1..2`, index 0 and 1 here). The refinement
properties (good.cfg: Refinement, RefinesBad; bad.cfg: Refinement) are temporal and not checked. -/

namespace TlaExamples.SpecificationRefinement
open LeanFM.Inductive

inductive Pc where
  | start | inc | done
  deriving DecidableEq, Repr, Inhabited

def Pc.str : Pc → String
  | .start => "start" | .inc => "inc" | .done => "done"

def upd (l : List α) (i : Nat) (v : α) : List α := l.set i v

def pcKey (pc : List Pc) : String := ",".intercalate (pc.map Pc.str)

def threads : List Nat := [0, 1]

structure Abs where
  pc : List Pc
  counter : Nat

def abstractSpec : Search Abs where
  init := [⟨[.start, .start], 0⟩]
  actions := [("Next", fun s => threads.filterMap fun t =>
    if s.pc[t]! = .start then some ⟨upd s.pc t .done, s.counter + 1⟩ else none)]
  key := fun s => s!"{pcKey s.pc}|{s.counter}"

structure Good where
  pc : List Pc
  counter : Nat
  tmp : List Nat
  lock : Nat

def goodSpec : Search Good where
  init := [⟨[.start, .start], 0, [0, 0], 0⟩]
  actions :=
    [("StartToInc", fun s => threads.filterMap fun t =>
        if s.pc[t]! = .start ∧ s.lock = 0 then
          some ⟨upd s.pc t .inc, s.counter, upd s.tmp t s.counter, t + 1⟩ else none),
     ("IncToDone", fun s => threads.filterMap fun t =>
        if s.pc[t]! = .inc ∧ s.lock = t + 1 then
          some ⟨upd s.pc t .done, s.tmp[t]! + 1, s.tmp, 0⟩ else none)]
  key := fun s => s!"{pcKey s.pc}|{s.counter}|{s.tmp}|{s.lock}"

structure Bad where
  pc : List Pc
  counter : Nat
  tmp : List Nat

def badSpec : Search Bad where
  init := [⟨[.start, .start], 0, [0, 0]⟩]
  actions :=
    [("StartToInc", fun s => threads.filterMap fun t =>
        if s.pc[t]! = .start then some ⟨upd s.pc t .inc, s.counter, upd s.tmp t s.counter⟩ else none),
     ("IncToDone", fun s => threads.filterMap fun t =>
        if s.pc[t]! = .inc then some ⟨upd s.pc t .done, s.tmp[t]! + 1, s.tmp⟩ else none)]
  key := fun s => s!"{pcKey s.pc}|{s.counter}|{s.tmp}"

def models : List Model :=
  [Model.ofSearch "SpecificationRefinement" "abstract.tla" "abstract.cfg" abstractSpec [] (deadlock := false)
      (manifest := some 4),
   Model.ofSearch "SpecificationRefinement" "good.tla" "good.cfg" goodSpec [] (deadlock := false)
      (manifest := some 9) (note := "PROPERTIES Refinement and RefinesBad (temporal) are not checked"),
   Model.ofSearch "SpecificationRefinement" "bad.tla" "bad.cfg" (tlc := some 13) (result := "liveness") badSpec [] (deadlock := false)
      (note := "PROPERTY Refinement (temporal) is not checked; TLC reports it violated, a liveness failure")]

end TlaExamples.SpecificationRefinement
