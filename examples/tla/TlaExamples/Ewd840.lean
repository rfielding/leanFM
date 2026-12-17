import TlaExamples.Model

/-! Transliterated from specifications/ewd840 of github.com/tlaplus/Examples (MIT licence):
EWD840.tla (N = 3) and SyncTerminationDetection.tla (N = 7). Nodes are 0..N-1; a color is a Bool,
true for black. -/

namespace TlaExamples.Ewd840
open LeanFM.Inductive

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bools k).flatMap fun l => [false, true].map (· :: l)

/-! ### EWD840.tla -/

structure St where
  active : List Bool
  /-- true is black. -/
  color : List Bool
  tpos : Nat
  /-- true is black. -/
  tcolor : Bool

def ewd840 (N : Nat) : Search St where
  init := (bools N).flatMap fun a => (bools N).flatMap fun c => (List.range N).map fun t => ⟨a, c, t, true⟩
  actions :=
    [("InitiateProbe", fun s => if s.tpos = 0 ∧ (s.tcolor ∨ s.color[0]! = true) then
        [{ s with tpos := N - 1, tcolor := false, color := s.color.set 0 false }] else [])] ++
    ((List.range' 1 (N - 1)).map fun i => (s!"PassToken({i})", fun s =>
      if s.tpos = i ∧ (!s.active[i]! ∨ s.color[i]! = true ∨ s.tcolor) then
        [{ s with tpos := i - 1, tcolor := s.color[i]! || s.tcolor, color := s.color.set i false }]
      else [])) ++
    ((List.range N).map fun i => (s!"SendMsg({i})", fun s =>
      if s.active[i]! then
        ((List.range N).filter (· ≠ i)).map fun j =>
          { s with active := s.active.set j true, color := if j > i then s.color.set i true else s.color }
      else [])) ++
    ((List.range N).map fun i => (s!"Deactivate({i})", fun s =>
      if s.active[i]! then [{ s with active := s.active.set i false }] else []))
  key := fun s => s!"{s.active}|{s.color}|{s.tpos}|{s.tcolor}"

def terminated (s : St) : Bool := s.active.all (!·)

def terminationDetection (s : St) : Bool :=
  !(s.tpos = 0 && !s.tcolor && !s.color[0]! && !s.active[0]!) || terminated s

def inv (N : Nat) (s : St) : Bool :=
  (List.range N).all (fun i => !(s.tpos < i) || !s.active[i]!) ||
  (List.range (s.tpos + 1)).any (fun j => s.color[j]!) || s.tcolor

/-! ### SyncTerminationDetection.tla -/

structure Sync where
  active : List Bool
  terminationDetected : Bool

def sync (N : Nat) : Search Sync where
  init := (bools N).flatMap fun a =>
    let t := a.all (!·)
    (if t then [false, true] else [false]).map fun d => ⟨a, d⟩
  actions :=
    ((List.range N).map fun i => (s!"Terminate({i})", fun s =>
      if s.active[i]! then
        let a := s.active.set i false
        let t := a.all (!·)
        (if t = s.terminationDetected then [t] else [s.terminationDetected, t]).map fun d => ⟨a, d⟩
      else [])) ++
    ((List.range N).flatMap fun i => (List.range N).map fun j => (s!"Wakeup({i},{j})", fun s =>
      if s.active[i]! then [{ s with active := s.active.set j true }] else [])) ++
    [("DetectTermination", fun s => if s.active.all (!·) then [{ s with terminationDetected := true }] else [])]
  key := fun s => s!"{s.active}|{s.terminationDetected}"

def models : List Model :=
  [Model.ofSearch "ewd840" "EWD840.tla" "EWD840.cfg" (ewd840 3)
    [("TypeOK", fun s => s.tpos < 3), ("TerminationDetection", terminationDetection), ("Inv", inv 3)]
    (deadlock := false) (manifest := some 302) (note := "PROPERTIES Liveness and TDSpec are not checked."),
   Model.ofSearch "ewd840" "SyncTerminationDetection.tla" "SyncTerminationDetection.cfg" (sync 7)
    [("TypeOK", fun _ => true), ("TDCorrect", fun s => !s.terminationDetected || s.active.all (!·))]
    (manifest := some 129) (note := "PROPERTIES Quiescence and Liveness are not checked.")]

end TlaExamples.Ewd840
-- not included: APEWD840.cfg, APSyncTerminationDetection.cfg: symbolic (Apalache) models
-- not included: EWD840_anim.cfg: simulation, not exhaustive search
