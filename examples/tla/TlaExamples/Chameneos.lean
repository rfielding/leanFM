import TlaExamples.Model

/-! Transliterated from specifications/Chameneos of github.com/tlaplus/Examples (MIT licence):
Chameneos.tla with Chameneos.cfg (N = 4 meetings, M = 4 chameneoses). Colors are 0 (blue), 1 (red)
and 2 (yellow), Faded is 3; the meeting place holds a chameneos id 1..M or 0 (MeetingPlaceEmpty). -/

namespace TlaExamples.Chameneos
open LeanFM.Inductive

def N := 4
def M := 4
def faded := 3

structure St where
  /-- chameneoses[i + 1] = (color, meetings). -/
  cham : List (Nat × Nat)
  meetingPlace : Nat
  numMeetings : Nat

def complement (c1 c2 : Nat) : Nat := if c1 = c2 then c1 else 3 - c1 - c2

def setAt (l : List α) (i : Nat) (v : α) : List α := l.set i v

def col (s : St) (c : Nat) : Nat := (s.cham.getD (c - 1) (0, 0)).1
def met (s : St) (c : Nat) : Nat := (s.cham.getD (c - 1) (0, 0)).2

def meet (s : St) (cid : Nat) : List St :=
  if s.meetingPlace = 0 then
    if s.numMeetings < N then [{ s with meetingPlace := cid }]
    else [{ s with cham := setAt s.cham (cid - 1) (faded, met s cid) }]
  else if s.meetingPlace ≠ cid then
    let mp := s.meetingPlace
    let nc := complement (col s cid) (col s mp)
    let ch := setAt (setAt s.cham (cid - 1) (nc, met s cid + 1)) (mp - 1) (nc, met s mp + 1)
    [{ cham := ch, meetingPlace := 0, numMeetings := s.numMeetings + 1 }]
  else []

def colorings : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | k + 1 => (colorings k).flatMap fun l => [0, 1, 2].map fun c => (c, 0) :: l

def spec : Search St where
  init := (colorings M).map fun l => ⟨l, 0, 0⟩
  actions := (List.range M).map fun i =>
    (s!"Meet({i + 1})", fun s => if col s (i + 1) ≠ faded then meet s (i + 1) else [])
  key := fun s => s!"{s.cham},{s.meetingPlace},{s.numMeetings}"

def typeOK (s : St) : Bool :=
  s.cham.length = M && s.cham.all (fun (c, m) => c ≤ 3 && m ≤ N) && s.meetingPlace ≤ M

def sumMet (s : St) : Bool :=
  s.numMeetings ≠ N || (s.cham.map (·.2)).sum = 2 * N

def models : List Model :=
  [Model.ofSearch "Chameneos" "Chameneos.tla" "Chameneos.cfg" spec
    [("TypeOK", typeOK), ("SumMet", sumMet)] (deadlock := false) (manifest := some 34534)]

end TlaExamples.Chameneos
