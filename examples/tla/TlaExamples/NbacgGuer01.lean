import TlaExamples.Model

/-! Transliterated from specifications/nbacg_guer01 of github.com/tlaplus/Examples (MIT licence):
nbacg_guer01.tla with N = 3, the non-blocking atomic commitment of Guerraoui's 2001 paper with a
failure detector. Processes are numbered from 0; pc is 0 "YES", 1 "NO", 2 "SENT", 3 "ABORT",
4 "COMMIT", 5 "BYZ". -/

namespace TlaExamples.NbacgGuer01
open LeanFM.Inductive

structure St where
  nSntNo : Nat
  nSntYes : Nat
  nSntNoF : Nat
  nSntYesF : Nat
  nRcvdYes : List Nat
  nRcvdNo : List Nat
  someFail : List Bool
  pc : List Nat

def choices {α : Type} (opts : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (choices opts n).flatMap fun l => opts.map (· :: l)

def spec (N : Nat) : Search St where
  init := (choices [0, 1] N).flatMap fun pc => (choices [false, true] N).map fun f =>
    ⟨0, 0, 0, 0, List.replicate N 0, List.replicate N 0, f, pc⟩
  actions :=
    let procs := List.range N
    let each := fun (g : St → Nat → List St) (s : St) => procs.flatMap (g s)
    let setPc := fun (s : St) (i v : Nat) => { s with pc := s.pc.set i v }
    [("Crash", each fun s i =>
        let p := s.pc[i]!
        if p ≠ 5 then
          [{ setPc s i 5 with nSntYesF := if p = 0 then s.nSntYesF + 1 else s.nSntYesF,
                              nSntNoF := if p = 1 then s.nSntNoF + 1 else s.nSntNoF }]
        else []),
     ("Receive", each fun s i =>
        if s.pc[i]! = 2 then
          (if s.nRcvdYes[i]! < s.nSntYes + s.nSntYesF then
            [{ s with nRcvdYes := s.nRcvdYes.set i (s.nRcvdYes[i]! + 1) }] else []) ++
          (if s.nRcvdNo[i]! < s.nSntNo + s.nSntNoF then
            [{ s with nRcvdNo := s.nRcvdNo.set i (s.nRcvdNo[i]! + 1) }] else []) ++
          (if s.nRcvdYes[i]! = s.nSntYes + s.nSntYesF && s.nRcvdNo[i]! = s.nSntNo + s.nSntNoF then [s]
           else [])
        else []),
     ("SendYes", each fun s i =>
        if s.pc[i]! = 0 && !s.someFail[i]! then [{ setPc s i 2 with nSntYes := s.nSntYes + 1 }] else []),
     ("SendNo", each fun s i =>
        if s.pc[i]! = 1 && !s.someFail[i]! then [{ setPc s i 2 with nSntNo := s.nSntNo + 1 }] else []),
     ("AbortNoYes", each fun s i =>
        if s.someFail[i]! && (s.pc[i]! = 0 || s.pc[i]! = 1) then [setPc s i 3] else []),
     ("AbortSent", each fun s i => if s.pc[i]! = 2 && s.nRcvdNo[i]! > 0 then [setPc s i 3] else []),
     ("Commit", each fun s i =>
        if s.pc[i]! = 2 && s.nRcvdNo[i]! = 0 && s.nRcvdYes[i]! ≥ N then [setPc s i 4] else []),
     ("Unchanged", fun s => if N > 0 then [s] else [])]
  key := fun s =>
    s!"{s.nSntNo},{s.nSntYes},{s.nSntNoF},{s.nSntYesF},{s.nRcvdYes},{s.nRcvdNo},{s.someFail},{s.pc}"

def typeOK (N : Nat) (s : St) : Bool :=
  s.nSntNo ≤ N && s.nSntYes ≤ N && s.nSntNoF ≤ N && s.nSntYesF ≤ N &&
  s.nRcvdYes.all (· ≤ s.nSntYes + s.nSntYesF) && s.nRcvdNo.all (· ≤ s.nSntNo + s.nSntNoF) &&
  s.pc.all (· ≤ 5) && s.pc.length = N && s.someFail.length = N

def models : List Model :=
  [Model.ofSearch "nbacg_guer01" "nbacg_guer01.tla" "nbacg_guer01.cfg" (spec 3) [("TypeOK", typeOK 3)]
    (manifest := some 24922)
    (note := "PROPERTIES AgrrLtl AbortValidityLtl CommitValidityLtl TerminationLtl are temporal and not checked by explore.")]

end TlaExamples.NbacgGuer01

-- not included: APnbacg_guer01.cfg: an Apalache (symbolic) model, not an exhaustive TLC search.
