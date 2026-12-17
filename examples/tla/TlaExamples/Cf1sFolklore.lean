import TlaExamples.Model

/-! Transliterated from specifications/cf1s-folklore of github.com/tlaplus/Examples (MIT licence):
cf1s_folklore.tla with N = 4, T = 1, F = 1 (processes numbered from 0). Next's `UNCHANGED vars`
disjunct (and Receive's) is the action Stutter. Faulty for a process at "V1" requires
`nSnt0F' = nSnt0F` and `nSnt0F' = nSnt1F + 1` (the spec's typo) and leaves nSnt1F' undefined; it is
never enabled here (nFaulty < F leaves nSnt0F = nSnt1F = 0), so it is left out. -/

namespace TlaExamples.Cf1sFolklore
open LeanFM.Inductive

def n : Nat := 4
def t : Nat := 1
def f : Nat := 1
def procs : List Nat := List.range n

inductive Loc where
  | V0 | V1 | S0 | S1 | D0 | D1 | U0 | U1 | BYZ
  deriving DecidableEq, Repr, Inhabited

structure St where
  nSnt0 : Nat
  nSnt1 : Nat
  nSnt0F : Nat
  nSnt1F : Nat
  nFaulty : Nat
  pc : List Loc
  nRcvd0 : List Nat
  nRcvd1 : List Nat

def zeros : List Nat := procs.map fun _ => 0

def spec : Search St where
  init := (procs.foldl (fun acc _ => acc.flatMap fun l => [Loc.V0 :: l, Loc.V1 :: l]) [[]]).map fun pc =>
    ⟨0, 0, 0, 0, 0, pc, zeros, zeros⟩
  actions :=
    [("Receive", fun s => procs.flatMap fun i =>
        (if s.nRcvd0[i]! < s.nSnt0 + s.nSnt0F then [{ s with nRcvd0 := s.nRcvd0.set i (s.nRcvd0[i]! + 1) }] else []) ++
        (if s.nRcvd1[i]! < s.nSnt1 + s.nSnt1F then [{ s with nRcvd1 := s.nRcvd1.set i (s.nRcvd1[i]! + 1) }] else [])),
     ("Propose", fun s => procs.filterMap fun i => match s.pc[i]! with
        | .V0 => some { s with pc := s.pc.set i .S0, nSnt0 := s.nSnt0 + 1 }
        | .V1 => some { s with pc := s.pc.set i .S1, nSnt1 := s.nSnt1 + 1 }
        | _ => none),
     ("Decide", fun s => procs.flatMap fun i =>
        let l := s.pc[i]!
        let r0 := s.nRcvd0[i]!
        let r1 := s.nRcvd1[i]!
        if (l = .S0 ∨ l = .S1) ∧ r0 + r1 ≥ n - t then
          (if r0 ≥ n - t then [{ s with pc := s.pc.set i .D0 }] else []) ++
          (if r1 ≥ n - t then [{ s with pc := s.pc.set i .D1 }] else []) ++
          (if r0 < n - t ∧ r1 < n - t ∧ l = .S0 then [{ s with pc := s.pc.set i .U0 }] else []) ++
          (if r0 < n - t ∧ r1 < n - t ∧ l = .S1 then [{ s with pc := s.pc.set i .U1 }] else [])
        else []),
     ("Faulty", fun s => procs.filterMap fun i =>
        let l := s.pc[i]!
        if s.nFaulty < f ∧ l ≠ .BYZ ∧ l ≠ .V1 then
          some { s with pc := s.pc.set i .BYZ, nFaulty := s.nFaulty + 1,
                        nSnt0F := if l = .V0 then s.nSnt0F + 1 else s.nSnt0F }
        else none),
     ("Stutter", fun s => [s])]
  key := fun s => s!"{s.nSnt0}|{s.nSnt1}|{s.nSnt0F}|{s.nSnt1F}|{s.nFaulty}|{repr s.pc}|{s.nRcvd0}|{s.nRcvd1}"

def typeOK (s : St) : Bool :=
  s.nSnt0 ≤ n && s.nSnt1 ≤ n && s.nSnt0F ≤ n && s.nSnt1F ≤ n && s.nFaulty ≤ f &&
    s.nRcvd0.all (· ≤ n) && s.nRcvd1.all (· ≤ n)

/-- Empty: the one model is too large for explore here (see the end of the file). -/
def models : List Model := []

end TlaExamples.Cf1sFolklore

-- not included: cf1s_folklore.cfg: 2,057,174 distinct states, which explore matches (TLC run here: 2,057,174, no error) but in about 3 minutes, over the size limit for the comparison
