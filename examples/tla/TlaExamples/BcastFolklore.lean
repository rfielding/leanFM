import TlaExamples.Model

/-! Transliterated from specifications/bcastFolklore of github.com/tlaplus/Examples (MIT licence):
bcastFolklore.tla (reliable broadcast by message diffusion, crash faults). Processes 1 … N are
bits 0 … N-1; a set of processes, or of ECHO messages (one per sender), is a bit mask. -/

namespace TlaExamples.BcastFolklore
open LeanFM.Inductive

inductive Pc where
  | v0 | v1 | ac | cr
  deriving DecidableEq, Repr

structure St where
  corr : Nat
  nCrashed : Nat
  pc : List Pc
  rcvd : List Nat
  sent : Nat

def bit (i : Nat) : Nat := 2 ^ i
def has (m i : Nat) : Bool := m / bit i % 2 = 1
/-- `a ⊆ b` as masks. -/
def sub (a b : Nat) : Bool := a &&& b = a

/-- Every initial `pc`: each process at V0 or V1. -/
def pcs : Nat → List (List Pc)
  | 0 => [[]]
  | m + 1 => (pcs m).flatMap fun t => [.v0 :: t, .v1 :: t]

def spec (n f : Nat) : Search St :=
  let procs := List.range n
  let step (self : Nat) (s : St) : List St :=
    if !has s.corr self || s.pc.getD self .cr = .cr then [] else
    let p := s.pc.getD self .cr
    (List.range (2 ^ n)).flatMap fun msgs =>
      if sub msgs s.sent && sub (s.rcvd.getD self 0) msgs then
        let r : St := { s with rcvd := s.rcvd.set self msgs }
        let echo : St := { r with pc := r.pc.set self .ac, sent := r.sent ||| bit self }
        (if p = .v1 then [echo] else []) ++
        (if (p = .v0 || p = .v1) && msgs ≠ 0 then [echo] else []) ++
        (if s.nCrashed < f then
          [{ r with nCrashed := s.nCrashed + 1, pc := r.pc.set self .cr, corr := s.corr - bit self }] else []) ++
        [r]
      else []
  { init := (pcs n).map fun pc => ⟨2 ^ n - 1, 0, pc, List.replicate n 0, 0⟩
    actions := procs.map fun p => (s!"Step({p})", step p)
    key := fun s => s!"{s.corr}|{s.nCrashed}|{repr s.pc}|{s.rcvd}|{s.sent}" }

def invariants (n : Nat) : List (String × (St → Bool)) :=
  [("TypeOK", fun s => s.sent < 2 ^ n && s.pc.length = n && s.rcvd.all (· < 2 ^ n) &&
      s.nCrashed ≤ n && s.corr < 2 ^ n)]

def models : List Model :=
  [Model.ofSearch "bcastFolklore" "bcastFolklore.tla" "bcastFolklore.cfg" (tlc := some 501552) (spec 4 1) (invariants 4)
    (note := "PROPERTIES UnforgLtl CorrLtl RelayLtl ReliableChan (temporal) are not checked by explore; 501,552 states, about a minute")]

end TlaExamples.BcastFolklore
