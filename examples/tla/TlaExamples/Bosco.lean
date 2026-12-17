import TlaExamples.Model

/-! Transliterated from specifications/bosco of github.com/tlaplus/Examples (MIT licence): bosco.tla,
BOSCO one-step Byzantine consensus (Konnov, Tran, Widder) with N = 4, T = 1, F = 1. Processes are
numbered from 0 (the correct ones 0..N-F-1, the faulty ones after); a message <<p, m>> is
`2 * p + (0 for "ECHO0", 1 for "ECHO1")`, and a set of messages is a bit mask. -/

namespace TlaExamples.Bosco
open LeanFM.Inductive

structure St where
  pc : List String
  rcvd : List Nat
  sent : Nat

/-- Every function from `n` points into `vs`. -/
def funs (vs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (funs vs n).flatMap fun f => vs.map fun v => f ++ [v]

/-- The submasks of `m` that contain `lo`. -/
def between (lo m : Nat) : List Nat :=
  (List.range (m + 1)).filter fun r => r &&& m == r && lo &&& r == lo

structure Params where
  n : Nat
  t : Nat
  f : Nat

def Params.corr (p : Params) : List Nat := List.range (p.n - p.f)
def Params.faultyMsgs (p : Params) : Nat :=
  ((List.range p.n).filter (· ≥ p.n - p.f)).foldl (fun acc q => acc ||| (3 <<< (2 * q))) 0
def Params.more3 (p : Params) : Nat := (p.n + 3 * p.t) / 2 + 1
def Params.moreMinus (p : Params) : Nat := (p.n - p.t) / 2 + 1

def count0 (p : Params) (r : Nat) : Nat := (List.range p.n).countP fun q => r.testBit (2 * q)
def count1 (p : Params) (r : Nat) : Nat := (List.range p.n).countP fun q => r.testBit (2 * q + 1)
def count01 (p : Params) (r : Nat) : Nat :=
  (List.range p.n).countP fun q => r.testBit (2 * q) || r.testBit (2 * q + 1)

def step (p : Params) (s : St) (self : Nat) : List St :=
  (between s.rcvd[self]! (s.sent ||| p.faultyMsgs)).flatMap fun r =>
    let rcvd' := s.rcvd.set self r
    let pcs := s.pc[self]!
    let r0 := count0 p r
    let r1 := count1 p r
    let enough := count01 p r ≥ p.n - p.t
    let sentIn := pcs = "S0" ∨ pcs = "S1"
    let small := r0 < p.more3 ∧ r1 < p.more3
    let go (v : String) (sent' : Nat) : St := ⟨s.pc.set self v, rcvd', sent'⟩
    (if pcs = "V0" then [go "S0" (s.sent ||| (1 <<< (2 * self)))] else []) ++
    (if pcs = "V1" then [go "S1" (s.sent ||| (1 <<< (2 * self + 1)))] else []) ++
    (if sentIn ∧ enough ∧ r0 ≥ p.more3 then [go "D0" s.sent] else []) ++
    (if sentIn ∧ enough ∧ r1 ≥ p.more3 then [go "D1" s.sent] else []) ++
    (if sentIn ∧ enough ∧ r0 ≥ p.moreMinus ∧ r1 < p.moreMinus ∧ small then [go "U0" s.sent] else []) ++
    (if sentIn ∧ enough ∧ r1 ≥ p.moreMinus ∧ r0 < p.moreMinus ∧ small then [go "U1" s.sent] else []) ++
    (if sentIn ∧ enough ∧ r0 ≥ p.moreMinus ∧ r1 ≥ p.moreMinus ∧ small then
      [go (if pcs = "S0" then "U0" else "U1") s.sent] else []) ++
    [⟨s.pc, rcvd', s.sent⟩]

def spec (p : Params) : Search St where
  init := (funs ["V0", "V1"] p.corr.length).map fun pc => ⟨pc, p.corr.map fun _ => 0, 0⟩
  actions := [("Step", fun s => p.corr.flatMap (step p s))]
  key := fun s => s!"{s.pc}|{s.rcvd}|{s.sent}"

def lemma (s : St) (d other : String) : Bool := !(s.pc.any (· = d)) || s.pc.all (· ≠ other)

def invariants (p : Params) : List (String × (St → Bool)) :=
  [("TypeOK", fun s => s.sent < 4 ^ p.n &&
      s.pc.all (· ∈ ["V0", "V1", "S0", "S1", "D0", "D1", "U0", "U1"]) && s.rcvd.all (· < 4 ^ p.n)),
   ("Lemma3_0", fun s => lemma s "D0" "D1"), ("Lemma3_1", fun s => lemma s "D1" "D0"),
   ("Lemma4_0", fun s => lemma s "D0" "U1"), ("Lemma4_1", fun s => lemma s "D1" "U0")]

def params : Params := ⟨4, 1, 1⟩

/-- bosco.cfg is too large to include (see the end of the file); `spec ⟨3, 0, 0⟩` reaches 7568 states with
no violation, as TLC does on bosco.tla with N = 3, T = 0, F = 0. -/
def models : List Model := []

end TlaExamples.Bosco

-- not included: bosco.cfg: 1072452 distinct states (TLC run here, no error), too large for interpreted explore
