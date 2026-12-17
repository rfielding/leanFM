import TlaExamples.Model

/-! Transliterated from specifications/bcastByz of github.com/tlaplus/Examples (MIT licence):
bcastByz.tla, Byzantine reliable broadcast, with bcastByz.cfg (N = 4, T = 1, F = 1, Spec) and
bcastByzNoBcast.cfg (N = 10, T = 3, F = 2, SpecNoBcast). A set of processes, and a set of ECHO
messages ⟨p, "ECHO"⟩, is a bit mask with bit p - 1 for process p; pc is 0 (V0), 1 (V1), 2 (SE),
3 (AC). -/

namespace TlaExamples.BcastByz
open LeanFM.Inductive

structure St where
  corr : Nat
  faulty : Nat
  pc : List Nat
  rcvd : List Nat
  sent : Nat

def card (x : Nat) : Nat := (List.range 16).countP fun i => x.testBit i

def bit (p : Nat) : Nat := 2 ^ (p - 1)

def subsets (mask : Nat) (n : Nat) : List Nat := (List.range (2 ^ n)).filter fun x => x &&& mask = x

def step (N T : Nat) (self : Nat) (s : St) : List St :=
  if s.corr &&& bit self = 0 then [] else
  let pc := s.pc[self - 1]!
  (subsets (s.sent ||| s.faulty) N).flatMap fun new =>
    let r := s.rcvd[self - 1]! ||| new
    let rcvd := s.rcvd.set (self - 1) r
    let c := card r
    let sent := s.sent ||| bit self
    (if pc = 1 then [{ s with rcvd, pc := s.pc.set (self - 1) 2, sent }] else []) ++
    (if pc ≤ 1 ∧ c ≥ N - 2 * T ∧ c < N - T then [{ s with rcvd, pc := s.pc.set (self - 1) 2, sent }] else []) ++
    (if pc ≤ 1 ∧ c ≥ N - T then [{ s with rcvd, pc := s.pc.set (self - 1) 3, sent }] else []) ++
    (if pc = 2 ∧ c ≥ N - T then [{ s with rcvd, pc := s.pc.set (self - 1) 3 }] else [])

def pcs : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (pcs k).flatMap fun l => [0, 1].map (· :: l)

/-- `noBcast` is InitNoBcast: every process starts in V0. -/
def spec (N T F : Nat) (noBcast : Bool) : Search St where
  init := (subsets (2 ^ N - 1) N).filter (card · = N - F) |>.flatMap fun corr =>
    ((if noBcast then [List.replicate N 0] else pcs N).map fun pc =>
      ⟨corr, (2 ^ N - 1) ^^^ corr, pc, List.replicate N 0, 0⟩)
  actions := (List.range' 1 N).map (fun p => (s!"Step({p})", step N T p)) ++ [("Stutter", fun s => [s])]
  key := fun s => s!"{s.corr},{s.faulty},{s.pc},{s.rcvd},{s.sent}"

def typeOK (N : Nat) (s : St) : Bool :=
  s.pc.all (· ≤ 3) && s.corr < 2 ^ N && s.faulty < 2 ^ N && s.sent < 2 ^ N &&
  s.rcvd.all fun r => r &&& (s.sent ||| s.faulty) = r

def fcConstraints (N T : Nat) (s : St) : Bool :=
  s.corr ||| s.faulty = 2 ^ N - 1 && s.faulty = (2 ^ N - 1) ^^^ s.corr && card s.corr ≥ N - T && card s.faulty ≤ T

def unforg (N : Nat) (s : St) : Bool :=
  (List.range' 1 N).all fun i => s.corr &&& bit i = 0 || s.pc[i - 1]! ≠ 3

def models : List Model :=
  [Model.ofSearch "bcastByz" "bcastByz.tla" "bcastByz.cfg" (spec 4 1 1 false)
    [("TypeOK", typeOK 4), ("FCConstraints", fcConstraints 4 1)] (manifest := some 14424)
    (note := "PROPERTIES CorrLtl, RelayLtl and UnforgLtl are not checked."),
   Model.ofSearch "bcastByz" "bcastByz.tla" "bcastByzNoBcast.cfg" (spec 10 3 2 true)
    [("TypeOK", typeOK 10), ("FCConstraints", fcConstraints 10 3), ("Unforg", unforg 10)]
    (manifest := some 45) (note := "PROPERTIES CorrLtl and RelayLtl are not checked.")]

end TlaExamples.BcastByz
