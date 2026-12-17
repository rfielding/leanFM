import TlaExamples.Model

/-! Transliterated from specifications/c1cs of github.com/tlaplus/Examples (MIT licence):
c1cs.tla (consensus in one communication step, crash faults). Processes are 1 … N, the values
v1, v2 … are 0, 1 …, and CHOOSE among values takes the least (TLC's order of model values). A
message is coded as a number, `type * 1000 + value * 100 + sndr`, and a set of them is a sorted list. -/

namespace TlaExamples.C1cs
open LeanFM.Inductive

inductive Pc where
  | propose | decide | call | crash | done
  deriving DecidableEq, Repr

structure St where
  pc : List Pc
  v : List Nat
  dValue : List (Option Nat)
  bcastMsg : List Nat
  rcvdMsg : List (List Nat)

def proposed (v i : Nat) : Nat := v * 100 + i
def decision (v i : Nat) : Nat := 1000 + v * 100 + i
def isDecision (m : Nat) : Bool := m ≥ 1000
def value (m : Nat) : Nat := (m % 1000) / 100
def sndr (m : Nat) : Nat := m % 100

def ins (x : Nat) (l : List Nat) : List Nat := if l.contains x then l else (x :: l).mergeSort

structure Consts where
  n : Nat
  t : Nat
  f : Nat
  values : Nat

def Consts.procs (k : Consts) : List Nat := List.range' 1 k.n

/-- Every list of length n over xs. -/
def allV (xs : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => xs.flatMap fun x => (allV xs m).map (x :: ·)

def spec (k : Consts) : Search St :=
  let vals := List.range k.values
  let pcOf (s : St) (i : Nat) := s.pc.getD (i - 1) .crash
  let rcvd (s : St) (i : Nat) := s.rcvdMsg.getD (i - 1) []
  let crash (i : Nat) (s : St) : List St :=
    if ((k.procs.filter fun p => pcOf s p ≠ .crash).length < k.f) && pcOf s i ≠ .crash then
      [{ s with pc := s.pc.set (i - 1) .crash }] else []
  let receive (i : Nat) (s : St) : List St :=
    if pcOf s i ≠ .crash then
      -- \E sndr \in Proc, msg \in Msg: sndr is not used, so each successor comes N times
      k.procs.flatMap fun _ => (s.bcastMsg.filter fun m => !(rcvd s i).contains m).map fun m =>
        { s with rcvdMsg := s.rcvdMsg.set (i - 1) (ins m (rcvd s i)) }
    else []
  let propose (i : Nat) (s : St) : List St :=
    if pcOf s i = .propose then
      [{ s with pc := s.pc.set (i - 1) .decide, bcastMsg := ins (proposed (s.v.getD (i - 1) 0) i) s.bcastMsg }]
    else []
  let coreT1 (i : Nat) (s : St) : List St :=
    let props := (rcvd s i).filter (!isDecision ·)
    let cnt (tv : Nat) := (props.filter fun m => value m = tv).length
    if pcOf s i = .decide && props.length ≥ k.n - k.t then
      if vals.any (fun tv => props.all fun m => value m = tv) then
        let d := (vals.find? fun tv => cnt tv ≥ k.n - k.t).getD 0
        [{ s with dValue := s.dValue.set (i - 1) (some d), bcastMsg := ins (decision d i) s.bcastMsg,
                  pc := s.pc.set (i - 1) .done }]
      else
        let v := match vals.find? fun tv => cnt tv ≥ k.n - 2 * k.t with
          | some tv => s.v.set (i - 1) tv
          | none => s.v
        [{ s with v, pc := s.pc.set (i - 1) .call }]
    else []
  let t2 (i : Nat) (s : St) : List St :=
    if pcOf s i ≠ .done && pcOf s i ≠ .crash then
      ((rcvd s i).filter isDecision).map fun m =>
        { s with dValue := s.dValue.set (i - 1) (some (value m)),
                 bcastMsg := ins (decision (value m) i) s.bcastMsg, pc := s.pc.set (i - 1) .done }
    else []
  let doNothing (i : Nat) (s : St) : List St :=
    if pcOf s i = .call || pcOf s i = .done then [s] else []
  { init := (allV vals k.n).map fun v =>
      ⟨List.replicate k.n .propose, v, List.replicate k.n none, [], List.replicate k.n []⟩
    actions := k.procs.flatMap fun i =>
      [(s!"Crash({i})", crash i), (s!"Receive({i})", receive i), (s!"Propose({i})", propose i),
       (s!"Core_T1({i})", coreT1 i), (s!"T2({i})", t2 i), (s!"DoNothing({i})", doNothing i)]
    key := fun s => s!"{repr s.pc}|{s.v}|{s.dValue}|{s.bcastMsg}|{s.rcvdMsg}" }

def invariants (k : Consts) : List (String × (St → Bool)) :=
  let ps := k.procs
  let pcOf (s : St) (i : Nat) := s.pc.getD (i - 1) .crash
  let dv (s : St) (i : Nat) := s.dValue.getD (i - 1) none
  let vOf (s : St) (i : Nat) := s.v.getD (i - 1) 0
  let msgOk (m : Nat) := value m < k.values && 1 ≤ sndr m && sndr m ≤ k.n
  let weak (s : St) := ps.all fun i => ps.all fun j =>
    match dv s i, dv s j with
    | some a, some b => a = b
    | _, _ => true
  [("TypeOK", fun s => s.v.all (· < k.values) && s.bcastMsg.all msgOk && s.rcvdMsg.all (·.all msgOk) &&
      s.dValue.all fun d => d.all (· < k.values)),
   ("Validity", fun s => ps.all fun i => match dv s i with
      | some d => ps.any fun j => d = vOf s j
      | none => true),
   ("Agreement", fun s => weak s && ps.all fun i => pcOf s i ≠ .call || ps.all fun j =>
      pcOf s j ≠ .done || some (vOf s i) = dv s j),
   ("WeakAgreement", weak),
   ("IndStrengthens", fun s =>
      let b := s.bcastMsg
      (b.all fun m => !(!isDecision m && (pcOf s (sndr m) = .propose || pcOf s (sndr m) = .decide)) ||
          value m = vOf s (sndr m)) &&
      (b.all fun m1 => b.all fun m2 => !(sndr m1 = sndr m2 && isDecision m1 == isDecision m2) || value m1 = value m2) &&
      (b.all fun m1 => b.all fun m2 => !(isDecision m1 && isDecision m2) || value m1 = value m2) &&
      (b.all fun m1 => !isDecision m1 ||
          (b.filter fun m2 => !isDecision m2 && value m1 = value m2).length ≥ k.n - k.t) &&
      (ps.all fun i => pcOf s i ≠ .propose || b.all fun m => sndr m ≠ i) &&
      (ps.all fun i => (dv s i).isSome || b.all fun m => !isDecision m || sndr m ≠ i) &&
      (ps.all fun i => pcOf s i ≠ .done || (dv s i).isSome) &&
      (ps.all fun i => match dv s i with
        | some d => b.any fun m => sndr m = i && isDecision m && value m = d
        | none => true) &&
      (ps.all fun i => (dv s i).isNone || (pcOf s i ≠ .propose && pcOf s i ≠ .decide)) &&
      (ps.all fun i => !(pcOf s i = .propose || pcOf s i = .decide) || b.all fun _ => (dv s i).isNone) &&
      (ps.all fun i => (s.rcvdMsg.getD (i - 1) []).all b.contains))]

/-- The config's model, `Model.ofSearch "c1cs" "c1cs.tla" "c1cs.cfg" (spec ⟨4, 1, 1, 2⟩) (invariants ⟨4, 1, 1, 2⟩)`,
is too large for explore (see the end of the file). -/
def models : List Model := []

end TlaExamples.C1cs

-- not included: c1cs.cfg: over 1,300,000 distinct states (TLC run here, stopped after two minutes), too large for explore
