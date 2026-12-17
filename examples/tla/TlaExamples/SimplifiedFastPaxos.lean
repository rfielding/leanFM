import TlaExamples.Model

/-! Transliterated from specifications/SimplifiedFastPaxos of github.com/tlaplus/Examples (MIT
licence): Paxos.tla with Paxos.cfg (four replicas, three values, Ballots = {0, 1, 2}, the quorums
of three) and FastPaxos.tla with FastPaxos.cfg (Ballots = 0..4, FastBallots = {1, 3}, the same
quorums as classic and fast quorums). Replicas are 0..3; values are 0..2, none is 3 and any is 4.
Messages are kept as a list without repeats; `key` renders their sorted set. -/

namespace TlaExamples.SimplifiedFastPaxos
open LeanFM.Inductive

def noneV := 3
def anyV := 4
def replicas : List Nat := [0, 1, 2, 3]
def values : List Nat := [0, 1, 2]
def quorums : List (List Nat) := [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]

inductive Msg where
  | p1a (ballot : Nat)
  | p1b (ballot acceptor maxVBallot maxValue : Nat)
  | p2a (ballot value : Nat)
  | p2b (ballot acceptor value : Nat)
  deriving DecidableEq

def Msg.render : Msg → String
  | .p1a b => s!"1a{b}"
  | .p1b b a vb v => s!"1b{b}.{a}.{vb}.{v}"
  | .p2a b v => s!"2a{b}.{v}"
  | .p2b b a v => s!"2b{b}.{a}.{v}"

structure St where
  messages : List Msg
  decision : Nat
  maxBallot : List Nat
  maxVBallot : List Nat
  maxValue : List Nat
  /-- FastPaxos.tla's cValue; noneV throughout Paxos.tla. -/
  cValue : Nat := noneV

def send (s : St) (m : Msg) : List Msg := if m ∈ s.messages then s.messages else m :: s.messages

def p1b (s : St) : List (Nat × Nat × Nat × Nat) :=
  s.messages.filterMap fun | .p1b b a vb v => some (b, a, vb, v) | _ => Option.none
def p2a (s : St) : List (Nat × Nat) :=
  s.messages.filterMap fun | .p2a b v => some (b, v) | _ => Option.none
def p2b (s : St) : List (Nat × Nat × Nat) :=
  s.messages.filterMap fun | .p2b b a v => some (b, a, v) | _ => Option.none

/-- The P2b messages of ballot b from q, when every acceptor of q sent one. -/
def p2bQuorum (s : St) (b : Nat) (q : List Nat) : Option (List (Nat × Nat × Nat)) :=
  let M := (p2b s).filter fun (b', a, _) => b' = b ∧ a ∈ q
  if q.all fun a => M.any (·.2.1 = a) then some M else Option.none

def init : St := ⟨[], noneV, replicas.map fun _ => 0, replicas.map fun _ => 0, replicas.map fun _ => noneV, noneV⟩

/-! ### Paxos.tla -/

def paxosPrepare (ballots : List Nat) (s : St) : List St :=
  (ballots.filter (· ≠ 0)).map fun b => { s with messages := send s (.p1a b) }

def paxosPromise (s : St) : List St :=
  replicas.flatMap fun a => s.messages.filterMap fun
    | .p1a b => if s.maxBallot[a]! < b then
        some { s with maxBallot := s.maxBallot.set a b,
                      messages := send s (.p1b b a s.maxVBallot[a]! s.maxValue[a]!) }
      else Option.none
    | _ => Option.none

/-- ForcedValue(M): the value of a message of M with the greatest maxVBallot (the first such). -/
def forcedValue (M : List (Nat × Nat × Nat × Nat)) : Option Nat :=
  (M.foldl (fun (best : Option (Nat × Nat)) (m : Nat × Nat × Nat × Nat) =>
    match best with
    | some (bb, _) => if m.2.2.1 > bb then some (m.2.2.1, m.2.2.2) else best
    | Option.none => some (m.2.2.1, m.2.2.2)) Option.none).map (·.2)

def paxosAccept (ballots : List Nat) (s : St) : List St :=
  ballots.flatMap fun b => quorums.flatMap fun q => values.filterMap fun v =>
    let M := (p1b s).filter fun (b', a, _, _) => b' = b ∧ a ∈ q
    if (p2a s).all (·.1 ≠ b) && (q.all fun a => M.any (·.2.1 = a)) &&
        (M.all (·.2.2.2 = noneV) || forcedValue M = some v) then
      some { s with messages := send s (.p2a b v) }
    else Option.none

def paxosAccepted (s : St) : List St :=
  replicas.flatMap fun a => (p2a s).filterMap fun (b, v) =>
    if v ∈ values ∧ s.maxBallot[a]! ≤ b then
      some { s with maxBallot := s.maxBallot.set a b, maxVBallot := s.maxVBallot.set a b,
                    maxValue := s.maxValue.set a v, messages := send s (.p2b b a v) }
    else Option.none

def paxosDecide (ballots : List Nat) (s : St) : List St :=
  ballots.flatMap fun b => quorums.flatMap fun q =>
    match p2bQuorum s b q with
    | some M => M.map fun (_, _, v) => { s with decision := v }
    | Option.none => []

def sortStr (l : List String) : List String := (l.toArray.qsort (· < ·)).toList

/-- The state under the value permutation `vp`, with the replicas forgotten: each replica's
signature (its maxBallot, maxVBallot, maxValue and the messages it sent, rendered without the
acceptor) in sorted order. Replicas appear nowhere else, so this is the state up to every
permutation of Replicas. -/
def renderUpToReplicas (vp : List Nat) (s : St) : String :=
  let pv (v : Nat) := if v < 3 then vp[v]! else v
  let signature (a : Nat) : String :=
    let own := s.messages.filterMap fun
      | .p1b b a' vb v => if a' = a then some s!"1b{b}.{vb}.{pv v}" else Option.none
      | .p2b b a' v => if a' = a then some s!"2b{b}.{pv v}" else Option.none
      | _ => Option.none
    s!"{s.maxBallot[a]!}.{s.maxVBallot[a]!}.{pv s.maxValue[a]!}{sortStr own}"
  let shared := s.messages.filterMap fun
    | .p1a b => some s!"1a{b}"
    | .p2a b v => some s!"2a{b}.{pv v}"
    | _ => Option.none
  s!"{sortStr (replicas.map signature)}|{sortStr shared}|{pv s.decision}|{pv s.cValue}"

def permutations (l : List Nat) : List (List Nat) := go l.length l where
  go : Nat → List Nat → List (List Nat)
    | 0, _ => [[]]
    | n + 1, l => l.flatMap fun x => (go n (l.erase x)).map (x :: ·)

/-- SYMMETRY PaxosSymmetry == Permutations(Values) ∪ Permutations(Replicas): the least rendering
over the group they generate (every permutation of Values with every permutation of Replicas). -/
def symmetric (s : St) : String :=
  ((permutations values).map fun vp => renderUpToReplicas vp s).foldl
    (fun a b => if b < a then b else a) (renderUpToReplicas values s)

def paxos : Search St where
  init := [init]
  actions :=
    [("PaxosPrepare", paxosPrepare [0, 1, 2]), ("PaxosPromise", paxosPromise),
     ("PaxosAccept", paxosAccept [0, 1, 2]), ("PaxosAccepted", paxosAccepted),
     ("PaxosDecide", paxosDecide [0, 1, 2])]
  key := symmetric

def typeOK (ballots : List Nat) (s : St) : Bool :=
  s.decision ≤ noneV && s.maxBallot.all (· ∈ ballots) && s.maxVBallot.all (· ∈ ballots) &&
  s.maxValue.all (· ≤ noneV) && s.cValue ≤ noneV

def paxosNontriviality (s : St) : Bool :=
  (s.decision = noneV || (p2a s).any (·.2 = s.decision)) &&
  (p1b s).all fun (_, _, vb, v) => (v ∈ values || vb = 0) && (v = noneV || 0 < vb)

/-! ### FastPaxos.tla -/

def fastBallots : List Nat := [1, 3]
def classicBallots : List Nat := [0, 2, 4]

def fastAny (s : St) : List St := fastBallots.map fun f => { s with messages := send s (.p2a f anyV) }

def fastPropose (s : St) : List St :=
  replicas.flatMap fun a => (p2a s).flatMap fun (b, mv) => values.filterMap fun v =>
    if mv = anyV ∧ s.maxBallot[a]! ≤ b ∧ (s.maxValue[a]! = noneV ∨ s.maxValue[a]! = v) ∧
        (p2b s).all (fun (b', a', _) => ¬(b' = b ∧ a' = a)) then
      some { s with maxBallot := s.maxBallot.set a b, maxVBallot := s.maxVBallot.set a b,
                    maxValue := s.maxValue.set a v, messages := send s (.p2b b a v) }
    else Option.none

def valuesOf (M : List (Nat × Nat × Nat)) : List Nat := values.filter fun w => M.any (·.2.2 = w)

def fastDecide (s : St) : List St :=
  fastBallots.flatMap fun b => quorums.flatMap fun q =>
    match p2bQuorum s b q with
    | some M => if (valuesOf M).length = 1 then M.map fun (_, _, v) => { s with decision := v } else []
    | Option.none => []

def isMajorityValue (M : List (Nat × Nat × Nat)) (v : Nat) : Bool :=
  M.length / 2 < (M.filter (·.2.2 = v)).length

def classicAccept (s : St) : List St :=
  classicBallots.flatMap fun b => fastBallots.flatMap fun f => quorums.flatMap fun q => values.filterMap fun v =>
    if f < b ∧ (s.cValue = noneV ∨ s.cValue = v) ∧ (p2a s).all (·.1 ≠ b) then
      match p2bQuorum s f q with
      | some M =>
        let V := valuesOf M
        if 1 < V.length ∧ (if V.any (isMajorityValue M) then isMajorityValue M v else v ∈ V) then
          some { s with cValue := v, messages := send s (.p2a b v) }
        else Option.none
      | Option.none => Option.none
    else Option.none

def fastPaxos : Search St where
  init := [init]
  actions :=
    [("FastAny", fastAny), ("FastPropose", fastPropose), ("FastDecide", fastDecide),
     ("ClassicAccept", classicAccept), ("ClassicAccepted", paxosAccepted),
     ("ClassicDecide", paxosDecide classicBallots)]
  key := symmetric

def fastNontriviality (s : St) : Bool :=
  s.decision = noneV || (p2b s).any fun (b, _, v) => v = s.decision ∧ b ∈ fastBallots

def models : List Model :=
  [Model.ofSearch "SimplifiedFastPaxos" "Paxos.tla" "Paxos.cfg" paxos
    [("PaxosTypeOK", typeOK [0, 1, 2]), ("PaxosNontriviality", paxosNontriviality)] (manifest := some 1207)
    (note := "SYMMETRY PaxosSymmetry: key is the least rendering over the group its permutations generate (Values × Replicas). PROPERTY PaxosConsistency is not checked."),
   Model.ofSearch "SimplifiedFastPaxos" "FastPaxos.tla" "FastPaxos.cfg" (slow := true) fastPaxos
    [("FastTypeOK", typeOK [0, 1, 2, 3, 4]), ("FastNontriviality", fastNontriviality)] (manifest := some 25617)
    (note := "SYMMETRY PaxosSymmetry: key is the least rendering over the group its permutations generate (Values × Replicas). PROPERTY PaxosConsistency is not checked.")]

end TlaExamples.SimplifiedFastPaxos
