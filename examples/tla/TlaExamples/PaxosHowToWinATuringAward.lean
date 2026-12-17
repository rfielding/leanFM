import TlaExamples.Model

/-! Transliterated from specifications/PaxosHowToWinATuringAward of github.com/tlaplus/Examples
(MIT licence): Consensus.tla as MCConsensus.tla instantiates it (Value = {a, b, c}), Voting.tla as
MCVoting.tla does (Acceptor = {a1, a2, a3}, Value = {v1, v2}, the majority quorums, Ballot = 0..2),
and Paxos.tla as MCPaxos.tla does (the same acceptors, values and quorums, Ballot = 0..MaxBallot).
Acceptors and values are numbered from 0. -/

namespace TlaExamples.PaxosHowToWinATuringAward
open LeanFM.Inductive

/-! ## Consensus -/

def consensus (nValues : Nat) : Search (List Nat) where
  init := [[]]
  actions := [("Next", fun chosen => if chosen.isEmpty then (List.range nValues).map ([·]) else [])]
  key := fun chosen => s!"{chosen}"

def consensusInv (nValues : Nat) (chosen : List Nat) : Bool :=
  chosen.all (· < nValues) && chosen.length ≤ 1

/-! ## Shared constants -/

def acceptors : List Nat := [0, 1, 2]
def quorums : List (List Nat) := [[0, 1], [0, 2], [1, 2]]
def values : List Nat := [0, 1]

/-- `Voting!ShowsSafeAt(Q, b, v)` for any `votedFor a b v` and `maxBal`. -/
def showsSafeAt (votedFor : Nat → Int → Nat → Bool) (maxBal : Nat → Int) (Q : List Nat) (b : Int)
    (v : Nat) : Bool :=
  Q.all (fun a => maxBal a ≥ b) &&
  ((List.range (b + 1).toNat).map fun (k : Nat) => Int.ofNat k - 1).any fun c =>
    (c = -1 || Q.any fun a => votedFor a c v) &&
    ((List.range (b - c - 1).toNat).map fun (k : Nat) => c + 1 + Int.ofNat k).all fun d =>
      Q.all fun a => values.all fun w => !votedFor a d w

/-! ## Voting: `votes[a]` is a list of (ballot, value) pairs kept sorted -/

structure VSt where
  votes : List (List (Nat × Nat))
  maxBal : List Int

def VSt.votedFor (s : VSt) (a : Nat) (b : Int) (v : Nat) : Bool :=
  b ≥ 0 && (b.toNat, v) ∈ s.votes[a]!

def insertSorted (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x = y then y :: ys
    else if x.1 < y.1 || (x.1 = y.1 && x.2 < y.2) then x :: y :: ys else y :: insertSorted x ys

def voting (maxBallot : Nat) : Search VSt where
  init := [⟨acceptors.map fun _ => [], acceptors.map fun _ => -1⟩]
  actions :=
    let ballots := List.range (maxBallot + 1)
    [("IncreaseMaxBal", fun s => acceptors.flatMap fun a => ballots.filterMap fun (b : Nat) =>
        if Int.ofNat b > s.maxBal[a]! then some { s with maxBal := s.maxBal.set a (Int.ofNat b) } else none),
     ("VoteFor", fun s => acceptors.flatMap fun a => ballots.flatMap fun (b : Nat) => values.filterMap fun (v : Nat) =>
        if s.maxBal[a]! ≤ Int.ofNat b && s.votes[a]!.all (fun vt => vt.1 ≠ b) &&
           (acceptors.all fun c => c = a || s.votes[c]!.all fun vt => vt.1 ≠ b || vt.2 = v) &&
           quorums.any (fun Q => showsSafeAt s.votedFor (s.maxBal[·]!) Q (Int.ofNat b) v) then
          some ⟨s.votes.set a (insertSorted (b, v) s.votes[a]!), s.maxBal.set a (Int.ofNat b)⟩
        else none)]
  key := fun s => s!"{s.votes}{s.maxBal}"

def votingInv (maxBallot : Nat) (s : VSt) : Bool :=
  let ballots := List.range (maxBallot + 1)
  let safeAt := fun (b : Nat) (v : Nat) => (List.range b).all fun c =>
    quorums.any fun Q => Q.all fun a =>
      s.votedFor a c v || (s.maxBal[a]! > c && values.all fun w => !s.votedFor a c w)
  let typeOK := s.votes.all (·.all fun (b, v) => b ≤ maxBallot && v ∈ values) &&
    s.maxBal.all fun m => -1 ≤ m && m ≤ maxBallot
  let votesSafe := acceptors.all fun a => ballots.all fun b => values.all fun v =>
    !s.votedFor a b v || safeAt b v
  let oneValue := acceptors.all fun a1 => acceptors.all fun a2 => ballots.all fun b =>
    values.all fun v1 => values.all fun v2 => !(s.votedFor a1 b v1 && s.votedFor a2 b v2) || v1 = v2
  typeOK && votesSafe && oneValue

/-! ## Paxos -/

inductive Msg where
  | m1a (bal : Nat)
  | m1b (acc bal : Nat) (mbal : Int) (mval : Option Nat)
  | m2a (bal val : Nat)
  | m2b (acc bal val : Nat)
  deriving DecidableEq, Repr

def Msg.render : Msg → String
  | .m1a b => s!"1a{b}"
  | .m1b a b mb mv => s!"1b{a},{b},{mb},{mv}"
  | .m2a b v => s!"2a{b},{v}"
  | .m2b a b v => s!"2b{a},{b},{v}"

structure PSt where
  maxBal : List Int
  maxVBal : List Int
  maxVal : List (Option Nat)
  /-- A set: sent at most once each; `key` sorts the renderings. -/
  msgs : List Msg

def PSt.send (s : PSt) (m : Msg) : PSt := if m ∈ s.msgs then s else { s with msgs := m :: s.msgs }

def paxos (maxBallot : Nat) : Search PSt where
  init := [⟨acceptors.map fun _ => -1, acceptors.map fun _ => -1, acceptors.map fun _ => none, []⟩]
  actions :=
    let ballots := List.range (maxBallot + 1)
    [("Phase1a", fun s => ballots.map fun b => s.send (.m1a b)),
     ("Phase2a", fun s => ballots.flatMap fun b => values.filterMap fun v =>
        let no2a := s.msgs.all fun | .m2a b' _ => b' ≠ b | _ => true
        let ok := quorums.any fun Q =>
          let q1b := s.msgs.filterMap fun
            | .m1b a b' mb mv => if a ∈ Q && b' = b then some (a, mb, mv) else none
            | _ => none
          let q1bv := q1b.filter fun (_, mb, _) => mb ≥ 0
          (Q.all fun a => q1b.any (·.1 = a)) &&
          (q1bv.isEmpty || q1bv.any fun (_, mb, mv) => mv = some v && q1bv.all fun (_, mb', _) => mb ≥ mb')
        if no2a && ok then some (s.send (.m2a b v)) else none),
     ("Phase1b", fun s => acceptors.flatMap fun a => s.msgs.filterMap fun
        | .m1a b => if (b : Int) > s.maxBal[a]! then
            some ({ s with maxBal := s.maxBal.set a b }.send (.m1b a b s.maxVBal[a]! s.maxVal[a]!))
          else none
        | _ => none),
     ("Phase2b", fun s => acceptors.flatMap fun a => s.msgs.filterMap fun
        | .m2a b v => if (b : Int) ≥ s.maxBal[a]! then
            some ({ s with maxBal := s.maxBal.set a b, maxVBal := s.maxVBal.set a b,
                           maxVal := s.maxVal.set a (some v) }.send (.m2b a b v))
          else none
        | _ => none)]
  key := fun s =>
    let ms := (s.msgs.map Msg.render).toArray.qsort (· < ·)
    s!"{s.maxBal}{s.maxVBal}{s.maxVal}{ms}"

def PSt.votedFor (s : PSt) (a : Nat) (b : Int) (v : Nat) : Bool :=
  s.msgs.any fun | .m2b a' b' v' => a' = a && (b' : Int) = b && v' = v | _ => false

def paxosInv (maxBallot : Nat) (s : PSt) : Bool :=
  let ballot := fun (b : Int) => -1 ≤ b && b ≤ maxBallot
  let typeOK := s.maxBal.all ballot && s.maxVBal.all ballot &&
    s.maxVal.all (fun | none => true | some v => v ∈ values) &&
    s.msgs.all fun
      | .m1a b => b ≤ maxBallot
      | .m1b a b mb mv => a ∈ acceptors && b ≤ maxBallot && ballot mb &&
          (match mv with | none => true | some v => v ∈ values)
      | .m2a b v => b ≤ maxBallot && v ∈ values
      | .m2b a b v => a ∈ acceptors && b ≤ maxBallot && v ∈ values
  typeOK &&
  (acceptors.all fun a => s.maxBal[a]! ≥ s.maxVBal[a]!) &&
  (acceptors.all fun a =>
    if s.maxVBal[a]! = -1 then s.maxVal[a]! = none
    else match s.maxVal[a]! with
      | some v => s.votedFor a s.maxVBal[a]! v
      | none => false) &&
  s.msgs.all fun
    | .m1b a b mb mv => s.maxBal[a]! ≥ b &&
        (!(mb ≥ 0) || match mv with | some v => s.votedFor a mb v | none => false)
    | .m2a b v => quorums.any (fun Q => showsSafeAt s.votedFor (s.maxBal[·]!) Q b v) &&
        s.msgs.all fun | .m2a b' v' => b' ≠ b || v' = v | _ => true
    | .m2b a b v => s.maxVBal[a]! ≥ b && .m2a b v ∈ s.msgs
    | _ => true

def models : List Model :=
  [Model.ofSearch "PaxosHowToWinATuringAward" "MCConsensus.tla" "MCConsensus.cfg" (consensus 3)
    [("Inv", consensusInv 3)] (deadlock := false) (manifest := some 4),
   Model.ofSearch "PaxosHowToWinATuringAward" "MCPaxos.tla" "MCPaxosTiny.cfg" (paxos 1)
    [("Inv", paxosInv 1)] (manifest := some 3921)
    (note := "PROPERTY V!Spec (refinement of Voting) is temporal and not checked by explore."),
   Model.ofSearch "PaxosHowToWinATuringAward" "MCPaxos.tla" "MCPaxosSmall.cfg" (tlc := some 185369) (paxos 2)
    [("Inv", paxosInv 2)]
    (note := "PROPERTY V!Spec (refinement of Voting) is temporal and not checked by explore."),
   Model.ofSearch "PaxosHowToWinATuringAward" "MCVoting.tla" "MCVoting.cfg" (voting 2)
    [("Inv", votingInv 2)] (deadlock := false) (manifest := some 6752)
    (note := "PROPERTY C!Spec (refinement of Consensus) is temporal and not checked by explore.")]

end TlaExamples.PaxosHowToWinATuringAward
