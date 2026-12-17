import TlaExamples.Model

/-! Transliterated from specifications/Paxos of github.com/tlaplus/Examples (MIT licence):
Consensus.tla as MCConsensus.tla checks it (ISpec: every set of at most one value is initial),
Voting.tla as MCVoting.tla instantiates it (acceptors a1..a3, values v1, v2, quorums the pairs,
ballots 0..1), and Paxos.tla as MCPaxos.tla instantiates it (one acceptor, one value, ballots 0..1).
Acceptors and values are numbered from 0 here; `none` is Paxos's `None`. -/

namespace TlaExamples.Paxos
open LeanFM.Inductive

/-- Insert into a sorted list without duplicates. -/
def ins [Ord α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => match compare x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: ins x ys

instance : Ord (Nat × Nat) := lexOrd

def range (lo hi : Int) : List Int :=
  if lo > hi then [] else (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)

/-- Every way to insert `x` into `l`. -/
def insertions (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

/-- Every permutation of `l`. -/
def perms : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertions x)

/-- The least string of a list (the canonical rendering under a symmetry). -/
def least (l : List String) : String := l.foldl (fun a b => if b < a then b else a) (l.headD "")

/-! ## Consensus -/

def values3 : List Nat := [0, 1, 2]

def consensus : Search (List Nat) where
  init := [] :: values3.map ([·])
  actions := [("Next", fun s => if s.isEmpty then values3.map ([·]) else [])]
  key := fun s => s!"{s}"

/-! ## Voting -/

structure VSt where
  /-- `votes[a]`: the sorted ⟨ballot, value⟩ pairs acceptor `a` voted for. -/
  votes : List (List (Nat × Nat))
  maxBal : List Int

section Voting
variable (acceptors values : List Nat) (quorums : List (List Nat)) (ballots : List Nat)

def votedFor (s : VSt) (a b v : Nat) : Bool := (s.votes[a]!).contains (b, v)
def didNotVoteAt (s : VSt) (a b : Nat) : Bool := values.all fun v => !votedFor s a b v
def cannotVoteAt (s : VSt) (a b : Nat) : Bool := decide (s.maxBal[a]! > b) && didNotVoteAt values s a b
def noneOtherChoosableAt (s : VSt) (b v : Nat) : Bool :=
  quorums.any fun q => q.all fun a => votedFor s a b v || cannotVoteAt values s a b
def safeAt (s : VSt) (b v : Nat) : Bool :=
  (List.range b).all fun c => noneOtherChoosableAt values quorums s c v
def showsSafeAt (s : VSt) (q : List Nat) (b v : Nat) : Bool :=
  q.all (fun a => decide (s.maxBal[a]! ≥ b)) &&
  (range (-1) (b - 1)).any fun c =>
    (c == -1 || q.any fun a => votedFor s a c.toNat v) &&
    (range (c + 1) (b - 1)).all fun d => q.all fun a => didNotVoteAt values s a d.toNat

def votingTypeOK (s : VSt) : Bool :=
  acceptors.all fun a => decide (s.maxBal[a]! ≥ -1) && decide (s.maxBal[a]! ≤ (ballots.getLast? |>.getD 0)) &&
    (s.votes[a]!).all fun (b, v) => ballots.contains b && values.contains v
def votesSafe (s : VSt) : Bool :=
  acceptors.all fun a => ballots.all fun b => values.all fun v =>
    !votedFor s a b v || safeAt values quorums s b v
def oneValuePerBallot (s : VSt) : Bool :=
  acceptors.all fun a1 => acceptors.all fun a2 => ballots.all fun b => values.all fun v1 => values.all fun v2 =>
    !(votedFor s a1 b v1 && votedFor s a2 b v2) || v1 == v2
def votingInv (s : VSt) : Bool :=
  votingTypeOK acceptors values ballots s && votesSafe acceptors values quorums ballots s &&
    oneValuePerBallot acceptors values ballots s

def votingSpec (key : VSt → String) : Search VSt where
  init := [⟨acceptors.map fun _ => [], acceptors.map fun _ => -1⟩]
  actions :=
    [("IncreaseMaxBal", fun s => acceptors.flatMap fun (a : Nat) => ballots.filterMap fun (b : Nat) =>
        if (b : Int) > s.maxBal[a]! then some { s with maxBal := s.maxBal.set a (b : Int) } else none),
     ("VoteFor", fun s => acceptors.flatMap fun (a : Nat) => ballots.flatMap fun (b : Nat) => values.filterMap fun (v : Nat) =>
        if s.maxBal[a]! ≤ (b : Int) ∧ (s.votes[a]!).all (fun vt => vt.1 ≠ b) ∧
          (acceptors.all fun c => c == a || (s.votes[c]!).all fun vt => vt.1 ≠ b || vt.2 == v) ∧
          (quorums.any fun q => showsSafeAt values s q b v) then
          some ⟨s.votes.set a (ins (b, v) s.votes[a]!), s.maxBal.set a (b : Int)⟩ else none)]
  key := key

end Voting

def vRender (s : VSt) : String := s!"{s.votes}|{s.maxBal}"

/-- Rename acceptors by `p` (acceptor `a` becomes `p[a]`) and values by `r`. -/
def vPermute (p r : List Nat) (s : VSt) : VSt :=
  let inv := fun (i : Nat) => (p.idxOf i)
  { votes := (List.range p.length).map fun i =>
      (s.votes[inv i]!).foldl (fun acc (b, v) => ins (b, r[v]!) acc) []
    maxBal := (List.range p.length).map fun i => s.maxBal[inv i]! }

/-- MCSymmetry == Permutations(MCAcceptor) \cup Permutations(MCValue): the least rendering over the
group it generates, every acceptor permutation combined with every value permutation. -/
def vKey (s : VSt) : String :=
  least ((perms [0, 1, 2]).flatMap fun p => (perms [0, 1]).map fun r => vRender (vPermute p r s))

def mcVoting := votingSpec [0, 1, 2] [0, 1] [[0, 1], [0, 2], [1, 2]] [0, 1] vKey

/-! ## Paxos -/

inductive Msg where
  | m1a (bal : Nat)
  | m1b (acc bal : Nat) (mbal : Int) (mval : Option Nat)
  | m2a (bal val : Nat)
  | m2b (acc bal val : Nat)
  deriving DecidableEq, Repr, Ord

structure PSt where
  maxBal : List Int
  maxVBal : List Int
  maxVal : List (Option Nat)
  msgs : List Msg

section Paxos
variable (acceptors values : List Nat) (quorums : List (List Nat)) (ballots : List Nat)

def send (m : Msg) (s : PSt) : List Msg := ins m s.msgs

def pVotes (s : PSt) : List (List (Nat × Nat)) :=
  acceptors.map fun a => s.msgs.foldl (fun acc m => match m with
    | .m2b a' b v => if a' == a then ins (b, v) acc else acc
    | _ => acc) []

def pAsV (s : PSt) : VSt := ⟨pVotes acceptors s, s.maxBal⟩

def paxosSpec : Search PSt where
  init := [⟨acceptors.map fun _ => -1, acceptors.map fun _ => -1, acceptors.map fun _ => none, []⟩]
  actions :=
    [("Phase1a", fun s => ballots.map fun b => { s with msgs := send (.m1a b) s })
     ,("Phase2a", fun s => ballots.flatMap fun (b : Nat) => values.filterMap fun (v : Nat) =>
        let ok := !(s.msgs.any fun | .m2a b' _ => b' == b | _ => false) &&
          quorums.any fun q =>
            let q1b := s.msgs.filterMap fun | .m1b a b' mb mv => if q.contains a && b' == b then some (a, mb, mv) else none
                                            | _ => none
            let q1bv := q1b.filter fun (_, mb, _) => mb ≥ 0
            (q.all fun a => q1b.any fun (a', _, _) => a' == a) &&
            (q1bv.isEmpty || q1bv.any fun (_, mb, mv) => mv == some v && q1bv.all fun (_, mb', _) => mb ≥ mb')
        if ok then some { s with msgs := send (.m2a b v) s } else none)
     ,("Phase1b", fun s => acceptors.flatMap fun (a : Nat) => s.msgs.filterMap fun
        | .m1a b => if (b : Int) > s.maxBal[a]! then
            some { s with maxBal := s.maxBal.set a (b : Int),
                          msgs := send (.m1b a b s.maxVBal[a]! s.maxVal[a]!) s } else none
        | _ => none)
     ,("Phase2b", fun s => acceptors.flatMap fun (a : Nat) => s.msgs.filterMap fun
        | .m2a b v => if (b : Int) ≥ s.maxBal[a]! then
            some ⟨s.maxBal.set a (b : Int), s.maxVBal.set a (b : Int), s.maxVal.set a (some v), send (.m2b a b v) s⟩ else none
        | _ => none)]
  key := fun s => s!"{s.maxBal}|{s.maxVBal}|{s.maxVal}|{repr s.msgs}"

def inv1 (s : PSt) : Bool :=
  acceptors.all fun a => decide (s.maxBal[a]! ≥ -1) && decide (s.maxVBal[a]! ≥ -1) &&
    match s.maxVal[a]! with | none => true | some v => values.contains v

def inv2 (s : PSt) : Bool :=
  acceptors.all fun a =>
    if s.maxVBal[a]! = -1 then s.maxVal[a]! == none
    else match s.maxVal[a]! with
      | some v => ((pVotes acceptors s)[a]!).contains (s.maxVBal[a]!.toNat, v)
      | none => false

def inv3 (s : PSt) : Bool :=
  let vs := pAsV acceptors s
  s.msgs.all fun
    | .m1b a b mb mv => decide (s.maxBal[a]! ≥ b) &&
        (mb < 0 || match mv with | some v => votedFor vs a mb.toNat v | none => false)
    | .m2a b v => (quorums.any fun q => showsSafeAt values vs q b v) &&
        s.msgs.all fun | .m2a b' v' => b' != b || v' == v | _ => true
    | _ => true

def inv4 (s : PSt) : Bool := votingInv acceptors values quorums ballots (pAsV acceptors s)

end Paxos

def mcPaxos := paxosSpec [0] [0] [[0]] [0, 1]

def models : List Model :=
  [Model.ofSearch "Paxos" "MCConsensus.tla" "MCConsensus.cfg" consensus
      [("Inv", fun s => s.length ≤ 1 && s.all values3.contains)] (deadlock := false) (manifest := some 4),
   Model.ofSearch "Paxos" "MCVoting.tla" "MCVoting.cfg" mcVoting
      [("Inv", votingInv [0, 1, 2] [0, 1] [[0, 1], [0, 2], [1, 2]] [0, 1])] (deadlock := false) (manifest := some 77)
      (note := "SYMMETRY MCSymmetry as the least rendering over every acceptor permutation combined with every value permutation; PROPERTY ConsensusSpecBar (temporal) is not checked"),
   Model.ofSearch "Paxos" "MCPaxos.tla" "MCPaxos.cfg" mcPaxos
      [("Inv1", inv1 [0] [0]), ("Inv2", inv2 [0]), ("Inv3", inv3 [0] [0] [[0]]),
       ("Inv4", inv4 [0] [0] [[0]] [0, 1])] (manifest := some 25)
      (note := "SYMMETRY MCSymmetry is trivial (one acceptor, one value); PROPERTY VotingSpecBar (temporal) is not checked")]

end TlaExamples.Paxos
