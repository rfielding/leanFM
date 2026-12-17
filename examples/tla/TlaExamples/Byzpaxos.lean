import TlaExamples.Model

/-! Transliterated from specifications/byzpaxos of github.com/tlaplus/Examples (MIT licence):
Consensus.tla and VoteProof.tla (the voting algorithm, Ballot = {0, 1, 2} as its config sets it).
Values v1, v2 … are 0, 1 …; acceptors a1, a2, a3 are 0, 1, 2; a set is a sorted list. -/

namespace TlaExamples.Byzpaxos
open LeanFM.Inductive

/-! ## Consensus.tla -/

structure CSt where
  chosen : List Nat

def consensus (values : Nat) : Search CSt where
  init := [⟨[]⟩]
  actions := [("Next", fun s => if s.chosen.isEmpty then (List.range values).map fun v => ⟨[v]⟩ else [])]
  key := fun s => s!"{s.chosen}"

def consensusInvariants (values : Nat) : List (String × (CSt → Bool)) :=
  let typeOK (s : CSt) := s.chosen.all (· < values)
  [("TypeOK", typeOK), ("Inv", fun s => typeOK s && s.chosen.length ≤ 1)]

/-! ## VoteProof.tla -/

structure VSt where
  /-- `votes[a]`, a sorted list of (ballot, value). -/
  votes : List (List (Nat × Nat))
  maxBal : List Int

structure VConsts where
  values : Nat
  acceptors : Nat
  quorums : List (List Nat)
  ballots : Nat

def votedFor (s : VSt) (a b v : Nat) : Bool := (s.votes.getD a []).contains (b, v)

def didNotVoteIn (k : VConsts) (s : VSt) (a b : Nat) : Bool :=
  (List.range k.values).all fun v => !votedFor s a b v

/-- SafeAt(b, v), the recursive function SA unrolled from ballot 0 up. -/
def safeAt (k : VConsts) (s : VSt) (b v : Nat) : Bool := Id.run do
  let mut sa : Array Bool := #[]
  for bb in [0:b + 1] do
    let ok := bb = 0 || k.quorums.any fun q =>
      (q.all fun a => s.maxBal.getD a (-1) ≥ (bb : Int)) &&
      ((List.range (bb + 1)).any fun c1 =>
        -- c1 = c + 1 for c in -1 .. bb-1
        let cOk := c1 = 0 || (sa.getD (c1 - 1) false &&
          q.all fun a => (List.range k.values).all fun w => !votedFor s a (c1 - 1) w || w = v)
        cOk && (List.range' c1 (bb - c1)).all fun d => q.all fun a => didNotVoteIn k s a d)
    sa := sa.push ok
  return sa.getD b false

def ins (x : Nat × Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  if l.contains x then l else (x :: l).mergeSort fun a b => a.1 < b.1 || (a.1 = b.1 && a.2 ≤ b.2)

def voting (k : VConsts) : Search VSt :=
  let accs := List.range k.acceptors
  let acceptor (self : Nat) (s : VSt) : List VSt :=
    (List.range k.ballots).flatMap fun (b : Nat) =>
      let mb := s.maxBal.getD self (-1)
      let raise := if (b : Int) > mb then [{ s with maxBal := s.maxBal.set self b }] else []
      let vote := (List.range k.values).filterMap fun v =>
        if mb ≤ (b : Int) && didNotVoteIn k s self b &&
            ((accs.filter (· ≠ self)).all fun p => (List.range k.values).all fun w => !votedFor s p b w || w = v) &&
            safeAt k s b v then
          some { votes := s.votes.set self (ins (b, v) (s.votes.getD self [])), maxBal := s.maxBal.set self b }
        else none
      raise ++ vote
  { init := [⟨List.replicate k.acceptors [], List.replicate k.acceptors (-1)⟩]
    actions := accs.map fun a => (s!"acceptor({a})", acceptor a)
    key := fun s => s!"{s.votes}|{s.maxBal}" }

def votingInvariants (k : VConsts) : List (String × (VSt → Bool)) :=
  let accs := List.range k.acceptors
  let bals := List.range k.ballots
  let vals := List.range k.values
  [("TypeOK", fun s => s.votes.length = k.acceptors && s.maxBal.length = k.acceptors &&
      (s.votes.all (·.all fun (b, v) => b < k.ballots && v < k.values)) &&
      s.maxBal.all fun m => -1 ≤ m && m < k.ballots),
   ("VInv1", fun s => accs.all fun a => bals.all fun b => vals.all fun v => vals.all fun w =>
      !(votedFor s a b v && votedFor s a b w) || v = w),
   ("VInv2", fun s => accs.all fun a => bals.all fun b => vals.all fun v =>
      !votedFor s a b v || safeAt k s b v),
   ("VInv3", fun s => accs.all fun a1 => accs.all fun a2 => bals.all fun b => vals.all fun v1 => vals.all fun v2 =>
      !(votedFor s a1 b v1 && votedFor s a2 b v2) || v1 = v2),
   ("VInv4", fun s => accs.all fun a => bals.all fun b =>
      !(s.maxBal.getD a (-1) < b) || didNotVoteIn k s a b)]


/-! ## PConProof.tla -/

inductive Msg where
  | m1a (bal : Nat)
  | m1b (acc bal : Nat) (mbal : Int) (mval : Option Nat)
  | m1c (bal val : Nat)
  | m2a (bal val : Nat)
  | m2b (acc bal val : Nat)
  deriving DecidableEq, Repr

/-- A number for each message, to keep a set of them sorted. -/
def Msg.code : Msg → Nat
  | .m1a b => b
  | .m1b a b mb mv => 10000 + a * 1000 + b * 100 + (mb + 1).toNat * 10 + (mv.map (· + 1)).getD 0
  | .m1c b v => 20000 + b * 100 + v
  | .m2a b v => 30000 + b * 100 + v
  | .m2b a b v => 40000 + a * 1000 + b * 100 + v

def insMsgs (ms : List Msg) (l : List Msg) : List Msg :=
  ms.foldl (fun acc m => if acc.contains m then acc else (m :: acc).mergeSort fun x y => x.code ≤ y.code) l

structure PSt where
  maxBal : List Int
  maxVBal : List Int
  maxVVal : List (Option Nat)
  msgs : List Msg

/-- The refinement mapping's `votes` and `maxBal`, as VoteProof's state. -/
def PSt.voting (s : PSt) (acceptors : Nat) : VSt :=
  ⟨(List.range acceptors).map (fun a => s.msgs.filterMap fun
      | .m2b a' b v => if a' = a then some (b, v) else none
      | _ => none) |>.map (·.mergeSort fun x y => x.1 < y.1 || (x.1 = y.1 && x.2 ≤ y.2)),
   s.maxBal⟩

def showsSafeAt (s : PSt) (q : List Nat) (b v : Nat) : Bool :=
  let q1b := s.msgs.filterMap fun
    | .m1b a b' mb mv => if b' = b && q.contains a then some (a, mb, mv) else none
    | _ => none
  (q.all fun a => q1b.any (·.1 = a)) &&
  ((q1b.all fun (_, mb, _) => mb = -1) ||
   s.msgs.any fun
    | .m1c cb cv => cv = v && q1b.all fun (_, mb, mv) => (cb : Int) ≥ mb && (!((cb : Int) = mb) || mv = some v)
    | _ => false)

/-- Every subset of `xs`. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (subsets xs).flatMap fun t => [t, x :: t]

def pcon (k : VConsts) : Search PSt :=
  let accs := List.range k.acceptors
  let bals := List.range k.ballots
  let vals := List.range k.values
  let acceptor (self : Nat) (s : PSt) : List PSt :=
    bals.flatMap fun (b : Nat) =>
      let mb := s.maxBal.getD self (-1)
      let p1b := if (b : Int) > mb && s.msgs.contains (.m1a b) then
          [{ s with maxBal := s.maxBal.set self b,
                    msgs := insMsgs [.m1b self b (s.maxVBal.getD self (-1)) (s.maxVVal.getD self none)] s.msgs }]
        else []
      let p2b := if (b : Int) ≥ mb then
          s.msgs.filterMap fun
            | .m2a b' v => if b' = b then
                some { maxBal := s.maxBal.set self b, maxVBal := s.maxVBal.set self b,
                       maxVVal := s.maxVVal.set self (some v), msgs := insMsgs [.m2b self b v] s.msgs }
              else none
            | _ => none
        else []
      p1b ++ p2b
  let leader (self : Nat) (s : PSt) : List PSt :=
    let p1a := [{ s with msgs := insMsgs [.m1a self] s.msgs }]
    let p1c := (subsets vals).filterMap fun S =>
      if S.all fun v => k.quorums.any fun q => showsSafeAt s q self v then
        some { s with msgs := insMsgs (S.map (.m1c self ·)) s.msgs }
      else none
    let none2a := !s.msgs.any fun | .m2a b _ => b = self | _ => false
    let p2a := vals.filterMap fun v =>
      if none2a && s.msgs.contains (.m1c self v) then some { s with msgs := insMsgs [.m2a self v] s.msgs }
      else none
    p1a ++ p1c ++ p2a
  { init := [⟨List.replicate k.acceptors (-1), List.replicate k.acceptors (-1),
              List.replicate k.acceptors none, []⟩]
    actions := accs.map (fun a => (s!"acceptor({a})", acceptor a)) ++
      bals.map (fun b => (s!"leader({b})", leader b))
    key := fun s => s!"{s.maxBal}|{s.maxVBal}|{s.maxVVal}|{s.msgs.map Msg.code}" }

def pconInvariants (k : VConsts) : List (String × (PSt → Bool)) :=
  let accs := List.range k.acceptors
  let inBal (i : Int) := -1 ≤ i && i < k.ballots
  [("TypeOK", fun s => s.maxBal.all inBal && s.maxVBal.all inBal && s.maxVVal.all (·.all (· < k.values)) &&
      s.msgs.all fun
        | .m1a b => b < k.ballots
        | .m1b a b mb mv => a < k.acceptors && b < k.ballots && inBal mb && mv.all (· < k.values)
        | .m1c b v | .m2a b v => b < k.ballots && v < k.values
        | .m2b a b v => a < k.acceptors && b < k.ballots && v < k.values),
   ("PAccInv", fun s => let vs := s.voting k.acceptors
      accs.all fun a =>
        let mb := s.maxBal.getD a (-1)
        let mvb := s.maxVBal.getD a (-1)
        mb ≥ mvb &&
        ((List.range k.ballots).all fun b => !((b : Int) > mvb && (b : Int) < mb) || didNotVoteIn k vs a b) &&
        (mvb = -1 || match s.maxVVal.getD a none with
          | some v => votedFor vs a mvb.toNat v
          | none => false)),
   ("P1bInv", fun s => let vs := s.voting k.acceptors
      s.msgs.all fun
        | .m1b a b mb _ => s.maxBal.getD a (-1) ≥ b && (b : Int) > mb &&
            (List.range k.ballots).all fun d => !((d : Int) > mb && d < b) || didNotVoteIn k vs a d
        | _ => true),
   ("P1cInv", fun s => let vs := s.voting k.acceptors
      s.msgs.all fun
        | .m1c b v => safeAt k vs b v
        | _ => true),
   ("P2aInv", fun s => s.msgs.all fun
        | .m2a b v => s.msgs.contains (.m1c b v)
        | _ => true)]

def voteConsts : VConsts := ⟨2, 3, [[0, 1], [0, 2], [1, 2], [0, 1, 2]], 3⟩

def models : List Model :=
  [Model.ofSearch "byzpaxos" "Consensus.tla" "Consensus.cfg" (consensus 3) (consensusInvariants 3)
    (deadlock := false) (manifest := some 4)
    (note := "PROPERTY Success (temporal) is not checked by explore; TLC here lacks the TLAPS module the file extends"),
   Model.ofSearch "byzpaxos" "VoteProof.tla" "VoteProof.cfg" (voting voteConsts) (votingInvariants voteConsts)
    (deadlock := false) (manifest := some 6962)
    (note := "PROPERTIES Refines (temporal) is not checked by explore; TLC here lacks the TLAPS module the file extends")]

end TlaExamples.Byzpaxos

-- not included: PConProof.cfg: no count to compare (the manifest records none, and TLC here cannot parse the TLAPS proof modules it extends); explore ran past four minutes without finishing. Its search, pcon, is kept above.
-- not included: BPConProof.cfg: no count to compare (the manifest records none, and TLC here cannot parse the TLAPS proof modules it extends); not transliterated
