import TlaExamples.Model

/-! Transliterated from specifications/acp of github.com/tlaplus/Examples (MIT licence):
ACP_SB.tla (the blocking atomic commitment protocol) as ACP_SB_TLC.tla checks it with three
participants, ACP_NB.tla (the non-blocking one) as ACP_NB_TLC.tla does with two, and
ACP_NB_WRONG_TLC.tla (a broken non-blocking variant) with two.
Decisions and messages share one code: 0 undecided, 1 commit, 2 abort, 3 notsent; a coordinator's
vote is 0 waiting, 1 yes, 2 no. -/

namespace TlaExamples.Acp
open LeanFM.Inductive

structure Participant where
  voteYes : Bool
  alive : Bool
  decision : Nat
  faulty : Bool
  voteSent : Bool
  /-- Empty in ACP_SB, which has no forward field. -/
  forward : List Nat
  deriving Inhabited

structure St where
  participant : List Participant
  request : List Bool
  vote : List Nat
  broadcast : List Nat
  decision : Nat
  alive : Bool
  faulty : Bool

inductive Variant where
  | sb | nb | wrong
  deriving DecidableEq

def St.render (s : St) : String :=
  let ps := s.participant.map fun p => s!"({p.voteYes},{p.alive},{p.decision},{p.faulty},{p.voteSent},{p.forward})"
  s!"{ps}{s.request}{s.vote}{s.broadcast}{s.decision},{s.alive},{s.faulty}"

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bools n).flatMap fun l => [true :: l, false :: l]

def St.setP (s : St) (i : Nat) (f : Participant → Participant) : St :=
  { s with participant := s.participant.set i (f s.participant[i]!) }

def p (s : St) (i : Nat) : Participant := s.participant[i]!

def spec (variant : Variant) (n : Nat) : Search St where
  init := (bools n).map fun votes =>
    { participant := votes.map fun v =>
        ⟨v, true, 0, false, false, if variant = .sb then [] else List.replicate n 3⟩,
      request := List.replicate n false, vote := List.replicate n 0,
      broadcast := List.replicate n 3, decision := 0, alive := true, faulty := false }
  actions :=
    let ps := List.range n
    let each := fun (g : St → Nat → Option St) (s : St) => ps.filterMap (g s)
    let pairs := fun (g : St → Nat → Nat → Option St) (s : St) =>
      ps.flatMap fun i => ps.filterMap fun j => g s i j
    let coord : List (String × (St → List St)) :=
      [("request", each fun s i =>
          if s.alive && !s.request[i]! then some { s with request := s.request.set i true } else none),
       ("getVote", each fun s i =>
          if s.alive && s.decision = 0 && s.request.all id && s.vote[i]! = 0 && (p s i).voteSent then
            some { s with vote := s.vote.set i (if (p s i).voteYes then 1 else 2) } else none),
       ("detectFault", each fun s i =>
          if s.alive && s.decision = 0 && s.request.all id && s.vote[i]! = 0 && !(p s i).alive &&
             !(p s i).voteSent then some { s with decision := 2 } else none),
       ("makeDecision", fun s =>
          if s.alive && s.decision = 0 && s.vote.all (· ≠ 0) then
            (if s.vote.all (· = 1) then [{ s with decision := 1 }] else []) ++
            (if s.vote.any (· = 2) then [{ s with decision := 2 }] else [])
          else []),
       ("coordBroadcast", each fun s i =>
          if s.alive && s.decision ≠ 0 && s.broadcast[i]! = 3 then
            some { s with broadcast := s.broadcast.set i s.decision } else none),
       ("coordDie", fun s => if s.alive then [{ s with alive := false, faulty := true }] else [])]
    let sendVote := ("sendVote", each fun s i =>
      if (p s i).alive && s.request[i]! then some (s.setP i ({ · with voteSent := true })) else none)
    let abortOnVote := ("abortOnVote", each fun s i =>
      let q := p s i
      if q.alive && q.decision = 0 && q.voteSent && !q.voteYes then some (s.setP i ({ · with decision := 2 }))
      else none)
    let abortOnTimeoutRequest := ("abortOnTimeoutRequest", each fun s i =>
      if (p s i).alive && (p s i).decision = 0 && !s.alive && !s.request[i]! then
        some (s.setP i ({ · with decision := 2 })) else none)
    let decide := ("decide", each fun s i =>
      if (p s i).alive && (p s i).decision = 0 && s.broadcast[i]! ≠ 3 then
        some (s.setP i ({ · with decision := s.broadcast[i]! })) else none)
    let parDie := ("parDie", each fun s i =>
      if (p s i).alive then some (s.setP i ({ · with alive := false, faulty := true })) else none)
    let abortOnTimeout := ("abortOnTimeout", each fun s i =>
      if (p s i).alive && (p s i).decision = 0 && !s.alive &&
         (ps.all fun j => !(p s j).alive || s.broadcast[j]! = 3) &&
         (ps.all fun j => ps.all fun k => !(!(p s j).alive && (p s k).alive) || (p s j).forward[k]! = 3) then
        some (s.setP i ({ · with decision := 2 })) else none)
    let setFwd := fun (q : Participant) (j v : Nat) => { q with forward := q.forward.set j v }
    let participantActions : List (String × (St → List St)) := match variant with
      | .sb => [sendVote, abortOnVote, abortOnTimeoutRequest, decide, parDie]
      | .nb =>
        [sendVote, abortOnVote, abortOnTimeoutRequest,
         ("forward", pairs fun s i j =>
            let q := p s i
            if i ≠ j && q.alive && q.forward[i]! ≠ 3 && q.forward[j]! = 3 then
              some (s.setP i (setFwd · j q.forward[i]!)) else none),
         ("preDecideOnForward", pairs fun s i j =>
            if i ≠ j && (p s i).alive && (p s i).forward[i]! = 3 && (p s j).forward[i]! ≠ 3 then
              some (s.setP i (setFwd · i (p s j).forward[i]!)) else none),
         abortOnTimeout,
         ("preDecide", each fun s i =>
            if (p s i).alive && (p s i).forward[i]! = 3 && s.broadcast[i]! ≠ 3 then
              some (s.setP i (setFwd · i s.broadcast[i]!)) else none),
         ("decideNB", each fun s i =>
            if (p s i).alive && (p s i).forward.all (· ≠ 3) then
              some (s.setP i ({ · with decision := (p s i).forward[i]! })) else none),
         parDie]
      | .wrong =>
        [sendVote, abortOnVote, abortOnTimeoutRequest, decide,
         ("forward", pairs fun s i j =>
            let q := p s i
            if i ≠ j && q.alive && q.decision ≠ 3 && q.forward[j]! = 3 then
              some (s.setP i (setFwd · j q.decision)) else none),
         ("decideOnForward", pairs fun s i j =>
            if i ≠ j && (p s i).alive && (p s i).decision = 0 && (p s j).forward[i]! ≠ 3 then
              some (s.setP i ({ · with decision := (p s j).forward[i]! })) else none),
         abortOnTimeout, parDie]
    participantActions ++ coord
  key := St.render

/-- `AC1` without its `[]`: no participant has committed while another has aborted. -/
def ac1 (s : St) : Bool :=
  s.participant.all fun p => s.participant.all fun q => p.decision ≠ 1 || q.decision ≠ 2

def models : List Model :=
  [Model.ofSearch "acp" "ACP_NB_TLC.tla" "ACP_NB_TLC.cfg" (spec .nb 2) [] (deadlock := false)
    (manifest := some 4284)
    (note := "PROPERTIES AC1 AC2 AC3_1 AC4_alt AC3_2 AC5 are temporal and not checked by explore."),
   Model.ofSearch "acp" "ACP_NB_WRONG_TLC.tla" "ACP_NB_WRONG_TLC.cfg" (result := "AC1") (spec .wrong 2) [("AC1", ac1)]
    (deadlock := false)
    (note := "PROPERTY AC1 is [] of a state predicate; explore checks that predicate as an invariant named AC1."),
   Model.ofSearch "acp" "ACP_SB_TLC.tla" "ACP_SB_TLC.cfg" (spec .sb 3) [] (deadlock := false)
    (manifest := some 54944)]

end TlaExamples.Acp

-- not included: APACP_SB.cfg: an Apalache (symbolic) model, not an exhaustive TLC search.
