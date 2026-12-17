import TlaExamples.Model

/-! Transliterated from specifications/MultiPaxos-SMR of github.com/tlaplus/Examples (MIT licence):
MultiPaxos.tla (the PlusCal translation) as MultiPaxos_MC.tla instantiates it (MaxBallot = 2,
TypeOK and Linearizability). Replicas s1, s2, s3 are 0, 1, 2; commands are numbered writes first
(w1 …) then reads (r1 …), and "nil" is `none`. The config's SYMMETRY over the replicas is kept by
`key`, the least rendering over every permutation of the replicas. -/

namespace TlaExamples.MultiPaxosSMR
open LeanFM.Inductive

inductive Status where
  | empty | preparing | accepting | committed
  deriving DecidableEq, Repr

structure Vote where
  bal : Nat
  cmd : Option Nat
  deriving DecidableEq, Repr

structure Inst where
  status : Status
  cmd : Option Nat
  voted : Vote
  deriving DecidableEq, Repr

structure Node where
  leader : Option Nat
  kvalue : Option Nat
  commitUpTo : Nat
  balPrepared : Nat
  balMaxKnown : Nat
  /-- `insts[s]` for slot s at index s - 1. -/
  insts : List Inst
  deriving DecidableEq, Repr

inductive Msg where
  | prepare (src bal : Nat)
  | prepareReply (src bal : Nat) (votes : List Vote)
  | accept (src bal slot cmd : Nat)
  | acceptReply (src bal slot : Nat)
  | commitNotice (upto : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | req (cmd : Nat)
  | ack (cmd : Option Nat) (val : Option Nat)
  deriving DecidableEq, Repr

structure St where
  msgs : List Msg
  node : List Node
  pending : List Nat
  observed : List Event
  done : List Bool

structure Consts where
  replicas : Nat
  writes : Nat
  reads : Nat
  maxBallot : Nat

def Consts.numCommands (k : Consts) : Nat := k.writes + k.reads
def Consts.isWrite (k : Consts) (c : Option Nat) : Bool := match c with
  | some c => c < k.writes
  | none => false
def Consts.majority (k : Consts) : Nat := k.replicas / 2 + 1

def nullInst : Inst := ⟨.empty, none, ⟨0, none⟩⟩

def Msg.render : Msg → String
  | .prepare s b => s!"P{s},{b}"
  | .prepareReply s b vs => s!"R{s},{b},{vs.map fun v => (v.bal, v.cmd)}"
  | .accept s b sl c => s!"A{s},{b},{sl},{c}"
  | .acceptReply s b sl => s!"B{s},{b},{sl}"
  | .commitNotice u => s!"C{u}"

def Msg.rename (π : List Nat) : Msg → Msg
  | .prepare s b => .prepare (π.getD s s) b
  | .prepareReply s b vs => .prepareReply (π.getD s s) b vs
  | .accept s b sl c => .accept (π.getD s s) b sl c
  | .acceptReply s b sl => .acceptReply (π.getD s s) b sl
  | .commitNotice u => .commitNotice u

def renderNode (n : Node) : String :=
  s!"{n.leader},{n.kvalue},{n.commitUpTo},{n.balPrepared},{n.balMaxKnown}," ++
    String.join (n.insts.map fun i => s!"[{repr i.status},{i.cmd},{i.voted.bal},{i.voted.cmd}]")

def Event.render : Event → String
  | .req c => s!"q{c}"
  | .ack c v => s!"a{c},{v}"

/-- Every permutation of `xs`. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

/-- The state rendered with replica r renamed π[r]. -/
def renderAs (π : List Nat) (s : St) : String :=
  let n := s.node.length
  let inv (j : Nat) : Nat := (π.idxOf? j).getD j
  let nodes := (List.range n).map fun j =>
    let nd := s.node.getD (inv j) ⟨none, none, 0, 0, 0, []⟩
    renderNode { nd with leader := nd.leader.map fun l => π.getD l l }
  let dones := (List.range n).map fun j => s.done.getD (inv j) false
  let ms := (s.msgs.map fun m => (m.rename π).render).mergeSort (· ≤ ·)
  s!"{ms}|{nodes}|{s.pending}|{s.observed.map Event.render}|{dones}"

def ins (m : Msg) (l : List Msg) : List Msg := if l.contains m then l else m :: l

def spec (k : Consts) : Search St :=
  let reps := List.range k.replicas
  let slots := List.range' 1 k.numCommands
  let bals := List.range' 1 k.maxBallot
  let πs := perms reps
  let nd (s : St) (r : Nat) : Node := s.node.getD r ⟨none, none, 0, 0, 0, []⟩
  let inst (n : Node) (sl : Nat) : Inst := n.insts.getD (sl - 1) nullInst
  let setInst (n : Node) (sl : Nat) (i : Inst) : Node := { n with insts := n.insts.set (sl - 1) i }
  let votesOf (n : Node) : List Vote := n.insts.map (·.voted)
  let unprepare (n : Node) : List Inst :=
    n.insts.map fun i => { i with status := if i.status = .accepting then .preparing else i.status }
  let terminated (s : St) : Bool :=
    let reqs := (s.observed.filterMap fun | .req c => some (some c) | _ => none).eraseDups
    let acks := (s.observed.filterMap fun | .ack c _ => some c | _ => none).eraseDups
    s.pending.isEmpty && reqs.length = k.numCommands && acks.length = k.numCommands
  let observe (s : St) (e : Event) : List Event := if s.observed.contains e then s.observed else s.observed ++ [e]
  let peak (prs : List (List Vote)) (sl : Nat) : Option Nat :=
    let vs := prs.map fun vs => vs.getD (sl - 1) ⟨0, none⟩
    if vs.all (·.bal = 0) then none
    else
      let top := vs.foldl (fun m v => max m v.bal) 0
      -- CHOOSE over Ballots \X Commands: the least command voted at the highest ballot
      ((vs.filter (·.bal = top)).filterMap (·.cmd)).foldl (fun m c => some (match m with | some x => min x c | none => c)) none
  let becomeLeader (self : Nat) (s : St) : List St :=
    let n := nd s self
    if n.leader = some self then [] else
    bals.filterMap fun b =>
      if b > n.balMaxKnown && !s.msgs.any (fun | .prepare _ b' => b' = b | _ => false) then
        let n' := { n with leader := some self, balPrepared := 0, balMaxKnown := b, insts := unprepare n }
        some { s with node := s.node.set self n',
                      msgs := ins (.prepareReply self b (votesOf n')) (ins (.prepare self b) s.msgs) }
      else none
  let handlePrepare (self : Nat) (s : St) : List St :=
    let n := nd s self
    s.msgs.filterMap fun
      | .prepare src b =>
        if b > n.balMaxKnown then
          let n' := { n with leader := some src, balMaxKnown := b, insts := unprepare n }
          some { s with node := s.node.set self n', msgs := ins (.prepareReply self b (votesOf n')) s.msgs }
        else none
      | _ => none
  let handlePrepareReplies (self : Nat) (s : St) : List St :=
    let n := nd s self
    if n.leader = some self && n.balPrepared = 0 then
      let prs := s.msgs.filterMap fun | .prepareReply _ b vs => if b = n.balMaxKnown then some vs else none | _ => none
      if prs.length ≥ k.majority then
        let insts := slots.map fun sl =>
          let i := inst n sl
          let p := peak prs sl
          { i with status := if i.status = .preparing || (i.status = .empty && p.isSome) then .accepting else i.status,
                   cmd := p }
        let n' := { n with balPrepared := n.balMaxKnown, insts }
        let accepts := slots.filterMap fun sl =>
          let i := inst n' sl
          if i.status = .accepting then
            -- AcceptMsg's cmd is the instance's command (Commands, or "nil")
            some (.accept self n'.balPrepared sl (i.cmd.getD 1000))
          else none
        [{ s with node := s.node.set self n', msgs := accepts.foldl (fun acc m => ins m acc) s.msgs }]
      else []
    else []
  let takeNewRequest (self : Nat) (s : St) : List St :=
    let n := nd s self
    let used := slots.map fun sl => (inst n sl).cmd
    let unseen := s.pending.filter fun c => !used.contains (some c)
    if n.leader = some self && n.balPrepared = n.balMaxKnown && (slots.any fun sl => (inst n sl).status = .empty) &&
        !unseen.isEmpty then
      let sl := (slots.find? fun sl => (inst n sl).status = .empty).getD 1
      let c := unseen.headD 0
      let n' := setInst n sl ⟨.accepting, some c, ⟨n.balPrepared, some c⟩⟩
      [{ s with node := s.node.set self n',
                msgs := ins (.acceptReply self n.balPrepared sl) (ins (.accept self n.balPrepared sl c) s.msgs),
                observed := observe s (.req c) }]
    else []
  let handleAccept (self : Nat) (s : St) : List St :=
    let n := nd s self
    s.msgs.filterMap fun
      | .accept src b sl c =>
        if b ≥ n.balMaxKnown && b > (inst n sl).voted.bal then
          let n' := setInst { n with leader := some src, balMaxKnown := b } sl ⟨.accepting, some c, ⟨b, some c⟩⟩
          some { s with node := s.node.set self n', msgs := ins (.acceptReply self b sl) s.msgs }
        else none
      | _ => none
  let commit (n : Node) (sl : Nat) : Node :=
    let c := (inst n sl).cmd
    { setInst n sl { inst n sl with status := .committed } with
      commitUpTo := sl, kvalue := if k.isWrite c then c else n.kvalue }
  let handleAcceptReplies (self : Nat) (s : St) : List St :=
    let n := nd s self
    let sl := n.commitUpTo + 1
    if n.leader = some self && n.balPrepared = n.balMaxKnown && n.commitUpTo < k.numCommands &&
        (inst n sl).status = .accepting then
      let c := (inst n sl).cmd
      let ars := s.msgs.filter fun | .acceptReply _ b sl' => sl' = sl && b = n.balPrepared | _ => false
      if ars.length ≥ k.majority then
        [{ s with node := s.node.set self (commit n sl), observed := observe s (.ack c n.kvalue),
                  pending := s.pending.filter (some · ≠ c), msgs := ins (.commitNotice sl) s.msgs }]
      else []
    else []
  let handleCommitNotice (self : Nat) (s : St) : List St :=
    let n := nd s self
    let sl := n.commitUpTo + 1
    if n.leader ≠ some self && n.commitUpTo < k.numCommands && (inst n sl).status = .accepting then
      s.msgs.filterMap fun
        | .commitNotice u => if u = sl then some { s with node := s.node.set self (commit n sl) } else none
        | _ => none
    else []
  let rloop (self : Nat) (s : St) : List St :=
    if s.done.getD self true then []
    else if terminated s then [{ s with done := s.done.set self true }]
    else [becomeLeader, handlePrepare, handlePrepareReplies, takeNewRequest, handleAccept,
          handleAcceptReplies, handleCommitNotice].flatMap fun a => a self s
  { init := [⟨[], List.replicate k.replicas ⟨none, none, 0, 0, 0, List.replicate k.numCommands nullInst⟩,
              List.range k.numCommands, [], List.replicate k.replicas false⟩]
    actions := reps.map (fun r => (s!"Replica({r})", rloop r)) ++
      [("Terminating", fun s => if s.done.all id then [s] else [])]
    key := fun s => (πs.map fun π => renderAs π s).foldl (fun m r => if r < m || m.isEmpty then r else m) "" }

def invariants (k : Consts) : List (String × (St → Bool)) :=
  let cmds := List.range k.numCommands
  let isCmd (c : Nat) := c < k.numCommands
  let optCmd (c : Option Nat) := c.all isCmd
  let isBal (b : Nat) := b ≤ k.maxBallot
  let voteOk (v : Vote) := isBal v.bal && optCmd v.cmd
  let reqs (s : St) := (s.observed.filterMap fun | .req c => some (some c) | _ => none).eraseDups
  let acks (s : St) := (s.observed.filterMap fun | .ack c _ => some c | _ => none).eraseDups
  let terminated (s : St) := s.pending.isEmpty && (reqs s).length = k.numCommands && (acks s).length = k.numCommands
  let pos (s : St) (p : Event → Bool) : Nat := (s.observed.findIdx? p).getD 0
  let reqPos (s : St) (c : Nat) := pos s fun | .req c' => c' = c | _ => false
  let ackPos (s : St) (c : Nat) := pos s fun | .ack c' _ => c' = some c | _ => false
  let resultOf (s : St) (c : Nat) : Option Nat :=
    match s.observed.find? (fun | .ack c' _ => c' = some c | _ => false) with
    | some (.ack _ v) => v
    | _ => none
  let lastWriteBefore (order : List Nat) (j : Nat) : Option Nat :=
    ((order.take j).reverse.find? fun c => k.isWrite (some c))
  [("TypeOK", fun s =>
      (s.msgs.all fun
        | .prepare r b => r < k.replicas && 1 ≤ b && isBal b
        | .prepareReply r b vs => r < k.replicas && 1 ≤ b && isBal b && vs.length = k.numCommands && vs.all voteOk
        | .accept r b sl c => r < k.replicas && 1 ≤ b && isBal b && 1 ≤ sl && sl ≤ k.numCommands && isCmd c
        | .acceptReply r b sl => r < k.replicas && 1 ≤ b && isBal b && 1 ≤ sl && sl ≤ k.numCommands
        | .commitNotice u => 1 ≤ u && u ≤ k.numCommands) &&
      (s.node.all fun n => n.leader.all (· < k.replicas) && n.kvalue.all (· < k.writes) &&
        n.commitUpTo ≤ k.numCommands && isBal n.balPrepared && isBal n.balMaxKnown &&
        n.insts.length = k.numCommands && n.insts.all fun i => optCmd i.cmd && voteOk i.voted) &&
      s.pending.length ≤ k.numCommands && s.pending.eraseDups.length = s.pending.length &&
      s.pending.all isCmd &&
      s.observed.length ≤ 2 * k.numCommands && s.observed.eraseDups.length = s.observed.length &&
      (reqs s).length ≥ (acks s).length &&
      s.observed.all fun
        | .req c => isCmd c
        | .ack c v => optCmd c && c.isSome && v.all (· < k.writes)),
   ("Linearizability", fun s =>
      !terminated s || (perms cmds).any fun order =>
        ((List.range order.length).all fun j =>
          resultOf s (order.getD j 0) == lastWriteBefore order j) &&
        cmds.all fun c1 => cmds.all fun c2 =>
          !(ackPos s c1 < reqPos s c2) || order.idxOf c1 < order.idxOf c2)]

def models : List Model :=
  [Model.ofSearch "MultiPaxos-SMR" "MultiPaxos_MC.tla" "MultiPaxos_MC_small.cfg" (spec ⟨3, 1, 1, 2⟩)
    (invariants ⟨3, 1, 1, 2⟩) (manifest := some 343796)
    (note := "SYMMETRY SymmetricPerms: key is the least rendering over the permutations of the replicas (the permutations of the one write and the one read are empty); about four minutes")]

end TlaExamples.MultiPaxosSMR

-- not included: MultiPaxos_MC.cfg: two writes; TLC takes about eight minutes with symmetry (manifest), too large for explore
