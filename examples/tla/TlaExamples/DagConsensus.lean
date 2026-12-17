import TlaExamples.Model

/-! Transliterated from specifications/dag-consensus of github.com/tlaplus/Examples (MIT licence):
Sailfish.tla (the PlusCal translation, with BlockDag.tla's Linearize and Digraph.tla) as
TLCSailfish1.tla instantiates it: N = {n1, n2, n3}, F = {n1}, R = 1..5, the listed quorums and
blocking sets, the leader schedule n1, n2, n3 and GST = 3.
A vertex is (node, round) with nodes numbered from 1; the genesis vertex `<<>>` is (0, 0), which
also keeps TLC's order of values (the genesis first, then tuples by node and round), the order in
which `OrderSet`'s `CHOOSE e \in S : TRUE` takes the least element. -/

namespace TlaExamples.DagConsensus
open LeanFM.Inductive

abbrev Vertex := Nat × Nat

def genesis : Vertex := (0, 0)

def lt (a b : Vertex) : Bool := a.1 < b.1 || (a.1 = b.1 && a.2 < b.2)

def insertV (x : Vertex) : List Vertex → List Vertex
  | [] => [x]
  | y :: ys => if x = y then y :: ys else if lt x y then x :: y :: ys else y :: insertV x ys

def ltE (a b : Vertex × Vertex) : Bool := lt a.1 b.1 || (a.1 = b.1 && lt a.2 b.2)

def insertE (x : Vertex × Vertex) : List (Vertex × Vertex) → List (Vertex × Vertex)
  | [] => [x]
  | y :: ys => if x = y then y :: ys else if ltE x y then x :: y :: ys else y :: insertE x ys

structure Params where
  nodes : List Nat
  byz : List Nat
  rounds : Nat
  isQuorum : List Nat → Bool
  leader : Nat → Nat
  gst : Nat

structure St where
  vs : List Vertex
  es : List (Vertex × Vertex)
  /-- Over the correct nodes, in order. -/
  round : List Nat
  log : List (List Vertex)

def Params.correct (p : Params) : List Nat := p.nodes.filter (· ∉ p.byz)

def Params.leaderVertex (p : Params) (r : Nat) : Vertex := if r > 0 then (p.leader r, r) else genesis

def roundOf (v : Vertex) : Nat := v.2

def Params.isLeader (p : Params) (v : Vertex) : Bool := p.leaderVertex v.2 = v

/-- The nodes of a set of vertices, as a sorted list. -/
def nodesOf (vs : List Vertex) : List Nat := (vs.map (·.1)).eraseDups.mergeSort (· ≤ ·)

def children (vs : List Vertex) (es : List (Vertex × Vertex)) (v : Vertex) : List Vertex :=
  vs.filter fun c => (v, c) ∈ es

/-- `SubDag(dag, {v})`'s vertices: `v` and its descendants (`fuel` bounds the depth). -/
def reach (es : List (Vertex × Vertex)) : Nat → List Vertex → List Vertex
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := (es.filter fun e => e.1 ∈ acc && e.2 ∉ acc).map (·.2)
    if next.isEmpty then acc else reach es fuel (next.foldl (fun a x => insertV x a) acc)

/-- `OrderSet(S)`: the elements from the greatest to the least. -/
def orderSet (s : List Vertex) : List Vertex := (s.foldl (fun a x => insertV x a) []).reverse

/-- `Linearize(dag, l)`. -/
def linearize (p : Params) (vs : List Vertex) (es : List (Vertex × Vertex)) : Nat → Vertex → List Vertex
  | 0, _ => []
  | fuel + 1, l =>
    if vs = [genesis] then []
    else
      let n := vs.length + 1
      let ofL := reach es n [l]
      let leaders := ofL.filter fun v => p.isLeader v && roundOf v < roundOf l
      let maxR := leaders.foldl (fun m v => max m (roundOf v)) 0
      match leaders.find? (roundOf · = maxR) with
      | none => []
      | some prevL =>
        let ofPrev := reach es n [prevL]
        let esPrev := es.filter fun e => e.1 ∈ ofPrev
        let remaining := ofL.filter (· ∉ ofPrev)
        linearize p ofPrev esPrev fuel prevL ++ orderSet (remaining.filter (· ≠ l)) ++ [l]

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

def noLeaderVoteQuorum (p : Params) (s : St) (r : Nat) (vertices : List Vertex) (add : List Nat) : Bool :=
  let noVote := vertices.filter fun v => p.leaderVertex (r - 1) ∉ children s.vs s.es v
  p.isQuorum (nodesOf (noVote ++ add.map (·, 1)))

def addVertex (s : St) (newV : Vertex) (delivered : List Vertex) : St :=
  { s with vs := insertV newV s.vs, es := delivered.foldl (fun a pv => insertE (newV, pv) a) s.es }

def spec (p : Params) : Search St where
  init := [⟨[genesis], [], p.correct.map fun _ => 0, p.correct.map fun _ => []⟩]
  actions :=
    let rounds := (List.range p.rounds).map (· + 1)
    [("correctNode", fun s => (List.range p.correct.length).flatMap fun k =>
        let self := p.correct[k]!
        if s.round[k]! = 0 then
          [{ addVertex s (self, 1) [genesis] with round := s.round.set k 1 }]
        else (rounds.filter (· > s.round[k]!)).flatMap fun r =>
          (subsets (s.vs.filter fun v => v ≠ genesis && roundOf v = r - 1)).filterMap fun dv =>
            let dn := nodesOf dv
            let ok := p.isQuorum dn &&
              (!(r ≥ p.gst) || p.correct.all (· ∈ dn)) &&
              (p.leaderVertex (r - 1) ∉ dv ||
                p.leaderVertex (r - 2) ∈ children s.vs s.es (p.leaderVertex (r - 1)) ||
                noLeaderVoteQuorum p s (r - 1) dv []) &&
              (p.leader r ≠ self || p.leaderVertex (r - 1) ∈ dv ||
                noLeaderVoteQuorum p s r (s.vs.filter fun v => v ≠ genesis && roundOf v = r) [self])
            if !ok then none
            else
              let s' := { addVertex s (self, r) dv with round := s.round.set k r }
              if r > 2 then
                let votes := dv.filter fun pv => (pv, p.leaderVertex (r - 2)) ∈ s'.es
                if p.isQuorum (nodesOf votes) then
                  some { s' with log := s.log.set k (linearize p s.vs s.es (s.vs.length + 1) (p.leaderVertex (r - 2))) }
                else some s'
              else some s'),
     ("byzantineNode", fun s => p.byz.flatMap fun self => rounds.flatMap fun r =>
        let newV := (self, r)
        if newV ∈ s.vs then []
        else if r = 1 then [addVertex s newV [genesis]]
        else (subsets (s.vs.filter fun v => v ≠ genesis && roundOf v = r - 1)).filterMap fun dv =>
          if p.isQuorum (nodesOf dv) &&
             (p.leader r ≠ self || p.leaderVertex (r - 1) ∈ dv ||
               noLeaderVoteQuorum p s r (s.vs.filter fun v => v ≠ genesis && roundOf v = r) [self]) then
            some (addVertex s newV dv)
          else none),
     ("Terminate", fun s => if s.round.all (· = p.rounds) then [s] else [])]
  key := fun s => s!"{s.vs}{s.es}{s.round}{s.log}"

def typeOK (p : Params) (s : St) : Bool :=
  (s.vs.all fun v => v = genesis ||
    (v.1 ∈ p.nodes && v.2 ≠ 0 && (children s.vs s.es v).all fun c => roundOf c + 1 = roundOf v)) &&
  s.es.all fun e => e.1 ∈ s.vs && e.2 ∈ s.vs

def compatible (a b : List Vertex) : Bool := (List.range (min a.length b.length)).all fun i => a[i]! = b[i]!

def agreement (s : St) : Bool := s.log.all fun a => s.log.all fun b => compatible a b

def liveness (p : Params) (s : St) : Bool :=
  ((List.range p.rounds).map (· + 1)).all fun r =>
    !(r ≥ p.gst && p.leader r ∉ p.byz) ||
      (List.range p.correct.length).all fun k => !(s.round[k]! ≥ r + 2) || p.leaderVertex r ∈ s.log[k]!

/-- TLCSailfish1: quorums {n1, n3}, {n2, n3}, {n1, n2, n3}. -/
def sailfish1 : Params where
  nodes := [1, 2, 3]
  byz := [1]
  rounds := 5
  isQuorum := fun q => q = [1, 3] || q = [2, 3] || q = [1, 2, 3]
  leader := fun r => [1, 2, 3][(r - 1) % 3]!
  gst := 3

def models : List Model :=
  [Model.ofSearch "dag-consensus" "TLCSailfish1.tla" "TLCSailfish1.cfg" (spec sailfish1)
    [("TypeOK", typeOK sailfish1), ("Agreement", agreement), ("Liveness", liveness sailfish1)]
    (constraint := fun s => s.round.all (· ≤ sailfish1.rounds)) (manifest := some 109604)]

end TlaExamples.DagConsensus

-- not included: BlockDagTest.cfg: BlockDagTest.tla has no variables and no specification; TLC only evaluates its ASSUME tests of BlockDag.tla, which leaves no state graph to compare.
-- not included: TLCSailfish2.cfg: too large; TLC (one worker) did not finish within 5 minutes here and the manifest records no count.
