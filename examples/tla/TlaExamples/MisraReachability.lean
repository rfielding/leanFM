import TlaExamples.Model

/-! Transliterated from specifications/MisraReachability of github.com/tlaplus/Examples (MIT licence):
Reachable.tla (Misra's reachability algorithm, as MCReachable.tla instantiates it) and ParReach.tla (its
parallel version, as MCParReach.tla instantiates it), both from Reachability.tla, with Nodes = {n1, n2,
n3, n4} (0 to 3), Root = n1 and Procs = {p1, p2}. Succ is ConnectedToSomeButNotAll, the CHOOSE TLC
makes among the graphs where every node has two successors, which TLC prints as n1, n2, n3, n4 :> {n1, n2}. A set of
nodes is a bit mask. -/

namespace TlaExamples.MisraReachability
open LeanFM.Inductive

def nodes : List Nat := [0, 1, 2, 3]
def root : Nat := 0
def bit (n : Nat) : Nat := 1 <<< n
def mem (n S : Nat) : Bool := S.testBit n
def elems (S : Nat) : List Nat := nodes.filter (mem · S)

/-- Succ[n] as a mask: ConnectedToSomeButNotAll as TLC chooses it. -/
def succ : List Nat := [3, 3, 3, 3]

/-- ReachableFrom(S): the nodes reached from S by a path of length at least one node. -/
def reachableFrom (S : Nat) : Nat := Id.run do
  let mut r := S
  for _ in nodes do
    r := r ||| (elems r).foldl (fun acc n => acc ||| succ[n]!) 0
  return r

def reachable : Nat := reachableFrom (bit root)

/-! ### Reachable -/

structure St where
  marked : Nat
  vroot : Nat
  pc : String

def reachableSpec : Search St where
  init := [⟨0, bit root, "a"⟩]
  actions :=
    [("a", fun s => if s.pc ≠ "a" then [] else
        if s.vroot ≠ 0 then (elems s.vroot).map fun v =>
          if !mem v s.marked then { s with marked := s.marked ||| bit v, vroot := s.vroot ||| succ[v]! }
          else { s with vroot := s.vroot - bit v }
        else [{ s with pc := "Done" }]),
     ("Terminating", fun s => if s.pc = "Done" then [s] else [])]
  key := fun s => s!"{s.marked}|{s.vroot}|{s.pc}"

def typeOK (s : St) : Bool := s.marked < 16 && s.vroot < 16 && s.pc ∈ ["a", "Done"] && (s.pc ≠ "Done" || s.vroot == 0)

def reachableInvariants : List (String × (St → Bool)) :=
  [("TypeOK", typeOK),
   ("Inv1", fun s => typeOK s && (elems s.marked).all fun n => succ[n]! &&& (s.marked ||| s.vroot) == succ[n]!),
   ("Inv2", fun s => (s.marked ||| reachableFrom s.vroot) == reachableFrom (s.marked ||| s.vroot)),
   ("Inv3", fun s => reachable == (s.marked ||| reachableFrom s.vroot)),
   ("PartialCorrectness", fun s => s.pc ≠ "Done" || s.marked == reachable)]

/-! ### ParReach -/

def procs : List Nat := [0, 1]

structure PSt where
  marked : Nat
  vroot : Nat
  pc : List String
  u : List Nat
  toVroot : List Nat

def parSpec : Search PSt where
  init := [⟨0, bit root, ["a", "a"], [root, root], [0, 0]⟩]
  actions :=
    [("a", fun s => procs.flatMap fun p => if s.pc[p]! ≠ "a" then [] else
        if s.vroot ≠ 0 then (elems s.vroot).map fun v => { s with u := s.u.set p v, pc := s.pc.set p "b" }
        else [{ s with pc := s.pc.set p "Done" }]),
     ("b", fun s => procs.filterMap fun p => if s.pc[p]! ≠ "b" then none else
        let v := s.u[p]!
        if !mem v s.marked then
          some { s with marked := s.marked ||| bit v, toVroot := s.toVroot.set p succ[v]!, pc := s.pc.set p "c" }
        else some { s with vroot := s.vroot - (s.vroot &&& bit v), pc := s.pc.set p "a" }),
     ("c", fun s => procs.flatMap fun p => if s.pc[p]! ≠ "c" then [] else
        if s.toVroot[p]! ≠ 0 then (elems s.toVroot[p]!).map fun w =>
          { s with vroot := s.vroot ||| bit w, toVroot := s.toVroot.set p (s.toVroot[p]! - bit w) }
        else [{ s with pc := s.pc.set p "a" }]),
     ("Terminating", fun s => if s.pc.all (· = "Done") then [s] else [])]
  key := fun s => s!"{s.marked}|{s.vroot}|{s.pc}|{s.u}|{s.toVroot}"

def parInv (s : PSt) : Bool :=
  s.marked < 16 && s.vroot < 16 && s.u.all (· < 4) && s.toVroot.all (· < 16) &&
  s.pc.all (· ∈ ["a", "b", "c", "Done"]) &&
  procs.all fun q => (s.pc[q]! ∉ ["a", "b", "Done"] || s.toVroot[q]! == 0) &&
    (s.pc[q]! ≠ "b" || mem s.u[q]! (s.vroot ||| s.marked))

def models : List Model :=
  [Model.ofSearch "MisraReachability" "MCReachable.tla" "MCReachable.cfg" (tlc := some 8) reachableSpec reachableInvariants
    (note := "PROPERTY Termination is not checked"),
   Model.ofSearch "MisraReachability" "MCParReach.tla" "MCParReach.cfg" parSpec [("Inv", parInv)]
    (manifest := some 393) (note := "PROPERTY Refines is not checked")]

end TlaExamples.MisraReachability

-- not included: MCReachabilityTestAllGraphs.cfg, MCReachabilityTestRandomGraphs.cfg: MCReachabilityTest.tla
-- checks ReachabilityTest's ASSUMEs only (0 distinct states), there is no state graph to compare
