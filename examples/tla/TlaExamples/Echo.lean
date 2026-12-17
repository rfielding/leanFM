import TlaExamples.Model

/-! Transliterated from specifications/echo of github.com/tlaplus/Examples (MIT licence):
Echo.tla (the PlusCal echo algorithm) as MCEcho.tla instantiates it: the nodes "a", "b", "c" (0, 1 and
2 here), fully meshed, with initiator "a" (TLC's CHOOSE). A message [kind |-> k, sndr |-> p] is the
number 3 * k + p, with k = 0 for "m" and 1 for "c"; each inbox is a sorted list without repeats. -/

namespace TlaExamples.Echo
open LeanFM.Inductive

def nodes : List Nat := [0, 1, 2]
def initiator : Nat := 0
/-- NoNode. -/
def noNode : Nat := 3

def neighbors (n : Nat) : List Nat := nodes.filter (· ≠ n)

structure St where
  inbox : List (List Nat)
  pc : List String
  parent : List Nat
  children : List (List Nat)
  rcvd : List Nat
  nbrs : List (List Nat)

def insertSorted (l : List Nat) (x : Nat) : List Nat :=
  if l.contains x then l else (x :: l).mergeSort (· ≤ ·)

def msg (kind p : Nat) : Nat := 3 * kind + p

def multicast (net : List (List Nat)) (p : Nat) (dest : List Nat) (kind : Nat) : List (List Nat) :=
  nodes.map fun m => if dest.contains m then insertSorted net[m]! (msg kind p) else net[m]!

def n0 (s : St) (self : Nat) : List St :=
  if s.pc[self]! ≠ "n0" then [] else
  let inbox := if self = initiator then multicast s.inbox self s.nbrs[self]! 0 else s.inbox
  [{ s with inbox, pc := s.pc.set self "n1" }]

def n1 (s : St) (self : Nat) : List St :=
  if s.pc[self]! ≠ "n1" then [] else
  if s.rcvd[self]! < s.nbrs[self]!.length then
    s.inbox[self]!.map fun m =>
      let kind := m / 3
      let sndr := m % 3
      let net := s.inbox.set self (s.inbox[self]!.erase m)
      let r := s.rcvd[self]! + 1
      let (parent, inbox) :=
        if self ≠ initiator ∧ r = 1 then
          (s.parent.set self sndr, multicast net self (s.nbrs[self]!.filter (· ≠ sndr)) 0)
        else (s.parent, net)
      let children := if kind = 1 then s.children.set self (insertSorted s.children[self]! sndr)
        else s.children
      { s with rcvd := s.rcvd.set self r, parent, inbox, children }
  else [{ s with pc := s.pc.set self "n2" }]

def n2 (s : St) (self : Nat) : List St :=
  if s.pc[self]! ≠ "n2" then [] else
  let inbox := if self ≠ initiator then
      s.inbox.set s.parent[self]! (insertSorted s.inbox[s.parent[self]!]! (msg 1 self))
    else s.inbox
  [{ s with inbox, pc := s.pc.set self "Done" }]

def spec : Search St where
  init := [{ inbox := [[], [], []], pc := ["n0", "n0", "n0"], parent := [noNode, noNode, noNode],
             children := [[], [], []], rcvd := [0, 0, 0], nbrs := nodes.map neighbors }]
  actions :=
    [("node", fun s => nodes.flatMap fun n => n0 s n ++ n1 s n ++ n2 s n),
     ("Terminating", fun s => if s.pc.all (· = "Done") then [s] else [])]
  key := fun s => s!"{s.inbox}|{s.pc}|{s.parent}|{s.children}|{s.rcvd}|{s.nbrs}"

def typeOK (s : St) : Bool :=
  s.parent.all (· ≤ noNode) && s.children.all (·.all (· < 3)) &&
  nodes.all (fun n => s.nbrs[n]! = neighbors n && s.rcvd[n]! ≤ s.nbrs[n]!.length) &&
  nodes.all fun n => s.inbox[n]!.all fun m => m < 6 && s.nbrs[n]!.contains (m % 3)

/-- anc[n, m]: m is reached from n by following parent one or more times. -/
def ancestor (s : St) (n m : Nat) : Bool :=
  let rec go (k : Nat) (cur : Nat) : Bool :=
    match k with
    | 0 => false
    | k + 1 => let p := s.parent[cur]!
      p < 3 && (p = m || go k p)
  go 3 n

def ancestorProperties (s : St) : Bool :=
  !(s.pc.all (· = "Done")) ||
  ((nodes.filter (· ≠ initiator)).all (fun n => ancestor s n initiator) &&
   nodes.all fun n => !ancestor s n n)

def models : List Model :=
  [Model.ofSearch "echo" "MCEcho.tla" "MCEcho.cfg" spec
    [("TypeOK", typeOK), ("AncestorProperties", ancestorProperties)] (manifest := some 75)
    (note := "the PlusCal asserts are not checked as properties")]

end TlaExamples.Echo
