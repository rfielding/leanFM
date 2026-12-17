import TlaExamples.Model

/-! Transliterated from specifications/allocator of github.com/tlaplus/Examples (MIT licence):
SimpleAllocator.tla, SchedulingAllocator.tla (also as AllocatorRefinement.tla extends it) and
AllocatorImplementation.tla, with Clients = {c1, c2, c3} and Resources = {r1, r2}. Clients are 0, 1, 2;
a set of resources is a bit mask (r1 = 1, r2 = 2); a function over the clients is a list. -/

namespace TlaExamples.Allocator
open LeanFM.Inductive

def clients : List Nat := [0, 1, 2]
/-- SUBSET Resources, as masks. -/
def allMasks : List Nat := [0, 1, 2, 3]
def full : Nat := 3

def sub (a b : Nat) : Bool := a &&& b == a
def diff (a b : Nat) : Nat := a - (a &&& b)
def unionAll (l : List Nat) : Nat := l.foldl (· ||| ·) 0

/-! ### SimpleAllocator -/

structure Simple where
  unsat : List Nat
  alloc : List Nat

def available (alloc : List Nat) : Nat := diff full (unionAll alloc)

def simple : Search Simple where
  init := [⟨[0, 0, 0], [0, 0, 0]⟩]
  actions :=
    [("Request", fun s => clients.flatMap fun c => allMasks.filterMap fun S =>
        if s.unsat[c]! = 0 ∧ s.alloc[c]! = 0 ∧ S ≠ 0 then some { s with unsat := s.unsat.set c S } else none),
     ("Allocate", fun s => clients.flatMap fun c => allMasks.filterMap fun S =>
        if S ≠ 0 ∧ sub S (available s.alloc &&& s.unsat[c]!) then
          some ⟨s.unsat.set c (diff s.unsat[c]! S), s.alloc.set c (s.alloc[c]! ||| S)⟩ else none),
     ("Return", fun s => clients.flatMap fun c => allMasks.filterMap fun S =>
        if S ≠ 0 ∧ sub S s.alloc[c]! then some { s with alloc := s.alloc.set c (diff s.alloc[c]! S) }
        else none)]
  key := fun s => s!"{s.unsat}|{s.alloc}"

def mutex (alloc : List Nat) : Bool :=
  clients.all fun a => clients.all fun b => a == b || alloc[a]! &&& alloc[b]! == 0

/-! ### SchedulingAllocator -/

structure Sched where
  unsat : List Nat
  alloc : List Nat
  sched : List Nat

/-- Every ordering of a list of distinct clients (PermSeqs). -/
def perms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => [[]]
  | n + 1, l => l.flatMap fun x => (perms n (l.erase x)).map (x :: ·)

def toSchedule (unsat sched : List Nat) : List Nat :=
  clients.filter fun c => unsat[c]! ≠ 0 ∧ c ∉ sched

/-- Sched!Allocate(c, S): the new unsat, alloc and sched, for each schedule position that allows it. -/
def schedAllocate (unsat alloc sched : List Nat) (c S : Nat) : List (List Nat × List Nat × List Nat) :=
  if S ≠ 0 ∧ sub S (available alloc &&& unsat[c]!) then
    (List.range sched.length).filterMap fun i =>
      if sched[i]! = c ∧ (List.range i).all (fun j => unsat[sched[j]!]! &&& S == 0) then
        some (unsat.set c (diff unsat[c]! S), alloc.set c (alloc[c]! ||| S),
              if S = unsat[c]! then sched.eraseIdx i else sched)
      else none
  else []

def schedSchedule (unsat sched : List Nat) : List (List Nat) :=
  let t := toSchedule unsat sched
  if t.isEmpty then [] else (perms t.length t).map (sched ++ ·)

def scheduling : Search Sched where
  init := [⟨[0, 0, 0], [0, 0, 0], []⟩]
  actions :=
    [("Request", fun s => clients.flatMap fun c => allMasks.filterMap fun S =>
        if s.unsat[c]! = 0 ∧ s.alloc[c]! = 0 ∧ S ≠ 0 then some { s with unsat := s.unsat.set c S } else none),
     ("Allocate", fun s => clients.flatMap fun c => allMasks.flatMap fun S =>
        (schedAllocate s.unsat s.alloc s.sched c S).map fun (u, a, q) => ⟨u, a, q⟩),
     ("Return", fun s => clients.flatMap fun c => allMasks.filterMap fun S =>
        if S ≠ 0 ∧ sub S s.alloc[c]! then some { s with alloc := s.alloc.set c (diff s.alloc[c]! S) }
        else none),
     ("Schedule", fun s => (schedSchedule s.unsat s.sched).map fun q => { s with sched := q })]
  key := fun s => s!"{s.unsat}|{s.alloc}|{s.sched}"

def allocatorInvariant (unsat alloc sched : List Nat) : Bool :=
  let idx := List.range sched.length
  let unscheduled := clients.filter (· ∉ sched)
  let prev (i : Nat) : Nat :=
    available alloc ||| unionAll ((List.range i).map fun j => unsat[sched[j]!]! ||| alloc[sched[j]!]!) |||
      unionAll (unscheduled.map fun c => alloc[c]!)
  idx.all (fun i => unsat[sched[i]!]! ≠ 0) &&
  (toSchedule unsat sched).all (fun c => unsat[c]! ≠ 0) &&
  idx.all (fun i => (List.range i).all fun j => alloc[sched[i]!]! &&& unsat[sched[j]!]! == 0) &&
  idx.all (fun i => sub unsat[sched[i]!]! (prev i))

def schedTypeOK (s : Sched) : Bool :=
  s.unsat.all (· ≤ full) && s.alloc.all (· ≤ full) && s.sched.all (· ∈ clients)

/-! ### AllocatorImplementation -/

structure Impl where
  unsat : List Nat
  alloc : List Nat
  sched : List Nat
  requests : List Nat
  holding : List Nat
  /-- Messages in transit, sorted: [type |-> t, clt |-> c, rsrc |-> S] is `16 * t + 4 * c + S`, with
  t = 0 for "request", 1 for "allocate", 2 for "return". -/
  network : List Nat

def msg (t c S : Nat) : Nat := 16 * t + 4 * c + S
def msgType (m : Nat) : Nat := m / 16
def msgClt (m : Nat) : Nat := m % 16 / 4
def msgRsrc (m : Nat) : Nat := m % 4

def addMsg (m : Nat) (net : List Nat) : List Nat := if m ∈ net then net else (m :: net).mergeSort

def impl : Search Impl where
  init := [⟨[0, 0, 0], [0, 0, 0], [], [0, 0, 0], [0, 0, 0], []⟩]
  actions :=
    [("Request", fun s => clients.flatMap fun c => allMasks.filterMap fun S =>
        if s.requests[c]! = 0 ∧ s.holding[c]! = 0 ∧ S ≠ 0 then
          some { s with requests := s.requests.set c S, network := addMsg (msg 0 c S) s.network } else none),
     ("Allocate", fun s => clients.flatMap fun c => allMasks.flatMap fun S =>
        (schedAllocate s.unsat s.alloc s.sched c S).map fun (u, a, q) =>
          { s with unsat := u, alloc := a, sched := q, network := addMsg (msg 1 c S) s.network }),
     ("Return", fun s => clients.flatMap fun c => allMasks.filterMap fun S =>
        if S ≠ 0 ∧ sub S s.holding[c]! then
          some { s with holding := s.holding.set c (diff s.holding[c]! S),
                        network := addMsg (msg 2 c S) s.network } else none),
     ("RReq", fun s => s.network.filterMap fun m =>
        if msgType m = 0 ∧ s.alloc[msgClt m]! = 0 then
          some { s with unsat := s.unsat.set (msgClt m) (msgRsrc m), network := s.network.erase m } else none),
     ("RAlloc", fun s => s.network.filterMap fun m =>
        if msgType m = 1 then
          let c := msgClt m
          some { s with holding := s.holding.set c (s.holding[c]! ||| msgRsrc m),
                        requests := s.requests.set c (diff s.requests[c]! (msgRsrc m)),
                        network := s.network.erase m } else none),
     ("RRet", fun s => s.network.filterMap fun m =>
        if msgType m = 2 then
          let c := msgClt m
          some { s with alloc := s.alloc.set c (diff s.alloc[c]! (msgRsrc m)), network := s.network.erase m }
        else none),
     ("Schedule", fun s => (schedSchedule s.unsat s.sched).map fun q => { s with sched := q })]
  key := fun s => s!"{s.unsat}|{s.alloc}|{s.sched}|{s.requests}|{s.holding}|{s.network}"

def inTransit (s : Impl) (t c : Nat) : List Nat :=
  (s.network.filter fun m => msgType m = t ∧ msgClt m = c).map msgRsrc |>.eraseDups

def implInvariant (s : Impl) : Bool :=
  allocatorInvariant s.unsat s.alloc s.sched &&
  clients.all fun c =>
    (inTransit s 0 c).length ≤ 1 &&
    s.requests[c]! == (s.unsat[c]! ||| unionAll (inTransit s 0 c) ||| unionAll (inTransit s 1 c)) &&
    s.alloc[c]! == (s.holding[c]! ||| unionAll (inTransit s 1 c) ||| unionAll (inTransit s 2 c))

def implTypeOK (s : Impl) : Bool :=
  schedTypeOK ⟨s.unsat, s.alloc, s.sched⟩ && s.requests.all (· ≤ full) && s.holding.all (· ≤ full) &&
  s.network.all fun m => msgType m ≤ 2

def models : List Model :=
  [Model.ofSearch "allocator" "SimpleAllocator.tla" "SimpleAllocator.cfg" simple
    [("TypeInvariant", fun s => s.unsat.all (· ≤ full) && s.alloc.all (· ≤ full)),
     ("ResourceMutex", fun s => mutex s.alloc)] (manifest := some 400)
    (note := "PROPERTIES ClientsWillReturn ClientsWillObtain InfOftenSatisfied are not checked"),
   Model.ofSearch "allocator" "SchedulingAllocator.tla" "SchedulingAllocator.cfg" scheduling
    [("TypeInvariant", schedTypeOK), ("ResourceMutex", fun s => mutex s.alloc),
     ("AllocatorInvariant", fun s => allocatorInvariant s.unsat s.alloc s.sched)] (manifest := some 1690)
    (note := "PROPERTIES ClientsWillReturn InfOftenSatisfied ClientsWillObtain are not checked"),
   Model.ofSearch "allocator" "AllocatorRefinement.tla" "AllocatorRefinement.cfg" scheduling []
    (manifest := some 1690) (note := "PROPERTIES SimpleAllocator (the refinement) is not checked"),
   Model.ofSearch "allocator" "AllocatorImplementation.tla" "AllocatorImplementation.cfg" impl
    [("TypeInvariant", implTypeOK), ("ResourceMutex", fun s => mutex s.holding),
     ("Invariant", implInvariant)] (manifest := some 17701)
    (note := "PROPERTIES SchedAllocator (the refinement) is not checked")]

end TlaExamples.Allocator
