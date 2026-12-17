import TlaExamples.Model

/-! Transliterated from specifications/Disruptor of github.com/tlaplus/Examples (MIT licence):
RingBuffer.tla, Disruptor_SPMC.tla and Disruptor_MPMC.tla as MCDisruptor_SPMC.tla and
MCDisruptor_MPMC.tla bound them (MaxPublished = 10, Size = 4). Writers and readers are numbered from
0 each; a pc is `true` for "Access" and `false` for "Advance"; a slot holding NULL is `none`. -/

namespace TlaExamples.Disruptor
open LeanFM.Inductive

def size : Nat := 4
def indices : List Nat := List.range size
def maxPublished : Int := 10

/-- Insert into a sorted list without duplicates. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: ins x ys

structure Ring where
  slots : List (Option Int)
  readers : List (List Nat)
  writers : List (List Nat)

def Ring.init : Ring := ⟨indices.map fun _ => none, indices.map fun _ => [], indices.map fun _ => []⟩
def indexOf (seq : Int) : Nat := (seq % size).toNat
def Ring.write (r : Ring) (i w : Nat) (v : Int) : Ring :=
  { r with writers := r.writers.set i (ins w r.writers[i]!), slots := r.slots.set i (some v) }
def Ring.endWrite (r : Ring) (i w : Nat) : Ring := { r with writers := r.writers.set i (r.writers[i]!.erase w) }
def Ring.beginRead (r : Ring) (i rd : Nat) : Ring := { r with readers := r.readers.set i (ins rd r.readers[i]!) }
def Ring.endRead (r : Ring) (i rd : Nat) : Ring := { r with readers := r.readers.set i (r.readers[i]!.erase rd) }
def Ring.render (r : Ring) : String := s!"{r.slots}|{r.readers}|{r.writers}"

def Ring.noDataRaces (r : Ring) : Bool :=
  indices.all fun i => (r.readers[i]!.isEmpty || r.writers[i]!.isEmpty) && r.writers[i]!.length ≤ 1

def Ring.typeOk (r : Ring) (nw nr : Nat) : Bool :=
  r.readers.all (·.all (· < nr)) && r.writers.all (·.all (· < nw))

def minI (l : List Int) : Int := l.foldl min (l.headD 0)

/-! ## SPMC -/

structure Spmc where
  ring : Ring
  published : Int
  read : List Int
  pcW : List Bool
  pcR : List Bool
  consumed : List (List (Option Int))

def spmc (nr : Nat) : Search Spmc where
  init := [⟨Ring.init, -1, (List.range nr).map fun _ => -1, [false], (List.range nr).map fun _ => false,
            (List.range nr).map fun _ => []⟩]
  actions :=
    [("BeginWrite", fun s => [0].filterMap fun w =>
        let next := s.published + 1
        if minI s.read ≥ next - size ∧ !s.pcW[w]! then
          some { s with pcW := s.pcW.set w true, ring := s.ring.write (indexOf next) w next } else none),
     ("EndWrite", fun s => [0].filterMap fun w =>
        let next := s.published + 1
        if s.pcW[w]! then
          some { s with pcW := s.pcW.set w false, ring := s.ring.endWrite (indexOf next) w, published := next }
        else none),
     ("BeginRead", fun s => (List.range nr).filterMap fun r =>
        let next : Int := s.read[r]! + 1
        if s.published ≥ next ∧ !s.pcR[r]! then
          some { s with pcR := s.pcR.set r true, ring := s.ring.beginRead (indexOf next) r,
                        consumed := s.consumed.set r (s.consumed[r]! ++ [s.ring.slots[indexOf next]!]) }
        else none),
     ("EndRead", fun s => (List.range nr).filterMap fun r =>
        let next : Int := s.read[r]! + 1
        if s.pcR[r]! then
          some { s with pcR := s.pcR.set r false, ring := s.ring.endRead (indexOf next) r,
                        read := s.read.set r next } else none)]
  key := fun s => s!"{s.ring.render}|{s.published}|{s.read}|{s.pcW}|{s.pcR}|{s.consumed}"

def spmcTypeOk (nr : Nat) (s : Spmc) : Bool :=
  s.ring.typeOk 1 nr && s.consumed.all (·.all fun v => v.any (· ≥ 0))

/-! ## MPMC -/

structure Mpmc where
  ring : Ring
  nextSequence : Int
  claimed : List Int
  published : List Bool
  read : List Int
  pcW : List Bool
  pcR : List Bool
  consumed : List (List (Option Int))

def isPublished (s : Mpmc) (seq : Int) : Bool := s.published[indexOf seq]! == ((seq / size) % 2 == 0)

def mpmc (nw nr : Nat) : Search Mpmc where
  init := [⟨Ring.init, 0, (List.range nw).map fun _ => -1, indices.map fun _ => false,
            (List.range nr).map fun _ => -1, (List.range nw).map fun _ => false,
            (List.range nr).map fun _ => false, (List.range nr).map fun _ => []⟩]
  actions :=
    [("BeginWrite", fun s => (List.range nw).filterMap fun w =>
        let seq := s.nextSequence
        if minI s.read ≥ seq - size ∧ !s.pcW[w]! then
          some { s with claimed := s.claimed.set w seq, nextSequence := seq + 1, pcW := s.pcW.set w true,
                        ring := s.ring.write (indexOf seq) w seq } else none),
     ("EndWrite", fun s => (List.range nw).filterMap fun w =>
        let i := indexOf s.claimed[w]!
        if s.pcW[w]! then
          some { s with pcW := s.pcW.set w false, ring := s.ring.endWrite i w,
                        published := s.published.set i !s.published[i]! } else none),
     ("BeginRead", fun s => (List.range nr).filterMap fun r =>
        let next : Int := s.read[r]! + 1
        if isPublished s next ∧ !s.pcR[r]! then
          some { s with pcR := s.pcR.set r true, ring := s.ring.beginRead (indexOf next) r,
                        consumed := s.consumed.set r (s.consumed[r]! ++ [s.ring.slots[indexOf next]!]) }
        else none),
     ("EndRead", fun s => (List.range nr).filterMap fun r =>
        let next : Int := s.read[r]! + 1
        if s.pcR[r]! then
          some { s with pcR := s.pcR.set r false, ring := s.ring.endRead (indexOf next) r,
                        read := s.read.set r next } else none)]
  key := fun s =>
    s!"{s.ring.render}|{s.nextSequence}|{s.claimed}|{s.published}|{s.read}|{s.pcW}|{s.pcR}|{s.consumed}"

def mpmcTypeOk (nw nr : Nat) (s : Mpmc) : Bool :=
  s.ring.typeOk nw nr && s.nextSequence ≥ 0 && s.consumed.all (·.all fun v => v.any (· ≥ 0))

def models : List Model :=
  [Model.ofSearch "Disruptor" "MCDisruptor_MPMC.tla" "MCDisruptor_MPMC.cfg" (mpmc 2 3)
      [("TypeOk", mpmcTypeOk 2 3), ("NoDataRaces", fun s => s.ring.noDataRaces)]
      (constraint := fun s => s.nextSequence ≤ maxPublished) (deadlock := false) (manifest := some 112929),
   Model.ofSearch "Disruptor" "MCDisruptor_MPMC.tla" "MCDisruptor_MPMC_liveliness.cfg" (mpmc 2 2)
      [("TypeOk", mpmcTypeOk 2 2), ("NoDataRaces", fun s => s.ring.noDataRaces)]
      (constraint := fun s => s.nextSequence ≤ maxPublished) (deadlock := false) (manifest := some 14365)
      (note := "PROPERTY Liveliness (temporal) is not checked"),
   Model.ofSearch "Disruptor" "MCDisruptor_SPMC.tla" "MCDisruptor_SPMC.cfg" (spmc 3)
      [("TypeOk", spmcTypeOk 3), ("NoDataRaces", fun s => s.ring.noDataRaces)]
      (constraint := fun s => s.published < maxPublished) (deadlock := false) (manifest := some 8496)
      (note := "PROPERTY Liveliness (temporal) is not checked")]

end TlaExamples.Disruptor
