import TlaExamples.Model

/-! Transliterated from specifications/MultiCarElevator of github.com/tlaplus/Examples (MIT licence):
Elevator.tla. People and elevators (model values p1 …, e1 …) are numbered from 0; CHOOSE among
elevators takes the first in that order, as TLC does. A call [floor |-> f, direction |-> d] is
coded as `f * 2 + (1 if d = "Up")`, and a set of calls or floors is a sorted list. -/

namespace TlaExamples.MultiCarElevator
open LeanFM.Inductive

inductive Dir where
  | up | down | stationary
  deriving DecidableEq, Repr

inductive Loc where
  | floor (f : Nat)
  | elevator (e : Nat)
  deriving DecidableEq, Repr

structure Person where
  location : Loc
  destination : Nat
  waiting : Bool
  deriving DecidableEq, Repr

structure Car where
  floor : Nat
  direction : Dir
  doorsOpen : Bool
  buttonsPressed : List Nat
  deriving DecidableEq, Repr

structure St where
  persons : List Person
  calls : List Nat
  cars : List Car

def callOf (f : Nat) (d : Dir) : Nat := f * 2 + (if d = .up then 1 else 0)
def callFloor (c : Nat) : Nat := c / 2
def callDir (c : Nat) : Dir := if c % 2 = 1 then .up else .down

def ins (x : Nat) (l : List Nat) : List Nat := if l.contains x then l else (x :: l).mergeSort
def union (a b : List Nat) : List Nat := b.foldl (fun acc x => ins x acc) a

def getDistance (a b : Nat) : Nat := if a > b then a - b else b - a
def getDirection (cur dest : Nat) : Dir := if dest > cur then .up else .down

/-- Every list of length n over xs. -/
def tuples (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => xs.flatMap fun x => (tuples xs n).map (x :: ·)

structure Consts where
  persons : Nat
  elevators : Nat
  floors : Nat

def spec (k : Consts) : Search St :=
  let ps := List.range k.persons
  let es := List.range k.elevators
  let floors := List.range' 1 k.floors
  let dflt : Person := ⟨.floor 0, 0, false⟩
  let car (s : St) (e : Nat) := s.cars.getD e ⟨0, .stationary, false, []⟩
  let pst (s : St) (p : Nat) := s.persons.getD p dflt
  let canService (s : St) (e c : Nat) := (car s e).floor = callFloor c && (car s e).direction = callDir c
  let peopleWaiting (s : St) (f : Nat) (d : Dir) := ps.filter fun p =>
    let x := pst s p
    x.location = .floor f && x.waiting && getDirection f x.destination = d
  let gettingOff (s : St) (e : Nat) := ps.filter fun p =>
    (pst s p).location = .elevator e && (pst s p).destination = (car s e).floor
  let setCar (s : St) (e : Nat) (c : Car) : St := { s with cars := s.cars.set e c }
  let pickNewDestination (p : Nat) (s : St) : List St :=
    let x := pst s p
    match x.location with
    | .floor l => if !x.waiting then
        (floors.filter (· ≠ l)).map fun f => { s with persons := s.persons.set p { x with destination := f } }
      else []
    | .elevator _ => []
  let callElevator (p : Nat) (s : St) : List St :=
    let x := pst s p
    match x.location with
    | .floor l =>
      if !x.waiting && l ≠ x.destination then
        let call := callOf l (getDirection l x.destination)
        let calls := if es.any (fun e => canService s e call && (car s e).doorsOpen) then s.calls else ins call s.calls
        [{ s with calls, persons := s.persons.set p { x with waiting := true } }]
      else []
    | .elevator _ => []
  let openEnabled (s : St) (e : Nat) :=
    let c := car s e
    !c.doorsOpen && (s.calls.any (canService s e) || c.buttonsPressed.contains c.floor)
  let openDoors (e : Nat) (s : St) : List St :=
    let c := car s e
    if openEnabled s e then
      -- [floor |-> f, direction |-> "Stationary"] is no call, so removing it changes nothing
      let calls := if c.direction = .stationary then s.calls else s.calls.erase (callOf c.floor c.direction)
      [{ setCar s e { c with doorsOpen := true, buttonsPressed := c.buttonsPressed.erase c.floor } with calls }]
    else []
  let enterEnabled (s : St) (e : Nat) :=
    let c := car s e
    c.doorsOpen && c.direction ≠ .stationary && !(peopleWaiting s c.floor c.direction).isEmpty
  let enter (e : Nat) (s : St) : List St :=
    let c := car s e
    if enterEnabled s e then
      let on := peopleWaiting s c.floor c.direction
      let dests := on.map fun p => (pst s p).destination
      let persons := ps.map fun p => if on.contains p then { pst s p with location := .elevator e } else pst s p
      [{ setCar s e { c with buttonsPressed := union c.buttonsPressed dests } with persons }]
    else []
  let exitEnabled (s : St) (e : Nat) := (car s e).doorsOpen && !(gettingOff s e).isEmpty
  let exit (e : Nat) (s : St) : List St :=
    let c := car s e
    if exitEnabled s e then
      let off := gettingOff s e
      let persons := ps.map fun p =>
        if off.contains p then { pst s p with location := .floor c.floor, waiting := false } else pst s p
      [{ s with persons }]
    else []
  let close (e : Nat) (s : St) : List St :=
    let c := car s e
    if !enterEnabled s e && !exitEnabled s e && c.doorsOpen then [setCar s e { c with doorsOpen := false }] else []
  let nextFloor (c : Car) : Int := if c.direction = .up then (c.floor : Int) + 1 else (c.floor : Int) - 1
  let inFloor (i : Int) : Bool := 1 ≤ i && i ≤ (k.floors : Int)
  let move (e : Nat) (s : St) : List St :=
    let c := car s e
    if c.direction ≠ .stationary && !c.doorsOpen && !c.buttonsPressed.contains c.floor &&
        (s.calls.all fun call => !canService s e call || es.any fun e2 => e ≠ e2 && canService s e2 call) &&
        inFloor (nextFloor c) then
      [setCar s e { c with floor := (nextFloor c).toNat }]
    else []
  let stop (e : Nat) (s : St) : List St :=
    let c := car s e
    if !openEnabled s e && !c.doorsOpen && !inFloor (nextFloor c) then
      [setCar s e { c with direction := .stationary }]
    else []
  let dispatch (call : Nat) (s : St) : List St :=
    let f := callFloor call
    let d := callDir call
    let stationary := es.filter fun e => (car s e).direction = .stationary
    let approaching := es.filter fun e =>
      (car s e).direction = d && ((car s e).floor = f || getDirection (car s e).floor f = d)
    let cands := es.filter fun e => stationary.contains e || approaching.contains e
    if s.calls.contains call && !cands.isEmpty then
      let closest := (cands.find? fun e => cands.all fun e2 =>
        getDistance (car s e).floor f ≤ getDistance (car s e2).floor f).getD 0
      if stationary.contains closest then [setCar s closest { car s closest with floor := f, direction := d }]
      else [s]
    else []
  let allCalls := floors.flatMap fun f => [callOf f .up, callOf f .down]
  { init := (tuples (floors.flatMap fun l => floors.map fun d => (⟨.floor l, d, false⟩ : Person)) k.persons).flatMap
      fun persons => (tuples floors k.elevators).map fun fs =>
        ⟨persons, [], fs.map fun f => ⟨f, .stationary, false, []⟩⟩
    actions :=
      ps.map (fun p => (s!"PickNewDestination({p})", pickNewDestination p)) ++
      ps.map (fun p => (s!"CallElevator({p})", callElevator p)) ++
      es.map (fun e => (s!"OpenElevatorDoors({e})", openDoors e)) ++
      es.map (fun e => (s!"EnterElevator({e})", enter e)) ++
      es.map (fun e => (s!"ExitElevator({e})", exit e)) ++
      es.map (fun e => (s!"CloseElevatorDoors({e})", close e)) ++
      es.map (fun e => (s!"MoveElevator({e})", move e)) ++
      es.map (fun e => (s!"StopElevator({e})", stop e)) ++
      allCalls.map (fun c => (s!"DispatchElevator({c})", dispatch c))
    key := fun s => s!"{repr s.persons}|{s.calls}|{repr s.cars}" }

def invariants (k : Consts) : List (String × (St → Bool)) :=
  let ps := List.range k.persons
  let es := List.range k.elevators
  let isFloor (f : Nat) := 1 ≤ f && f ≤ k.floors
  let dflt : Person := ⟨.floor 0, 0, false⟩
  let car (s : St) (e : Nat) := s.cars.getD e ⟨0, .stationary, false, []⟩
  let pst (s : St) (p : Nat) := s.persons.getD p dflt
  [("TypeInvariant", fun s =>
      s.persons.length = k.persons && s.cars.length = k.elevators &&
      (s.persons.all fun x => isFloor x.destination && match x.location with
        | .floor f => isFloor f
        | .elevator e => e < k.elevators) &&
      (s.calls.all fun c => isFloor (callFloor c)) &&
      (s.cars.all fun c => isFloor c.floor && c.buttonsPressed.all isFloor)),
   ("SafetyInvariant", fun s =>
      (es.all fun e => (car s e).buttonsPressed.all fun f =>
        ps.any fun p => (pst s p).location = .elevator e && (pst s p).destination = f) &&
      (ps.all fun p => es.all fun e =>
        !((pst s p).location = .elevator e && (car s e).floor ≠ (pst s p).destination) ||
          (car s e).direction = getDirection (car s e).floor (pst s p).destination) &&
      (s.calls.all fun c => ps.any fun p =>
        let x := pst s p
        x.location = .floor (callFloor c) && x.waiting && getDirection (callFloor c) x.destination = callDir c))]

def model (config : String) (k : Consts) (manifest : Option Nat) (note : String := "") : Model :=
  Model.ofSearch "MultiCarElevator" "Elevator.tla" config (spec k) (invariants k) (manifest := manifest) (note := note)

def models : List Model :=
  [model "ElevatorSafetySmall.cfg" ⟨2, 2, 2⟩ (some 4122),
   model "ElevatorLivenessMedium.cfg" ⟨2, 2, 2⟩ (some 4122)
    (note := "PROPERTY TemporalInvariant (temporal) is not checked by explore"),
   { model "ElevatorLivenessLarge.cfg" ⟨2, 2, 3⟩ none
      (note := "PROPERTY TemporalInvariant (temporal) is not checked by explore") with tlc := some 50653 }]

end TlaExamples.MultiCarElevator

-- not included: ElevatorSafetyMedium.cfg: over 3,000,000 distinct states (TLC run here, stopped after two minutes), too large for explore
-- not included: ElevatorSafetyLarge.cfg: TLC takes about ten minutes (manifest) with five floors, too large for explore
