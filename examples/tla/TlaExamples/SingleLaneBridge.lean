import TlaExamples.Model

/-! Transliterated from specifications/SingleLaneBridge of github.com/tlaplus/Examples (MIT licence):
SingleLaneBridge.tla as MC.tla instantiates it (CarsRight = {"r1","r2"}, CarsLeft = {"l1","l2"},
Bridge = {4,5}, Positions = 1..8). Cars are numbered: the right-going ones first. -/

namespace TlaExamples.SingleLaneBridge
open LeanFM.Inductive

structure St where
  /-- `Location[c]` for each car c. -/
  location : List Nat
  waiting : List Nat

structure Consts where
  carsRight : Nat
  carsLeft : Nat
  bridge : List Nat
  startPos : Nat
  endPos : Nat

def Consts.cars (k : Consts) : List Nat := List.range (k.carsRight + k.carsLeft)
def Consts.isRight (k : Consts) (c : Nat) : Bool := c < k.carsRight
def Consts.startBridge (k : Consts) : Nat := k.bridge.foldl min (k.bridge.headD 0)
def Consts.endBridge (k : Consts) : Nat := k.bridge.foldl max 0

def loc (s : St) (c : Nat) : Nat := s.location.getD c 0

def spec (k : Consts) : Search St :=
  let inBridge (s : St) := k.cars.filter fun c => k.bridge.contains (loc s c)
  let rMove (p : Nat) := if p > k.startPos then p - 1 else k.endPos
  let lMove (p : Nat) := if p < k.endPos then p + 1 else k.startPos
  let nextLoc (s : St) (c : Nat) := if k.isRight c then rMove (loc s c) else lMove (loc s c)
  let changeLocation (s : St) (c : Nat) : St :=
    let n := nextLoc s c
    let waiting := if (k.isRight c && n = k.endBridge + 1) || (!k.isRight c && n + 1 = k.startBridge)
      then s.waiting ++ [c] else s.waiting
    { location := s.location.set c n, waiting }
  let free (s : St) (p : Nat) := k.cars.all fun c => loc s c ≠ p
  let sameDirection (s : St) (c : Nat) := (inBridge s).all fun d => k.isRight d == k.isRight c
  let moveOutside (c : Nat) (s : St) : List St :=
    if !k.bridge.contains (nextLoc s c) then [changeLocation s c] else []
  let moveInside (c : Nat) (s : St) : List St :=
    if (inBridge s).contains c && free s (nextLoc s c) then [changeLocation s c] else []
  let enter (s : St) : List St :=
    match s.waiting with
    | [] => []
    | h :: t =>
      let t' : St := { location := s.location.set h (nextLoc s h), waiting := t }
      (if (inBridge s).isEmpty then [t'] else []) ++
      (if !(inBridge s).contains h && sameDirection s h && free s (nextLoc s h) then [t'] else [])
  -- CarsBeforeBridge, as SeqFromSet orders it (empty for the model's constants)
  let before := k.cars.filter fun c =>
    if k.isRight c then k.endPos - k.endBridge = 1 else k.startBridge - k.startPos = 1
  { init := [⟨k.cars.map (fun c => if k.isRight c then k.endPos else k.startPos), before⟩]
    actions := ("EnterBridge", enter) :: k.cars.flatMap fun c =>
      [(s!"MoveOutsideBridge({c})", moveOutside c), (s!"MoveInsideBridge({c})", moveInside c)]
    key := fun s => s!"{s.location}|{s.waiting}" }

def invariants (k : Consts) : List (String × (St → Bool)) :=
  [("Invariants", fun s =>
      let inB := k.cars.filter fun c => k.bridge.contains (loc s c)
      (k.cars.all fun a => k.cars.all fun b => !(k.bridge.contains (loc s a) && loc s a = loc s b) || a = b) &&
      inB.length < k.bridge.length + 1 &&
      !(inB.any k.isRight && inB.any (!k.isRight ·)))]

def mc : Consts := ⟨2, 2, [4, 5], 1, 8⟩

def models : List Model :=
  [Model.ofSearch "SingleLaneBridge" "MC.tla" "MC.cfg" (spec mc) (invariants mc) (manifest := some 3605)
    (note := "PROPERTY CarsInBridgeExitBridge CarsEnterBridge (temporal) is not checked by explore")]

end TlaExamples.SingleLaneBridge
