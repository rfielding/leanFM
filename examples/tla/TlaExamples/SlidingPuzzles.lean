import TlaExamples.Model

/-! Transliterated from specifications/SlidingPuzzles of github.com/tlaplus/Examples (MIT licence):
SlidingPuzzles.tla, the Klotski puzzle on a 4 by 5 board (SlidingPuzzles_anim.tla extends it with an
animation alias only). A position <<x, y>> is the number x + 4 * y; a piece is the sorted list of its
positions and the board the sorted list of its pieces, so the key is canonical. -/

namespace TlaExamples.SlidingPuzzles
open LeanFM.Inductive

def W : Int := 4
def H : Int := 5

abbrev Piece := List Nat

def pos (x y : Int) : Nat := (x + W * y).toNat

def inPos (x y : Int) : Bool := 0 ≤ x && x < W && 0 ≤ y && y < H

def allPos : List Nat := (List.range 20)

def sortPiece (p : Piece) : Piece := p.mergeSort (· ≤ ·)

def pieceLe (a b : Piece) : Bool := compare a b != .gt

def sortBoard (b : List Piece) : List Piece := b.mergeSort pieceLe

def klotski : List Piece :=
  sortBoard ([[(0, 0), (0, 1)], [(1, 0), (2, 0), (1, 1), (2, 1)], [(3, 0), (3, 1)], [(0, 2), (0, 3)],
    [(1, 2), (2, 2)], [(3, 2), (3, 3)], [(1, 3)], [(2, 3)], [(0, 4)], [(3, 4)]].map fun pc =>
      sortPiece (pc.map fun (x, y) => pos x y))

def goal : Piece := sortPiece [pos 1 3, pos 1 4, pos 2 3, pos 2 4]

def klotskiGoal (b : List Piece) : Bool := !(b.contains goal)

/-- update(e, empty) for one empty position e: the boards reached by sliding a neighbouring piece
into e. -/
def update (b : List Piece) (e : Nat) (es : List Nat) : List (List Piece) :=
  let ex : Int := (e % 4 : Nat)
  let ey : Int := (e / 4 : Nat)
  let dirs : List (Int × Int) := [(1, 0), (0, 1), (-1, 0), (0, -1)]
  dirs.filterMap fun (dx, dy) =>
    let sx := ex + dx
    let sy := ey + dy
    if !(inPos sx sy) || es.contains (pos sx sy) then none else
    match b.find? (·.contains (pos sx sy)) with
    | none => none
    | some pc =>
      let shifted : List (Int × Int) := pc.map fun q => ((q % 4 : Nat) - dx, (q / 4 : Nat) - dy)
      if !(shifted.all fun (x, y) => inPos x y) then none else
      let m := sortPiece (shifted.map fun (x, y) => pos x y)
      let rest := b.erase pc
      if rest.any (fun o => o.any m.contains) then none
      else some (sortBoard (m :: rest))

def spec : Search (List Piece) where
  init := [klotski]
  actions :=
    [("Next", fun b =>
      let used := b.flatten
      let empty := allPos.filter (!used.contains ·)
      empty.flatMap fun e => update b e empty)]
  key := fun b => toString b

def typeOK (b : List Piece) : Bool := b.all (·.all (· < 20))

def models : List Model :=
  [Model.ofSearch "SlidingPuzzles" "SlidingPuzzles.tla" "SlidingPuzzles.cfg" (result := "KlotskiGoal") spec
    [("TypeOK", typeOK), ("KlotskiGoal", klotskiGoal)],
   Model.ofSearch "SlidingPuzzles" "SlidingPuzzles_anim.tla" "SlidingPuzzles_anim.cfg" (result := "KlotskiGoal") spec
    [("TypeOK", typeOK), ("KlotskiGoal", klotskiGoal)]
    (note := "ALIAS AnimAlias changes only how TLC prints the trace; the state graph is SlidingPuzzles.tla's")]

end TlaExamples.SlidingPuzzles
