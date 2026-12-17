import TlaExamples.Model

/-! Transliterated from specifications/GameOfLife of github.com/tlaplus/Examples (MIT licence):
GameOfLife.tla with N = 4, every grid an initial state and one deterministic step. -/

namespace TlaExamples.GameOfLife
open LeanFM.Inductive

/-- The grid as a row-major list of `N * N` cells, position `(x, y)` (1-based) at `(x-1) * N + (y-1)`. -/
abbrev St := List Bool

def cell (N : Nat) (g : St) (x y : Int) : Nat :=
  if x < 1 || y < 1 || x > N || y > N then 0
  else if g[((x - 1) * N + (y - 1)).toNat]! then 1 else 0

def score (N : Nat) (g : St) (x y : Int) : Nat :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)].foldl
    (fun acc (dx, dy) => acc + cell N g (x + dx) (y + dy)) 0

def grids : Nat → List St
  | 0 => [[]]
  | n + 1 => (grids n).flatMap fun g => [false :: g, true :: g]

def step (N : Nat) (g : St) : St :=
  (List.range (N * N)).map fun (k : Nat) =>
    let x : Int := ((k / N + 1 : Nat) : Int)
    let y : Int := ((k % N + 1 : Nat) : Int)
    let sc := score N g x y
    (g[k]! && (sc = 2 || sc = 3)) || (!g[k]! && sc = 3)

def spec (N : Nat) : Search St where
  init := grids (N * N)
  actions := [("Next", fun g => [step N g])]
  key := fun g => String.ofList (g.map fun b => if b then '1' else '0')

def models : List Model :=
  [Model.ofSearch "GameOfLife" "GameOfLife.tla" "GameOfLife.cfg" (spec 4)
    [("TypeOK", fun g => g.length = 16)] (manifest := some 65536)]

end TlaExamples.GameOfLife
