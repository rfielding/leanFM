/-! # The board of n-player Go, specified as a reasonable algorithm

This is the bottom layer under GoServer's protocol. The protocol (spec/GoServer.leanfm) says when a
`PlayMove` may arrive; this file says what one move does to the board. It is the handler of one
message, so nothing interleaves inside it: share memory by communicating leaves a plain function
to specify, not a TLA+-style relation over every thread's steps. spec/Board.tla says the same in
TLA+, for comparison only; LeanFM reads and checks only this file.

The move, in words:
1. The board has a border: an `n` by `n` board is stored as `n + 2` by `n + 2`, with the outer ring
   coloured `border`, so every playable point has exactly four neighbours.
2. A temporary stone, `next`, is written at the play point.
3. For each of the four neighbours (west, east, north, south): when it holds another player's
   stone, walk the stones of that colour connected to it, marking each on a scratch board; meeting
   an empty point means the group has a liberty. A group with no liberty is marked dead. Only when
   all four neighbours have been judged, on the same board, are the dead groups removed and counted
   as their players' losses: picking up stones creates liberties, so nothing is picked up while
   anything is still being judged. (source/engine.go removes each dead group as soon as it finds it, so
   with three or more players a later neighbour can survive by the earlier removal; it disagrees
   with this rule, and the example at the end shows a position where it does.)
4. The temporary stone is overwritten with the mover's colour.
5. If nothing died, the mover's group is walked from the play point. It has joined every
   neighbouring group of the mover's colour; if it has no liberty, all of it is removed and counted
   as the mover's losses: suicide. If something died, the play point has a liberty where it was. Each walk visits each stone of its group once, so a move costs
time linear in the stones of at most five groups: at most O(n^2), usually far less.

What is pinned down is the result. What is left free is everything an engine does differently:
incremental liberty counts, bitboards, union-find. `Refines` says when such an engine meets this
specification. Suicide is legal. Ko, where a game has it, only makes some points illegal to play;
it does not change what a move does, so it would add a condition to `legal` and none to `play`.
Resignation, timeouts and scoring are left out here. -/

namespace GoServer.Board

/-- What a point holds, for `k` players. `next` is the temporary stone of step 2. -/
inductive Cell (k : Nat) where
  | border
  | empty
  | next
  | stone (p : Fin k)
  deriving DecidableEq, Repr, Inhabited

/-- The side of the stored board: the playable `n` plus the border on each side. -/
def width (n : Nat) : Nat := n + 2

/-- The index of the playable point at column `x`, row `y` (both from 0), inside the border. -/
def idx (n : Nat) (x y : Fin n) : Nat := (y.val + 1) * width n + (x.val + 1)

/-- A move: pass, or place a stone at column `x`, row `y`. A point off the board cannot be written. -/
inductive Move (n : Nat) where
  | pass
  | place (x y : Fin n)

/-- One position: the bordered board, each player's losses (stones removed), whose turn it is, and
who has passed since the last stone. -/
structure State (n k : Nat) where
  board : Array (Cell k)
  losses : Array Nat
  toMove : Fin k
  passed : Array Bool
  deriving DecidableEq, Repr

variable {n k : Nat}

/-- The empty board: border on the outer ring, empty inside. -/
def emptyBoard (n k : Nat) : Array (Cell k) :=
  Array.ofFn fun (i : Fin (width n * width n)) =>
    let x := i.val % width n
    let y := i.val / width n
    if 1 ≤ x && x ≤ n && 1 ≤ y && y ≤ n then .empty else .border

/-- The first position of a game of `k + 1` players. -/
def start (n k : Nat) : State n (k + 1) :=
  { board := emptyBoard n (k + 1), losses := Array.replicate (k + 1) 0, toMove := 0,
    passed := Array.replicate (k + 1) false }

/-- The four neighbours of a point, in the engine's order: west, east, north, south. -/
def neighbours (n : Nat) (i : Nat) : List Nat := [i - 1, i + 1, i - width n, i + width n]

/-! ## The walk, with a scratch board -/

/-- What a walk finds: the points of the group, whether it touched an empty point, and the scratch
board as the walk left it. -/
structure Walked where
  group : List Nat
  liberty : Bool
  scratch : Array Nat

/-- Walk the group of colour `col`, from the points on `stack`. The scratch board holds a stamp per
point: a point is visited in this walk when its stamp is `stamp`. A point is stamped as it is pushed,
so it is pushed at most once; only stones are pushed, and stones sit only on the `n * n` playable
points, so each visit uses one unit of fuel and `n * n` is enough. -/
def walkFrom (n : Nat) (b : Array (Cell k)) (col : Cell k) (stamp : Nat) :
    Nat → List Nat → Walked → Walked
  | 0, _, w => w
  | _, [], w => w
  | fuel + 1, i :: stack, w =>
    let step := fun (acc : List Nat × Walked) (j : Nat) =>
      let (st, w) := acc
      let c := b.getD j .border
      if c == .empty then (st, { w with liberty := true })
      else if c == col && w.scratch.getD j 0 != stamp then
        (j :: st, { w with scratch := w.scratch.setIfInBounds j stamp })
      else (st, w)
    let (stack, w) := (neighbours n i).foldl step (stack, { w with group := i :: w.group })
    walkFrom n b col stamp fuel stack w

/-- Walk the group at `p` with a fresh stamp on the given scratch board. -/
def walk (n : Nat) (b : Array (Cell k)) (scratch : Array Nat) (stamp p : Nat) : Walked :=
  walkFrom n b (b.getD p .border) stamp (n * n) [p]
    { group := [], liberty := false, scratch := scratch.setIfInBounds p stamp }

/-- Every point in the list made empty. -/
def clear (b : Array (Cell k)) (pts : List Nat) : Array (Cell k) :=
  pts.foldl (fun b i => b.setIfInBounds i .empty) b

/-! ## One move -/

/-- What step 3 has found so far: the points marked dead, the losses they will cost, and the scratch
board. Nothing is removed while marking. -/
structure Marks (k : Nat) where
  dead : List Nat
  losses : Array Nat
  scratch : Array Nat
  stamp : Nat

/-- Step 3a at one neighbour `j`: when it holds another player's stone not already walked in this
move, walk its group on the board as it stands, and mark the group dead when it has no liberty. A
neighbour already walked (another neighbour of the same group) is skipped, so no group is counted
twice. -/
def mark (n : Nat) (b : Array (Cell k)) (me : Fin k) (w : Marks k) (j : Nat) : Marks k :=
  match b.getD j .border with
  | .stone q =>
    if q == me || w.scratch.getD j 0 != 0 then w else
    let r := walk n b w.scratch (w.stamp + 1) j
    if r.liberty then { w with scratch := r.scratch, stamp := w.stamp + 1 }
    else { dead := r.group ++ w.dead, losses := w.losses.modify q.val (· + r.group.length),
           scratch := r.scratch, stamp := w.stamp + 1 }
  | _ => w

/-- The next player in turn. -/
def nextPlayer (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩

/-- Placing a stone at `m`, by the five steps. -/
def place (s : State n k) (m : Nat) : State n k :=
  let me := s.toMove
  -- 2. the temporary stone, and a scratch board for the move
  let b := s.board.setIfInBounds m .next
  let w : Marks k :=
    { dead := [], losses := s.losses, scratch := Array.replicate s.board.size 0, stamp := 0 }
  -- 3a. each neighbouring group of another player without a liberty is
  -- marked dead, all on the same board: nothing is removed until all four
  -- neighbours are judged
  let w := (neighbours n m).foldl (mark n b me) w
  -- 3b. only then are the dead removed
  let b := clear b w.dead
  -- 4. the mover's colour replaces the temporary stone
  let b := b.setIfInBounds m (.stone me)
  -- 5. if nothing died, the mover's neighbours of its colour have joined
  -- the placed stone; if that group has no liberty, it is all removed:
  -- suicide. A capture leaves the play point a liberty.
  let (b, losses) := if !w.dead.isEmpty then (b, w.losses) else
    let own := walk n b w.scratch (w.stamp + 1) m
    if own.liberty then (b, w.losses)
    else (clear b own.group, w.losses.modify me.val (· + own.group.length))
  { board := b, losses, toMove := nextPlayer me, passed := Array.replicate k false }

/-- One move. -/
def play (s : State n k) : Move n → State n k
  | .pass => { s with toMove := nextPlayer s.toMove, passed := s.passed.setIfInBounds s.toMove.val true }
  | .place x y => place s (idx n x y)

/-- A move is legal when it is a pass, or places on an empty point. -/
def legal (s : State n k) : Move n → Prop
  | .pass => True
  | .place x y => s.board.getD (idx n x y) .border = .empty

instance (s : State n k) (mv : Move n) : Decidable (legal s mv) := by
  cases mv <;> unfold legal <;> infer_instance

/-- The specification of one move: `Plays s mv s'` says the move is legal and `s'` is what it
leaves. -/
def Plays (s : State n k) (mv : Move n) (s' : State n k) : Prop := legal s mv ∧ s' = play s mv

/-! ## Laws that follow at once -/

/-- Placing on an occupied point is not a move. -/
theorem occupied_has_no_result (s s' : State n k) (x y : Fin n)
    (h : s.board.getD (idx n x y) .border ≠ .empty) : ¬ Plays s (.place x y) s' := fun hp => h hp.1

/-- Passing leaves the board as it was. -/
theorem pass_keeps_board (s s' : State n k) (h : Plays s .pass s') : s'.board = s.board := by
  rw [h.2]; rfl

/-- The result is pinned down: two results of the same move are the same position. -/
theorem deterministic (s s₁ s₂ : State n k) (mv : Move n) (h₁ : Plays s mv s₁) (h₂ : Plays s mv s₂) :
    s₁ = s₂ := h₁.2.trans h₂.2.symm

/-- Not vacuous: every legal move has a result. A specification nothing can meet passes every check
for free, as `(always (implies a b))` does when `a` cannot happen. -/
theorem not_vacuous (s : State n k) (mv : Move n) (h : legal s mv) : ∃ s', Plays s mv s' :=
  ⟨play s mv, h, rfl⟩

/-! ## Refinement: when a fast engine meets the specification

An engine has its own state `E` (packed cells, hashes, liberty counts) and its own step. It refines
the specification when an abstraction function reads its states as positions, and three things hold:
it starts where a game starts, it refuses no legal move, and every move it accepts is a `Plays` step
of what it reads as. Without the second, an engine that accepts nothing would refine anything. For
the Go engine this is checked on logs, not proved: each logged (before, move, after) is read as
positions and held to `Plays`. -/

structure Refines {E : Type} (abs : E → State n (k + 1)) (init : E) (step : E → Move n → E)
    (accepts : E → Move n → Prop) : Prop where
  starts : abs init = start n k
  refusesNone : ∀ e mv, legal (abs e) mv → accepts e mv
  steps : ∀ e mv, accepts e mv → Plays (abs e) mv (abs (step e mv))

/-- The specification refines itself, read through the identity. -/
theorem play_refines : Refines (n := n) (k := k) id (start n k) play legal :=
  ⟨rfl, fun _ _ h => h, fun _ _ h => ⟨h, rfl⟩⟩

/-- An engine that accepts no move does not refine it: passing is always legal. -/
theorem refusing_fails : ¬ Refines (n := n) (k := k) id (start n k) play (fun _ _ => False) :=
  fun r => r.refusesNone (start n k) .pass trivial

/-! ## The laws on boards, checked exhaustively on small boards

Five facts about one move, for every position with every stone's group touching an empty point,
every mover and every legal placement:
* the result is valid too: every stone's group touches an empty point;
* the border is never captured: no border point changes;
* the frame: a point other than the play point changes only by losing a stone;
* no stone appears except the mover's, at the play point;
* each player's losses grow by exactly the stones of theirs that left the board.

They are checked by evaluation (`#guard`) for every such case of the sizes below, and the cases are
counted, so zero failures is not zero cases. That is exhaustive testing, trusted as compiled code
is: its standing is tested, not proved. Beyond these sizes the facts are a conjecture,
`MoveLawsHold`, stated and assumed nowhere. Proving them means loop invariants for `walkFrom` and
the folds, which is the next proof to write. -/

/-- The playable points. -/
def points (n : Nat) : List Nat :=
  (List.finRange n).flatMap fun y => (List.finRange n).map fun x => idx n x y

/-- Every stone's group touches an empty point. -/
def valid (n : Nat) (b : Array (Cell k)) : Bool :=
  (points n).all fun i => match b.getD i .border with
    | .stone _ => (walk n b (Array.replicate b.size 0) 1 i).liberty
    | _ => true

/-- How many stones player `q` has on the board. -/
def stones (n : Nat) (b : Array (Cell k)) (q : Fin k) : Nat :=
  (points n).countP fun i => b.getD i .border == .stone q

/-- The five laws for one placement at `m` from `s`. -/
def lawsHold (s : State n k) (m : Nat) : Bool :=
  let s' := place s m
  valid n s'.board &&
  -- the border is never captured: no point of it changes, and the board keeps its size
  s'.board.size == s.board.size &&
  (List.range s.board.size).all (fun i => (points n).contains i ||
                                          s'.board.getD i .border == s.board.getD i .border) &&
  (points n).all (fun i => i == m || s'.board.getD i .border == s.board.getD i .border ||
                            s'.board.getD i .border == .empty) &&
  (points n).all (fun i => match s'.board.getD i .border with
    | .stone q => s.board.getD i .border == .stone q || (i == m && q == s.toMove)
    | _ => true) &&
  (List.finRange k).all fun q =>
    let placedHere := if q == s.toMove then 1 else 0
    s'.losses.getD q.val 0 + stones n s'.board q == s.losses.getD q.val 0 + stones n s.board q + placedHere

/-- The conjecture beyond the checked sizes. -/
def MoveLawsHold : Prop :=
  ∀ (n k : Nat) (s : State n k) (x y : Fin n),
    valid n s.board = true → legal s (.place x y) → lawsHold s (idx n x y) = true

/-- Every bordered board of side `n` for `k` players. -/
def boards (n k : Nat) : List (Array (Cell k)) :=
  let vals : List (Cell k) := .empty :: (List.finRange k).map .stone
  (points n).foldl (fun acc i => acc.flatMap fun b => vals.map fun v => b.setIfInBounds i v)
    [emptyBoard n k]

/-- The (position, mover, point) cases of side `n` and `k` players: how many there are, and how many
break a law. -/
def checkLaws (n k : Nat) : Nat × Nat :=
  (boards n k).foldl (fun acc b =>
    if !valid n b then acc else
    (List.finRange k).foldl (fun acc t =>
      let s : State n k := { board := b, losses := Array.replicate k 0, toMove := t,
                             passed := Array.replicate k false }
      (points n).foldl (fun (cases, breaks) m =>
        if b.getD m .border != .empty then (cases, breaks)
        else (cases + 1, if lawsHold s m then breaks else breaks + 1)) acc) acc) (0, 0)

-- Every valid position, mover and legal placement of each size: many cases, no law broken.
#guard checkLaws 2 2 == (200, 0)
#guard checkLaws 2 3 == (624, 0)
#guard checkLaws 2 4 == (1424, 0)
#guard checkLaws 3 2 == (89926, 0)

/-! ## The rules, on examples

Three players on a 3 by 3 board, players 0, 1 and 2; player 0 moves. A board is written as rows
of characters: `.` empty, `0` to `2` a player's stone. -/

/-- A 3 by 3 board, bordered, from three rows of characters. -/
def ofRows (rows : List String) : Array (Cell 3) :=
  (List.finRange 3).foldl (fun b y => (List.finRange 3).foldl (fun b x =>
    let c : Cell 3 := match (rows.getD y.val "").toList.getD x.val '.' with
      | '0' => .stone 0 | '1' => .stone 1 | '2' => .stone 2 | _ => .empty
    b.setIfInBounds (idx 3 x y) c) b) (emptyBoard 3 3)

/-- The position with player 0 to move. -/
def at3 (b : Array (Cell 3)) : State 3 3 :=
  { board := b, losses := Array.replicate 3 0, toMove := 0, passed := Array.replicate 3 false }

/-- Player 0 places at column `x`, row `y`. -/
def go (rows : List String) (x y : Fin 3) : State 3 3 := play (at3 (ofRows rows)) (.place x y)

/-- What the result holds at column `x`, row `y`. -/
def cellAt (s : State 3 3) (x y : Fin 3) : Cell 3 := s.board.getD (idx 3 x y) .border

-- Player 0 fills player 1's last liberty at column 1, row 0: the stone in the corner is captured.
#guard cellAt (go ["1..", "0..", "..."] 1 0) 0 0 == .empty
#guard (go ["1..", "0..", "..."] 1 0).losses == #[0, 1, 0]
-- Suicide is legal and costs the mover: player 0 plays into a corner held by players 1 and 2.
#guard cellAt (go [".1.", "2..", "..."] 0 0) 0 0 == .empty
#guard (go [".1.", "2..", "..."] 0 0).losses == #[1, 0, 0]
-- A capture comes first: the stone placed in the corner has no empty neighbour, but it captures
-- both of player 1's stones, so it stays.
#guard cellAt (go [".10", "10.", "0.."] 0 0) 0 0 == .stone 0
#guard (go [".10", "10.", "0.."] 0 0).losses == #[0, 2, 0]
-- With three players, one move can capture two players' stones.
#guard (go ["1.2", "0.0", "..."] 1 0).losses == #[0, 1, 1]
-- Mark first, remove after. Player 1's group (west of the centre) and player 2's (east) touch each
-- other, and the centre is the last liberty of both. Both are judged on the same board, so both are
-- dead. Removing west before judging east would have freed points beside player 2's group and let
-- it live; engine.go does that.
#guard (go ["112", "1.2", "000"] 1 1).losses == #[0, 3, 2]
#guard cellAt (go ["112", "1.2", "000"] 1 1) 2 0 == .empty
-- The turn passes to the next player, and back to the first after the last.
#guard (play (at3 (ofRows ["...", "...", "..."])) .pass).toMove == 1
#guard (play (n := 3) { at3 (ofRows ["...", "...", "..."]) with toMove := 2 } .pass).toMove == 0

end GoServer.Board
