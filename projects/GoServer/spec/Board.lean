/-! # The board of n-player Go: what one move does

This is the bottom layer under GoServer's protocol. The protocol (spec/GoServer.leanfm) says when a
`PlayMove` may arrive; this file says what one move does to the board. It is the handler of one
message, so nothing interleaves inside it: share memory by communicating leaves a plain function
to specify, not a TLA+-style relation over every thread's steps. spec/Board.tla says the same in
TLA+, for comparison only; LeanFM reads and checks only this file.

The move, in words. The board is stored with a border: rows 0 and `n + 1` and columns 0 and
`n + 1` are coloured `border`, and the playable points are 1 to `n` both ways, so every playable
point has four neighbours. The stone is played at column `x`, row `y`.
1. A temporary stone, `next`, is written at (x, y). It may suffocate the other players' stones
   beside it.
2. West, east, north and south: when the neighbour holds another player's stone, search its group.
   The search visits a point: an empty point is a liberty; a stone of the group's colour not yet on
   the scratch board is marked there, joins the group, and its four neighbours are visited. A
   group with no liberty is marked dead.
3. Only when all four neighbours have been judged, on the same board, are the dead picked up and
   counted as their players' losses: picking up stones creates liberties, so nothing is picked up
   while anything is still being judged. (With three or more players this matters, and the last
   examples show a position where removing one dead group first would let another live;
   source/engine.go and its test TestDeadGroupsAreAllMarkedBeforeAnyIsRemoved follow it.)
4. The temporary stone is overwritten with the mover's colour.
5. If nothing died, the mover's neighbours of its colour have joined the placed stone. If that
   joined group has no liberty, all of it is picked up and counted against the mover: suicide. If
   something died, the play point has a liberty where it was.

The scratch board is what keeps the recursion from going round in circles: a stone is marked before
its neighbours are visited, and a marked stone is never visited again. So each search visits each
stone of its group once, and a move costs time linear in the stones of at most five groups.

What is pinned down is the result. What is left free is everything an engine does differently:
incremental liberty counts, bitboards, union-find. `Refines` says when such an engine meets this
specification. Suicide is legal. Ko, where a game has it, only makes some points illegal to play;
it does not change what a move does, so it would add a condition to `legal` and none to `play`.
Resignation, timeouts and scoring are left out here. -/

namespace GoServer.Board

/-- What a point holds, for `k` players. `next` is the temporary stone of step 1. -/
inductive Cell (k : Nat) where
  | border
  | empty
  | next
  | stone (p : Fin k)
  deriving DecidableEq, Repr, Inhabited

/-- A board with its border, as rows of cells: `b[y][x]` is column `x` of row `y`. -/
abbrev Board (k : Nat) := Array (Array (Cell k))

/-- What the board holds at column `x`, row `y`. Off the stored board reads as border. -/
def get (b : Board k) (x y : Nat) : Cell k := (b.getD y #[]).getD x .border

/-- The board with column `x`, row `y` set to `c`. -/
def put (b : Board k) (x y : Nat) (c : Cell k) : Board k := b.modify y (·.setIfInBounds x c)

/-- The scratch board: which points have already been considered. -/
abbrev Scratch := Array (Array Bool)

/-- A scratch board with nothing considered, for a board of side `n` and its border. -/
def fresh (n : Nat) : Scratch := Array.replicate (n + 2) (Array.replicate (n + 2) false)

/-- Whether column `x`, row `y` has been considered. -/
def seen (s : Scratch) (x y : Nat) : Bool := (s.getD y #[]).getD x false

/-- The scratch board with column `x`, row `y` marked considered. -/
def see (s : Scratch) (x y : Nat) : Scratch := s.modify y (·.setIfInBounds x true)

/-- The empty board of side `n`: border all round, empty inside. -/
def emptyBoard (n k : Nat) : Board k :=
  Array.ofFn fun (y : Fin (n + 2)) => Array.ofFn fun (x : Fin (n + 2)) =>
    if 1 ≤ x.val ∧ x.val ≤ n ∧ 1 ≤ y.val ∧ y.val ≤ n then .empty else .border

/-- A move: pass, or place a stone at column `x`, row `y` of the playable board (from 0). A point
off the board cannot be written. -/
inductive Move (n : Nat) where
  | pass
  | place (x y : Fin n)

/-- One position: the board, each player's losses (stones picked up), whose turn it is, and who
has passed since the last stone. -/
structure State (n k : Nat) where
  board : Board k
  losses : Array Nat
  toMove : Fin k
  passed : Array Bool
  deriving DecidableEq, Repr

variable {n k : Nat}

/-- The first position of a game of `k + 1` players. -/
def start (n k : Nat) : State n (k + 1) :=
  { board := emptyBoard n (k + 1), losses := Array.replicate (k + 1) 0, toMove := 0,
    passed := Array.replicate (k + 1) false }

/-! ## The search, with a scratch board -/

/-- What a search has found so far: the scratch board, the stones of the group, and whether it
has met an empty point. -/
structure Search where
  scratch : Scratch
  group : List (Nat × Nat)
  liberty : Bool

/-- Visit column `x`, row `y` in the search for a group of colour `col`. An empty point is a
liberty. A stone of the colour not yet considered is marked on the scratch board, joins the group,
and its four neighbours are visited. Anything else (the border, another colour, a stone already
considered) ends the search there. A chain of nested visits passes through distinct marked stones,
so it is at most `n * n` deep, plus one visit to look at a last neighbour: `fuel` bounds the depth. -/
def visit (b : Board k) (col : Cell k) : Nat → Nat → Nat → Search → Search
  | 0, _, _, s => s
  | fuel + 1, x, y, s =>
    let c := get b x y
    if c == .empty then { s with liberty := true }
    else if c != col || seen s.scratch x y then s
    else
      let s := { s with scratch := see s.scratch x y, group := (x, y) :: s.group }
      let s := visit b col fuel (x - 1) y s  -- west
      let s := visit b col fuel (x + 1) y s  -- east
      let s := visit b col fuel x (y - 1) s  -- north
      visit b col fuel x (y + 1) s           -- south

/-- Search the group at column `x`, row `y`, on the given scratch board. -/
def search (n : Nat) (b : Board k) (scratch : Scratch) (x y : Nat) : Search :=
  visit b (get b x y) (n * n + 1) x y { scratch, group := [], liberty := false }

/-- Every listed point made empty. -/
def clear (b : Board k) (pts : List (Nat × Nat)) : Board k :=
  pts.foldl (fun b (x, y) => put b x y .empty) b

/-! ## One move -/

/-- What step 2 has found so far: the scratch board, the stones marked dead, and the losses they
will cost. Nothing is picked up while judging. -/
structure Judged (k : Nat) where
  scratch : Scratch
  dead : List (Nat × Nat)
  losses : Array Nat

/-- Step 2 at the neighbour at column `x`, row `y`: when it holds another player's stone not
already considered, search its group on the board as it stands, and mark the group dead when it
has no liberty. A neighbour already considered (another neighbour of the same group) is skipped,
so no group is counted twice. -/
def judge (n : Nat) (b : Board k) (me : Fin k) (j : Judged k) (x y : Nat) : Judged k :=
  match get b x y with
  | .stone q =>
    if q == me || seen j.scratch x y then j else
    let s := search n b j.scratch x y
    if s.liberty then { j with scratch := s.scratch }
    else { scratch := s.scratch, dead := s.group ++ j.dead,
           losses := j.losses.modify q.val (· + s.group.length) }
  | _ => j

/-- The next player in turn. -/
def nextPlayer (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩

/-- Placing a stone at column `x`, row `y` of the stored board, by the five steps. -/
def place (s : State n k) (x y : Nat) : State n k :=
  let me := s.toMove
  -- 1. the temporary stone
  let b := put s.board x y .next
  -- 2. judge west, east, north and south, all on this board
  let j : Judged k := { scratch := fresh n, dead := [], losses := s.losses }
  let j := judge n b me j (x - 1) y
  let j := judge n b me j (x + 1) y
  let j := judge n b me j x (y - 1)
  let j := judge n b me j x (y + 1)
  -- 3. only then pick up the dead: picking up stones creates liberties
  let b := clear b j.dead
  -- 4. the mover's colour replaces the temporary stone
  let b := put b x y (.stone me)
  -- 5. if nothing died, the mover's joined group with no liberty is suicide
  let (b, losses) := if !j.dead.isEmpty then (b, j.losses) else
    let own := search n b (fresh n) x y
    if own.liberty then (b, j.losses)
    else (clear b own.group, j.losses.modify me.val (· + own.group.length))
  { board := b, losses, toMove := nextPlayer me, passed := Array.replicate k false }

/-- One move. A playable point (x, y) is (x + 1, y + 1) on the stored board. -/
def play (s : State n k) : Move n → State n k
  | .pass => { s with toMove := nextPlayer s.toMove, passed := s.passed.setIfInBounds s.toMove.val true }
  | .place x y => place s (x.val + 1) (y.val + 1)

/-- A move is legal when it is a pass, or places on an empty point. -/
def legal (s : State n k) : Move n → Prop
  | .pass => True
  | .place x y => get s.board (x.val + 1) (y.val + 1) = .empty

instance (s : State n k) (mv : Move n) : Decidable (legal s mv) := by
  cases mv <;> unfold legal <;> infer_instance

/-- The specification of one move: `Plays s mv s'` says the move is legal and `s'` is what it
leaves. -/
def Plays (s : State n k) (mv : Move n) (s' : State n k) : Prop := legal s mv ∧ s' = play s mv

/-! ## Laws that follow at once -/

/-- Placing on an occupied point is not a move. -/
theorem occupied_has_no_result (s s' : State n k) (x y : Fin n)
    (h : get s.board (x.val + 1) (y.val + 1) ≠ .empty) : ¬ Plays s (.place x y) s' :=
  fun hp => h hp.1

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
`MoveLawsHold`, stated and assumed nowhere. Proving them means invariants for `visit` and the
folds, which is the next proof to write. -/

/-- The playable points, as (column, row) on the stored board. -/
def points (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun y => (List.range n).map fun x => (x + 1, y + 1)

/-- Every point of the stored board, border included. -/
def allPoints (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 2)).flatMap fun y => (List.range (n + 2)).map fun x => (x, y)

/-- Every stone's group touches an empty point. -/
def valid (n : Nat) (b : Board k) : Bool :=
  (points n).all fun (x, y) => match get b x y with
    | .stone _ => (search n b (fresh n) x y).liberty
    | _ => true

/-- How many stones player `q` has on the board. -/
def stones (n : Nat) (b : Board k) (q : Fin k) : Nat :=
  (points n).countP fun (x, y) => get b x y == .stone q

/-- The five laws for one placement at column `x`, row `y` (stored coordinates) from `s`. -/
def lawsHold (s : State n k) (x y : Nat) : Bool :=
  let s' := place s x y
  let before (p : Nat × Nat) := get s.board p.1 p.2
  let after (p : Nat × Nat) := get s'.board p.1 p.2
  valid n s'.board &&
  -- the border is never captured: no point of it changes
  (allPoints n).all (fun p => (points n).contains p || after p == before p) &&
  (points n).all (fun p => p == (x, y) || after p == before p || after p == .empty) &&
  (points n).all (fun p => match after p with
    | .stone q => before p == .stone q || (p == (x, y) && q == s.toMove)
    | _ => true) &&
  (List.finRange k).all fun q =>
    let placedHere := if q == s.toMove then 1 else 0
    s'.losses.getD q.val 0 + stones n s'.board q == s.losses.getD q.val 0 + stones n s.board q + placedHere

/-- The conjecture beyond the checked sizes. -/
def MoveLawsHold : Prop :=
  ∀ (n k : Nat) (s : State n k) (x y : Fin n),
    valid n s.board = true → legal s (.place x y) → lawsHold s (x.val + 1) (y.val + 1) = true

/-- Every board of side `n` for `k` players. -/
def boards (n k : Nat) : List (Board k) :=
  let vals : List (Cell k) := .empty :: (List.finRange k).map .stone
  (points n).foldl (fun acc (x, y) => acc.flatMap fun b => vals.map fun v => put b x y v)
    [emptyBoard n k]

/-- The (position, mover, point) cases of side `n` and `k` players: how many there are, and how many
break a law. -/
def checkLaws (n k : Nat) : Nat × Nat :=
  (boards n k).foldl (fun acc b =>
    if !valid n b then acc else
    (List.finRange k).foldl (fun acc t =>
      let s : State n k := { board := b, losses := Array.replicate k 0, toMove := t,
                             passed := Array.replicate k false }
      (points n).foldl (fun (cases, breaks) (x, y) =>
        if get b x y != .empty then (cases, breaks)
        else (cases + 1, if lawsHold s x y then breaks else breaks + 1)) acc) acc) (0, 0)

-- Every valid position, mover and legal placement of each size: many cases, no law broken.
#guard checkLaws 2 2 == (200, 0)
#guard checkLaws 2 3 == (624, 0)
#guard checkLaws 2 4 == (1424, 0)
#guard checkLaws 3 2 == (89926, 0)

/-! ## The rules, on examples

Three players on a 3 by 3 board, players 0, 1 and 2; player 0 moves. A board is written as rows
of characters: `.` empty, `0` to `2` a player's stone. -/

/-- A 3 by 3 board, with its border, from three rows of characters. -/
def ofRows (rows : List String) : Board 3 :=
  (List.range 3).foldl (fun b y => (List.range 3).foldl (fun b x =>
    let c : Cell 3 := match (rows.getD y "").toList.getD x '.' with
      | '0' => .stone 0 | '1' => .stone 1 | '2' => .stone 2 | _ => .empty
    put b (x + 1) (y + 1) c) b) (emptyBoard 3 3)

/-- The position with player 0 to move. -/
def at3 (b : Board 3) : State 3 3 :=
  { board := b, losses := Array.replicate 3 0, toMove := 0, passed := Array.replicate 3 false }

/-- Player 0 places at column `x`, row `y`. -/
def go (rows : List String) (x y : Fin 3) : State 3 3 := play (at3 (ofRows rows)) (.place x y)

/-- What the result holds at column `x`, row `y` of the playable board. -/
def cellAt (s : State 3 3) (x y : Nat) : Cell 3 := get s.board (x + 1) (y + 1)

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
-- Mark first, pick up after. Player 1's group (west of the centre) and player 2's (east) touch each
-- other, and the centre is the last liberty of both. Both are judged on the same board, so both
-- are dead. Picking up west before judging east would have given player 2's group liberties and
-- let it live; engine.go does that.
#guard (go ["112", "1.2", "000"] 1 1).losses == #[0, 3, 2]
#guard cellAt (go ["112", "1.2", "000"] 1 1) 2 0 == .empty
-- The turn passes to the next player, and back to the first after the last.
#guard (play (at3 (ofRows ["...", "...", "..."])) .pass).toMove == 1
#guard (play (n := 3) { at3 (ofRows ["...", "...", "..."]) with toMove := 2 } .pass).toMove == 0

end GoServer.Board
