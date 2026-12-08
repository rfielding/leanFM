import LeanFM.Session.HandlerCtl

/-! # The board of n-player Go: what one move does

This is the bottom layer under GoServer's protocol. The protocol (spec/GoServer.leanfm) says when a
`PlayMove` may arrive; this file says what one move does to the board. It is the handler of one
message, so nothing interleaves inside it: share memory by communicating leaves a plain function
to specify, not a TLA+-style relation over every thread's steps. spec/Board.tla says the same in
TLA+, for comparison only; LeanFM reads only this file, and `make tlc` checks that TLC's counts on
the TLA+ agree with `explore2`'s.

The move, in words. The board is stored with a border: rows 0 and `n + 1` and columns 0 and
`n + 1` are coloured `border`, and the playable points are 1 to `n` both ways, so every playable
point has four neighbours. The stone is played at column `x`, row `y`.
1. A temporary stone, `next`, is written at (x, y). It may suffocate the other players' stones
   beside it.
2. West, east, north and south: when the neighbour holds another player's stone, search its group.
   The search visits a point: an empty point is a liberty; a stone of the group's colour not yet on
   the scratch board is marked there, joins the group, and its four neighbours are visited. A
   group with no liberty is marked dead.
3. Only when all four neighbours have been checked, on the same board, are the dead groups
   removed and counted as their players' losses: removing stones creates liberties, so nothing is
   removed until every dead group is marked. With three or more players this matters: the last
   examples show a position where removing one dead group first would let another live.
4. The temporary stone is overwritten with our colour.
5. If nothing was captured, our neighbouring stones have joined the placed stone into one group.
   If that group has no liberty, all of it is removed and counted as our losses: suicide. If
   something was captured, the placed stone has a liberty where it was.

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

/-- One position: the board, each player's losses (stones captured), whose turn it is, and who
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
will cost. Nothing is removed while marking. -/
structure Marks (k : Nat) where
  scratch : Scratch
  dead : List (Nat × Nat)
  losses : Array Nat

/-- Step 2 at the neighbour at column `x`, row `y`: when it holds another player's stone not
already considered, search its group on the board as it stands, and mark the group dead when it
has no liberty. A neighbour already considered (another neighbour of the same group) is skipped,
so no group is counted twice. -/
def markDead (n : Nat) (b : Board k) (me : Fin k) (j : Marks k) (x y : Nat) : Marks k :=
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
  -- 2. mark dead groups west, east, north and south, all on this board
  let j : Marks k := { scratch := fresh n, dead := [], losses := s.losses }
  let j := markDead n b me j (x - 1) y
  let j := markDead n b me j (x + 1) y
  let j := markDead n b me j x (y - 1)
  let j := markDead n b me j x (y + 1)
  -- 3. only then remove the dead: removing stones creates liberties
  let b := clear b j.dead
  -- 4. our colour replaces the temporary stone
  let b := put b x y (.stone me)
  -- 5. if nothing was captured, our group with no liberty is suicide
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

/-- A board of side `n`, with its border, from `n` rows of characters. -/
def boardOf (n : Nat) (rows : List String) : Board 3 :=
  (List.range n).foldl (fun b y => (List.range n).foldl (fun b x =>
    let c : Cell 3 := match (rows.getD y "").toList.getD x '.' with
      | '0' => .stone 0 | '1' => .stone 1 | '2' => .stone 2 | _ => .empty
    put b (x + 1) (y + 1) c) b) (emptyBoard n 3)

/-- A 3 by 3 board, with its border, from three rows of characters. -/
def ofRows (rows : List String) : Board 3 := boardOf 3 rows

/-- The position with player 0 to move. -/
def at3 (b : Board 3) : State 3 3 :=
  { board := b, losses := Array.replicate 3 0, toMove := 0, passed := Array.replicate 3 false }

/-- Player 0 places at column `x`, row `y`. -/
def go (rows : List String) (x y : Fin 3) : State 3 3 := play (at3 (ofRows rows)) (.place x y)

/-- What the result holds at column `x`, row `y` of the playable board. -/
def cellAt (s : State 3 3) (x y : Nat) : Cell 3 := get s.board (x + 1) (y + 1)

-- Player 0 fills player 1's last liberty at column 1, row 0: the stone in the corner is captured
-- (OpenSpec play-move-p, scenario "The stone in the corner is captured").
#guard cellAt (go ["1..", "0..", "..."] 1 0) 0 0 == .empty
#guard (go ["1..", "0..", "..."] 1 0).losses == #[0, 1, 0]
-- Suicide is legal and costs the mover: player 0 plays into a corner held by players 1 and 2
-- (scenario "A stone played into a held corner is removed").
#guard cellAt (go [".1.", "2..", "..."] 0 0) 0 0 == .empty
#guard (go [".1.", "2..", "..."] 0 0).losses == #[1, 0, 0]
-- A capture comes first: the stone placed in the corner has no empty neighbour, but it captures
-- both of player 1's stones, so it stays (scenario "The placed stone captures and stays").
#guard cellAt (go [".10", "10.", "0.."] 0 0) 0 0 == .stone 0
#guard (go [".10", "10.", "0.."] 0 0).losses == #[0, 2, 0]
-- With three players, one move can capture two players' stones (scenario "Two groups are captured
-- at once").
#guard (go ["1.2", "0.0", "..."] 1 0).losses == #[0, 1, 1]
-- Mark dead first, remove after. Player 1's group (west of the centre) and player 2's (east) touch
-- each other, and the centre is the last liberty of both. Both are checked on the same board, so
-- both are marked dead. Removing west before checking east would have given player 2's group
-- liberties and let it live (scenario "Two touching groups both die").
#guard (go ["112", "1.2", "000"] 1 1).losses == #[0, 3, 2]
#guard cellAt (go ["112", "1.2", "000"] 1 1) 2 0 == .empty
-- The turn passes to the next player, and back to the first after the last (scenario "A pass by
-- player 2 gives the turn to player 0").
#guard (play (at3 (ofRows ["...", "...", "..."])) .pass).toMove == 1
#guard (play (n := 3) { at3 (ofRows ["...", "...", "..."]) with toMove := 2 } .pass).toMove == 0

/-! ## The handler of `PlayMove`: the protocol's message bound to the board's action

`spec/Session.lean`'s protocol `PlayMoveP` orders the messages: `PlayMove` from Person to Server,
answered by `MovePlayed` or `RequestRejected`; a played move is also told to the watchers,
`MoveNotice` from Server to Watcher. What the Server does with it is this handler, and the protocol
names it (SelfHosting clause `selfhost.session.handler-binding`):

    m: PlayMove from Person to Server route "POST /api/play_move"
       handled by GoServer.Board.onPlayMove;

`make spec-check` elaborates this file before the protocol and checks the binding: `PlayMoveIn`'s
fields are fields of `PlayMove`, `played` and `rejected` end `MovePlayed` and `RequestRejected`, and
the outgoing constructor `moveNotice` ends `MoveNotice`.
The protocol keeps the order and is checked by CTL with no board in its states; the handler keeps
the board and is checked one message at a time. A resignation is the game's, not the board's, so
this handler covers `place` and `pass`. -/

/-- The fields of `PlayMove` the board reads (`spec/Session.lean`): `kind` is "place" or
"pass", and `x`, `y` count from 0. -/
structure PlayMoveIn where
  kind : String
  x : Nat
  y : Nat

/-- What the Server answers: `MovePlayed` or `RequestRejected`. -/
inductive Reply where
  | played
  | rejected (reason : String)
  deriving DecidableEq, Repr

/-- What the watchers are told: `MoveNotice`, a hint to fetch the game's state. -/
inductive Notice where
  | moveNotice
  deriving DecidableEq, Repr

/-- The board move a `PlayMove` names, if it names one on this board. -/
def decode (m : PlayMoveIn) : Option (Move n) :=
  if m.kind == "pass" then some .pass
  else if m.kind == "place" then
    if hx : m.x < n then if hy : m.y < n then some (.place ⟨m.x, hx⟩ ⟨m.y, hy⟩) else none else none
  else none

/-- The action of `PlayMove`, in TLA+'s vocabulary (LeanFM clause `selfhost.session.handler-library`):
enabled when the message names a move on this board and the move is legal; then the move is
played and `MovePlayed` sent. -/
def doPlay : LeanFM.Session.Action (State n k) PlayMoveIn Reply := fun s m => do
  let mv ← decode (n := n) m
  guard (legal s mv)
  pure (play s mv, .played)

/-- Why a message `doPlay` does not take is refused. -/
def refusal (_ : State n k) (m : PlayMoveIn) : Reply :=
  if (decode (n := n) m).isNone then .rejected "not a move on this board"
  else .rejected "point is occupied"

/-- The handler: `doPlay` when it is enabled, the watchers told; otherwise the position kept and
the refusal sent, to no one else. -/
def onPlayMove : State n k → PlayMoveIn → State n k × Reply × List Notice :=
  LeanFM.Session.handler (doPlay.sending fun _ _ _ => [.moveNotice])
    (LeanFM.Session.quietly refusal)

/-- The handler as a TLA-style action over (s, message, s', reply), whatever it tells the watchers. -/
def HandlePlayMove (s : State n k) (m : PlayMoveIn) (s' : State n k) (r : Reply) : Prop :=
  ∃ out, onPlayMove s m = (s', r, out)

/-- A law of the handler: every `MovePlayed` is a step of the specification. -/
theorem played_is_plays (s s' : State n k) (m : PlayMoveIn) (h : HandlePlayMove s m s' .played) :
    ∃ mv, Plays s mv s' := by
  obtain ⟨out, h⟩ := h
  rcases LeanFM.Session.handler_cases _ _ s s' m _ h with h | ⟨_, _, h⟩
  · unfold LeanFM.Session.Action.sending doPlay at h
    cases e : decode (n := n) m with
    | none => simp [e] at h
    | some mv =>
      by_cases hl : legal s mv
      · simp [e, hl, guard, failure] at h
        exact ⟨mv, hl, h.1.symm⟩
      · simp [e, hl, guard, failure] at h
  · unfold LeanFM.Session.quietly refusal at h
    split at h <;> simp at h

/-- A law of the handler: a `RequestRejected` leaves the state as it was. -/
theorem rejected_keeps_state (s s' : State n k) (m : PlayMoveIn) (why : String)
    (h : HandlePlayMove s m s' (.rejected why)) : s' = s := by
  obtain ⟨out, h⟩ := h
  rcases LeanFM.Session.handler_cases _ _ s s' m _ h with h | ⟨_, h, _⟩
  · unfold LeanFM.Session.Action.sending doPlay at h
    cases e : decode (n := n) m with
    | none => simp [e] at h
    | some mv => by_cases hl : legal s mv <;> simp [e, hl, guard, failure] at h
  · exact h

/-- A law of the handler: a move `doPlay` does not take tells the watchers nothing. -/
theorem refused_sends_nothing (s : State n k) (m : PlayMoveIn) (h : doPlay s m = none) :
    (onPlayMove s m).2.2 = [] :=
  LeanFM.Session.handler_refused_sends_nothing _ _ _ s m h

-- A place on an empty point is played; on an occupied point, or off the board, it is rejected
-- (scenario "The occupied centre is refused").
#guard (onPlayMove (at3 (ofRows ["...", "...", "..."])) { kind := "place", x := 1, y := 1 }).2.1
  == .played
#guard (onPlayMove (at3 (ofRows ["...", ".1.", "..."])) { kind := "place", x := 1, y := 1 }).2.1
  == .rejected "point is occupied"
#guard (onPlayMove (at3 (ofRows ["...", "...", "..."])) { kind := "place", x := 3, y := 0 }).2.1
  == .rejected "not a move on this board"
-- A played move tells the watchers; a refused one tells no one (scenario "The occupied centre is
-- refused")
#guard (onPlayMove (at3 (ofRows ["...", "...", "..."])) { kind := "place", x := 1, y := 1 }).2.2
  == [.moveNotice]
#guard (onPlayMove (at3 (ofRows ["...", ".1.", "..."])) { kind := "place", x := 1, y := 1 }).2.2
  == []

/-! ## The rules as OpenSpec scenarios

openspec/specs/play-move-p/spec.md states each rule above as a scenario in plain words: a GIVEN
position, a `PlayMove` with its fields, the reply, and the position after. scripts/scenario_check.py
decides each one by running `onPlayMove` (clause `selfhost.requirements.openspec.handler-scenarios`,
GoServer requirement "the board rules are OpenSpec scenarios decided by the handler"). It finds the two
functions below by name in the handler's namespace: `scenarioState` reads the GIVEN step's text, and
`scenarioShow` renders a position as the lines a THEN step's position is compared with, word by word.

A position is written after a colon: `player N to move`, then the rows from the top, as many rows
as each row has points (the board's side, so one spec holds 3 by 3 and 5 by 5 scenarios), each of
`.` and digits, and optionally `losses a b c` (all 0 when left out). Anything else reads as no
position, which the check reports as a scenario it cannot decide. The side is a constant of the
scenario, as N is of a TLC model: `scenarioState` answers it with the position, as a dependent pair,
and `onPlayMove` and `scenarioShow` work for every side. -/

/-- One row of a written position of side `n`: `n` points, `.` empty or a player's digit. -/
def rowOk (n : Nat) (r : String) : Bool :=
  r.length == n && r.all fun c => c == '.' || c == '0' || c == '1' || c == '2'

/-- The words of a text, split at spaces, tabs and line breaks. -/
def wordsOf (t : String) : List String :=
  (((t.replace "\n" " ").replace "\t" " ").splitOn " ").filter (!·.isEmpty)

/-- The side and the position a scenario's GIVEN step writes after its colon, if it writes one. -/
def scenarioState (text : String) : Option ((n : Nat) × State n 3) :=
  match wordsOf (":".intercalate ((text.splitOn ":").drop 1)) with
  | "player" :: p :: "to" :: "move" :: rest =>
    let rows := rest.takeWhile (· != "losses")
    let n := rows.length
    let losses : Option (Array Nat) := match rest.drop n with
      | [] => some (Array.replicate 3 0)
      | ["losses", a, b, c] => [a, b, c].mapM String.toNat? |>.map List.toArray
      | _ => none
    match p.toNat?, losses with
    | some t, some ls =>
      if h : t < 3 then
        if n ≥ 1 && rows.all (rowOk n) then
          some ⟨n, { board := boardOf n rows, losses := ls, toMove := ⟨t, h⟩,
                     passed := Array.replicate 3 false }⟩
        else none
      else none
    | _, _ => none
  | _ => none

/-- A position as a scenario writes it: whose move, the rows, and the losses. -/
def scenarioShow (s : State n 3) : List String :=
  let pt (x y : Nat) : Char := match get s.board (x + 1) (y + 1) with
    | .stone p => Char.ofNat (48 + p.val)
    | _ => '.'
  [s!"player {s.toMove.val} to move"] ++
    (List.range n).map (fun y => String.ofList ((List.range n).map (pt · y))) ++
    ["losses " ++ " ".intercalate (s.losses.toList.map toString)]

-- What scenarioShow writes, scenarioState reads back, with its side; a malformed position reads
-- as none.
#guard let s := go ["112", "1.2", "000"] 1 1
  scenarioState (":\n" ++ "\n".intercalate (scenarioShow s)) == some ⟨3, s⟩
#guard scenarioShow (go ["1..", "0..", "..."] 1 0) == ["player 1 to move", ".0.", "0..", "...", "losses 0 1 0"]
#guard (scenarioState "the position: player 0 to move 1.. 0.. ...").map (·.2.board) == some (ofRows ["1..", "0..", "..."])
#guard (scenarioState "the position: player 0 to move ..... .1... ..... ..... .....").map (·.1) == some 5
#guard (scenarioState "the position: player 3 to move ... ... ...").isNone
#guard (scenarioState "the position: player 0 to move ... .x. ...").isNone
#guard (scenarioState "the position: player 0 to move ... .... ...").isNone
#guard (scenarioState "the position: player 0 to move ... ...").isNone
#guard (scenarioState "player 0 to move ... ... ...").isNone

/-! ## Exploring the handler, as TLC would

`model2` is TLC's configuration of `onPlayMove` and its `explore` runs it from the empty board, offering every message in
every reached state, and visits each reached position once (GoServer requirement "the board move
is a checked handler"). Losses grow without end, so a state with a loss over 2 is checked but not
expanded, as TLC's CONSTRAINT does. This is exhaustive testing of the reachable positions within
that constraint, not a proof. -/

deriving instance Hashable for Cell
deriving instance Hashable for State

/-- Every message offered on an n by n board: a pass, a place at each point, and one place off
the board. -/
def offered (n : Nat) : List PlayMoveIn :=
  { kind := "pass", x := 0, y := 0 } :: { kind := "place", x := n, y := 0 } ::
    (List.range n).flatMap fun y => (List.range n).map fun x => { kind := "place", x, y }

/-- TLC's configuration of `onPlayMove` on the empty 2 by 2 board for 2 players: every message
offered, a state with a loss over 2 checked but not expanded, every reached position valid. -/
def model2 : LeanFM.Session.Model (State 2 2) PlayMoveIn (Reply × List Notice) :=
  { next := onPlayMove, init := start 2 1, offered := fun _ => offered 2,
    constraint := fun s => s.losses.all (· ≤ 2), invariant := fun s => valid 2 s.board }

/-- Explore `model2`, counting the replies `fires` accepts. -/
def explore2 (fires : Reply → Bool) : LeanFM.Session.HandlerExplored (State 2 2) :=
  model2.explore (fun r => fires r.1) 100000

-- 680 positions reached, 6 messages offered in each of the 612 expanded, none invalid, the whole
-- constrained space expanded; MovePlayed is reached in 1524 steps and RequestRejected in 2148
#guard let r := explore2 (· == .played)
  r.states == 680 && r.steps == 3672 && r.failures == 0 && r.complete && r.fired == 1524
#guard (explore2 (· != .played)).fired == 2148
-- the watchers are told in exactly the steps that play a move
#guard (model2.explore (fun r => r.2 == [.moveNotice]) 100000).fired == 1524

/-! ## The move as TLA+ says it: what, not how

The search above is how an engine finds a group fast: a scratch board, a visiting order, a depth
bound. What a group is needs none of that. Here the board is a function from points to cells,
changed with TLA+'s EXCEPT, and a group is a recursively defined set (`closure`): the points of its
colour reached through neighbours. `rules` is the five steps over those, and `checkRules` holds
`place` to it for every valid position, player to move and legal stone of the sizes the laws are
checked at, counting the cases. -/

/-- A point (column, row) of the stored board, and its four neighbours. -/
abbrev Pt := Nat × Nat
def nbrs : Pt → List Pt | (x, y) => [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)]

/-- The group at `p`: the points of its colour reached through neighbours. -/
def group (n : Nat) (b : Pt → Cell k) (p : Pt) : List Pt :=
  LeanFM.Session.closure nbrs (b · == b p) [p] (n * n)

/-- Whether a group touches an empty point. -/
def free (b : Pt → Cell k) (g : List Pt) : Bool := g.any fun q => (nbrs q).any (b · == .empty)

/-- The board with the points of `g` empty. -/
def without (b : Pt → Cell k) (g : List Pt) : Pt → Cell k := fun q => if g.contains q then .empty else b q

/-- What placing at `p` does: the board after, and the stones each player lost. -/
def rules (n : Nat) (b : Pt → Cell k) (me : Fin k) (p : Pt) : (Pt → Cell k) × (Fin k → Nat) :=
  let b1 := LeanFM.Session.except b p .next                                  -- 1. the temporary stone
  let other (q : Pt) := match b1 q with | .stone c => c != me | _ => false
  let dead := ((nbrs p).filter other |>.flatMap fun q =>                    -- 2. the dead, all on b1
    let g := group n b1 q; if free b1 g then [] else g).eraseDups
  let b3 := LeanFM.Session.except (without b1 dead) p (.stone me)           -- 3. removed, 4. our stone
  let own := group n b3 p
  let dies := dead.isEmpty && !free b3 own                                   -- 5. suicide
  (if dies then without b3 own else b3,
   fun c => (dead.filter (b1 · == .stone c)).length + if dies && c == me then own.length else 0)

/-- Whether `place` computes what `rules` says, at column `x`, row `y` of the stored board. -/
def agrees (s : State n k) (x y : Nat) : Bool :=
  let s' := place s x y
  let (b, lost) := rules n (fun (p : Pt) => get s.board p.1 p.2) s.toMove (x, y)
  (allPoints n).all (fun (p : Pt) => get s'.board p.1 p.2 == b p) &&
  (List.finRange k).all fun c => s'.losses.getD c.val 0 == s.losses.getD c.val 0 + lost c

/-- The (position, mover, point) cases of side `n` and `k` players, and how many `place` and
`rules` disagree on. -/
def checkRules (n k : Nat) : Nat × Nat :=
  (boards n k).foldl (fun acc b =>
    if !valid n b then acc else
    (List.finRange k).foldl (fun acc t =>
      let s : State n k := { board := b, losses := Array.replicate k 0, toMove := t,
                             passed := Array.replicate k false }
      (points n).foldl (fun (cases, breaks) (x, y) =>
        if get b x y != .empty then (cases, breaks)
        else (cases + 1, if agrees s x y then breaks else breaks + 1)) acc) acc) (0, 0)

-- The search and the rules give the same board and losses in every case: tested, not proved.
#guard checkRules 2 2 == (200, 0)
#guard checkRules 2 3 == (624, 0)
#guard checkRules 2 4 == (1424, 0)
#guard checkRules 3 2 == (89926, 0)

/-! ## CTL over the handler, and the machine it yields

`model2`'s reachable positions, kept as a graph whose nodes are a position and the reply that
reached it, are checked with CTL in the words a protocol is checked with (clause
`selfhost.session.handler-ctl`): `on "MovePlayed"` holds just after a played move. A position with
a loss over 2 has no steps in the graph, so a formula that must not depend on that boundary says
`withinConstraint`. Every verdict below is tested over the 2 by 2 board for 2 players, not proved. -/

section HandlerCtl
open LeanFM.Session LeanFM.CTL

/-- The event of a step: the reply's message name. -/
def event (_ : PlayMoveIn) : Reply × List Notice → String
  | (.played, _) => "MovePlayed"
  | (.rejected _, _) => "RequestRejected"

/-- `model2` as a graph of (position, reply) nodes. -/
def graph2 : HandlerGraph (State 2 2) := model2.graph event 100000

/-- It is player `t`'s turn. -/
def turn (t : Nat) : LeanFM.CTL (HandlerNode (State 2 2)) := inState (·.toMove.val == t)

-- 1292 nodes, the whole constrained space
#guard graph2.nodes.size == 1292 && graph2.complete
-- a feature: player 0's turn within the constraint happens, and a move can always be played in it
#guard graph2.holds (stronglyImplies (.and (turn 0) withinConstraint) (someNext (on "MovePlayed"))) == some true
-- a played move hands the turn on; a refused one keeps it (security guarantees, weakly)
#guard graph2.holds (weaklyImplies (turn 0) (allNext (implies (on "MovePlayed") (turn 1)))) == some true
#guard graph2.holds (weaklyImplies (turn 0) (allNext (implies (on "RequestRejected") (turn 0)))) == some true
-- every position within the constraint can reach the end of the game, both players having passed
#guard graph2.holds (stronglyImplies withinConstraint (possibly (inState (·.passed.all id)))) == some true
-- but the end is not inevitable: a client may send refused moves for ever
#guard graph2.holds (inevitably (inState (·.passed.all id))) == some false
-- a capture can happen, and no reached position is invalid
#guard graph2.holds (possibly (.and (on "MovePlayed") (inState (·.losses.any (· > 0))))) == some true
#guard graph2.holds (never (inState (fun s => !valid 2 s.board))) == some true

/-- The assumption that a client sends only moves that are legal in the position. -/
def legalOnly : Assume (State 2 2) PlayMoveIn :=
  { name := "a client sends only moves that are legal in the position",
    allows := fun s m => enabled (doPlay (n := 2) (k := 2)) s m }

-- Under it the turns alternate at every step. The steps it leaves out are exactly the 2148
-- refusals the exploration counted, and none of them would have changed the position.
#guard model2.check event 100000 [legalOnly] (always (implies (turn 0) (allNext (turn 1)))) ==
  { verdict := some true, assuming := ["a client sends only moves that are legal in the position"],
    droppedSteps := 2148, droppedChanging := 0 }
-- without it they do not: a refusal keeps the turn
#guard graph2.holds (always (implies (turn 0) (allNext (turn 1)))) == some false

/-- The machine within the constraint, observing whose turn it is. -/
def machine2 : HandlerGraph String := graph2.within.quotient fun s => s!"player {s.toMove.val}"

-- the machine the handler yields: a played move hands the turn on, a refused one keeps it
#guard machine2.rows ==
  ["(transition start[player 0] MovePlayed[player 1] RequestRejected[player 0])",
   "(transition MovePlayed[player 1] MovePlayed[player 0] RequestRejected[player 1])",
   "(transition RequestRejected[player 0] MovePlayed[player 1] RequestRejected[player 0])",
   "(transition MovePlayed[player 0] MovePlayed[player 1] RequestRejected[player 0])",
   "(transition RequestRejected[player 1] MovePlayed[player 0] RequestRejected[player 1])"]

/-- The machines the protocol view shows beside a message bound to these handlers. -/
def machines : List MachineView :=
  [{ handler := "GoServer.Board.onPlayMove",
     model := "onPlayMove on the 2 by 2 board for 2 players from the empty board (model2), every pass, every place and one place off the board offered; positions with a loss over 2 not expanded",
     observation := "whose turn it is", explored := graph2.nodes.size, graph := machine2 }]

end HandlerCtl

end GoServer.Board
