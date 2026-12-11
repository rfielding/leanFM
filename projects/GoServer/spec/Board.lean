import LeanFM.Session.HandlerCtl

/-! # The board of n-player Go: what one move does

The bottom layer under GoServer's protocol. The protocol (spec/Session.lean) says when a `PlayMove`
may arrive; this file says what one move does to the board, and nothing about how an engine finds
it, and nothing about how it is checked. A move is the handler of one message, so nothing
interleaves inside it: a plain function, not a relation over every thread's steps. spec/Board.tla
says the same in TLA+ for comparison; spec/BoardChecks.lean holds everything else: the laws of a
move proved, a fast engine held to these rules, the handler explored as TLC does, its CTL properties
and the machine it yields, and the examples.

The board is stored with a border, so every playable point has four neighbours. Placing a stone:
1. a temporary stone is written at the point;
2. every neighbouring group of another player with no empty neighbour is marked dead, all on that
   board;
3. only then are the dead removed and counted as their players' losses;
4. our colour replaces the temporary stone;
5. if nothing was captured and our group has no empty neighbour, it is removed: suicide.

Suicide is legal. Ko would only add a condition to `legal`. Resignation, timeouts and scoring are
the game's, not the board's.

Every rule here starts as OpenSpec: each declaration names the requirements of play-move-p it comes
from, or Purpose for the board's vocabulary, and openspec_check holds every one to that OpenSpec.

OpenSpec area: play-move-p -/

namespace GoServer.Board
open LeanFM.Session

/-- What a point holds, for `k` players. `next` is the temporary stone of step 1.
OpenSpec: Purpose; Every dead group is marked first -/
inductive Cell (k : Nat) where
  | border
  | empty
  | next
  | stone (p : Fin k)
  deriving DecidableEq, Repr, Inhabited

/-- A board with its border, as rows of cells: `b[y][x]` is column `x` of row `y`.
OpenSpec: Purpose -/
abbrev Board (k : Nat) := Array (Array (Cell k))

/-- What the board holds at column `x`, row `y`. Off the stored board reads as border.
OpenSpec: Purpose -/
def get (b : Board k) (x y : Nat) : Cell k := (b.getD y #[]).getD x .border

/-- The board of side `n` whose point (x, y) holds `f (x, y)`, border all round.
OpenSpec: Purpose -/
def tabulate (n : Nat) (f : Nat × Nat → Cell k) : Board k :=
  Array.ofFn fun (y : Fin (n + 2)) => Array.ofFn fun (x : Fin (n + 2)) =>
    if 1 ≤ x.val ∧ x.val ≤ n ∧ 1 ≤ y.val ∧ y.val ≤ n then f (x.val, y.val) else .border

/-- The empty board of side `n`.
OpenSpec: Purpose -/
def emptyBoard (n k : Nat) : Board k := tabulate n fun _ => .empty

/-- A move: pass, or place a stone at column `x`, row `y` of the playable board (from 0).
OpenSpec: Purpose -/
inductive Move (n : Nat) where
  | pass
  | place (x y : Fin n)

/-- One position: the board, each player's losses, whose turn it is, and who has passed since the
last stone.
OpenSpec: Purpose -/
structure State (n k : Nat) where
  board : Board k
  losses : Array Nat
  toMove : Fin k
  passed : Array Bool
  deriving DecidableEq, Repr

variable {n k : Nat}

/-- The first position of a game of `k + 1` players.
OpenSpec: Purpose -/
def start (n k : Nat) : State n (k + 1) :=
  { board := emptyBoard n (k + 1), losses := Array.replicate (k + 1) 0, toMove := 0,
    passed := Array.replicate (k + 1) false }

/-- The next player in turn.
OpenSpec: The turn goes round -/
def nextPlayer (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩

/-! ## One move, as TLA+ says it

The board is read as a function from points to cells and changed with TLA+'s EXCEPT; a group is a
recursively defined set (`closure`): the points of its colour reached through neighbours. -/

/-- A point (column, row) of the stored board, and its four neighbours.
OpenSpec: Purpose -/
abbrev Pt := Nat × Nat
-- OpenSpec: Purpose
def nbrs : Pt → List Pt | (x, y) => [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)]

/-- The group at `p`: the points of its colour reached through neighbours.
OpenSpec: Purpose -/
def group (n : Nat) (b : Pt → Cell k) (p : Pt) : List Pt := closure nbrs (b · == b p) [p] (n * n)

/-- Whether a group touches an empty point.
OpenSpec: Purpose -/
def free (b : Pt → Cell k) (g : List Pt) : Bool := g.any fun q => (nbrs q).any (b · == .empty)

/-- The board with the points of `g` empty.
OpenSpec: A group with no liberty is captured -/
def without (b : Pt → Cell k) (g : List Pt) : Pt → Cell k := fun q => if g.contains q then .empty else b q

/-- What placing at `p` does: the board after, and the stones each player lost.
OpenSpec: A group with no liberty is captured; Suicide is legal and costs the mover; A capture comes first; One move can capture two players; Every dead group is marked first; A group is captured once -/
def rules (n : Nat) (b : Pt → Cell k) (me : Fin k) (p : Pt) : (Pt → Cell k) × (Fin k → Nat) :=
  let b1 := except b p .next                                                 -- 1. the temporary stone
  let other (q : Pt) := match b1 q with | .stone c => c != me | _ => false
  let dead := ((nbrs p).filter other |>.flatMap fun q =>                    -- 2. the dead, all on b1
    let g := group n b1 q; if free b1 g then [] else g).eraseDups
  let b3 := except (without b1 dead) p (.stone me)                          -- 3. removed, 4. our stone
  let own := group n b3 p
  let dies := dead.isEmpty && !free b3 own                                   -- 5. suicide
  (if dies then without b3 own else b3,
   fun c => (dead.filter (b1 · == .stone c)).length + if dies && c == me then own.length else 0)

/-- One move. A playable point (x, y) is (x + 1, y + 1) on the stored board.
OpenSpec: The turn goes round; A group with no liberty is captured -/
def play (s : State n k) : Move n → State n k
  | .pass => { s with toMove := nextPlayer s.toMove, passed := except s.passed s.toMove.val true }
  | .place x y =>
    let (b, lost) := rules n (fun p => get s.board p.1 p.2) s.toMove (x.val + 1, y.val + 1)
    { board := tabulate n b, losses := s.losses.mapIdx fun i l => l + (if h : i < k then lost ⟨i, h⟩ else 0),
      toMove := nextPlayer s.toMove, passed := Array.replicate k false }

/-- A move is legal when it is a pass, or places on an empty point.
OpenSpec: A move on an occupied point is refused -/
def legal (s : State n k) : Move n → Prop
  | .pass => True
  | .place x y => get s.board (x.val + 1) (y.val + 1) = .empty

instance (s : State n k) (mv : Move n) : Decidable (legal s mv) := by
  cases mv <;> unfold legal <;> infer_instance

/-! ## The handler of `PlayMove`

The protocol binds the message to this function, `m: PlayMove from Person to Server handled by
GoServer.Board.onPlayMove`, answered by `MovePlayed` or `RequestRejected`, a played move also told
to the watchers as `MoveNotice`. `make spec-check` checks the binding against the protocol. -/

/-- The fields of `PlayMove` the board reads: `kind` is "place" or "pass"; `x`, `y` count from 0.
OpenSpec: A move is played or refused -/
structure PlayMoveIn where
  kind : String
  x : Nat
  y : Nat

/-- What the Server answers: `MovePlayed` or `RequestRejected`.
OpenSpec: A move is played or refused -/
inductive Reply where
  | played
  | rejected (reason : String)
  deriving DecidableEq, Repr

/-- What the watchers are told: `MoveNotice`, a hint to fetch the game's state.
OpenSpec: Watchers are told of every played move -/
inductive Notice where
  | moveNotice
  deriving DecidableEq, Repr

/-- The board move a `PlayMove` names, if it names one on this board.
OpenSpec: A move is played or refused -/
def decode (m : PlayMoveIn) : Option (Move n) :=
  if m.kind == "pass" then some .pass
  else if m.kind == "place" then
    if hx : m.x < n then if hy : m.y < n then some (.place ⟨m.x, hx⟩ ⟨m.y, hy⟩) else none else none
  else none

/-- The action of `PlayMove`: enabled when the message names a legal move, which is played.
OpenSpec: A move is played or refused; A move on an occupied point is refused -/
def doPlay : LeanFM.Session.Action (State n k) PlayMoveIn Reply := fun s m => do
  let mv ← decode (n := n) m
  guard (legal s mv)
  pure (play s mv, .played)

/-- Why a message `doPlay` does not take is refused.
OpenSpec: A move is played or refused; A move on an occupied point is refused -/
def refusal (_ : State n k) (m : PlayMoveIn) : Reply :=
  if (decode (n := n) m).isNone then .rejected "not a move on this board"
  else .rejected "point is occupied"

/-- The handler: `doPlay` with the watchers told, or the position kept and the refusal sent.
OpenSpec: Watchers are told of every played move; A refused move is told to no one -/
def onPlayMove : State n k → PlayMoveIn → State n k × Reply × List Notice :=
  LeanFM.Session.handler (doPlay.sending fun _ _ _ => [.moveNotice])
    (LeanFM.Session.quietly refusal)

end GoServer.Board
