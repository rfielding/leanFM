import LeanFM.Session.HandlerCtl

/-! # The board of n-player Go: what one move does

The bottom layer under GoServer's protocol. The protocol (spec/Session.lean) says when a `PlayMove`
may arrive; this file says what one move does to the board, and nothing about how an engine finds
it. A move is the handler of one message, so nothing interleaves inside it: a plain function, not a
relation over every thread's steps. spec/Board.tla says the same in TLA+ for comparison, and
spec/BoardChecks.lean holds a fast engine to these rules with the laws and examples.

The board is stored with a border, so every playable point has four neighbours. Placing a stone:
1. a temporary stone is written at the point;
2. every neighbouring group of another player with no empty neighbour is marked dead, all on that
   board;
3. only then are the dead removed and counted as their players' losses;
4. our colour replaces the temporary stone;
5. if nothing was captured and our group has no empty neighbour, it is removed: suicide.

Suicide is legal. Ko would only add a condition to `legal`. Resignation, timeouts and scoring are
the game's, not the board's. -/

namespace GoServer.Board
open LeanFM.Session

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

/-- The board of side `n` whose point (x, y) holds `f (x, y)`, border all round. -/
def tabulate (n : Nat) (f : Nat × Nat → Cell k) : Board k :=
  Array.ofFn fun (y : Fin (n + 2)) => Array.ofFn fun (x : Fin (n + 2)) =>
    if 1 ≤ x.val ∧ x.val ≤ n ∧ 1 ≤ y.val ∧ y.val ≤ n then f (x.val, y.val) else .border

/-- The empty board of side `n`. -/
def emptyBoard (n k : Nat) : Board k := tabulate n fun _ => .empty

/-- A move: pass, or place a stone at column `x`, row `y` of the playable board (from 0). -/
inductive Move (n : Nat) where
  | pass
  | place (x y : Fin n)

/-- One position: the board, each player's losses, whose turn it is, and who has passed since the
last stone. -/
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

/-- The next player in turn. -/
def nextPlayer (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩

/-! ## One move, as TLA+ says it

The board is read as a function from points to cells and changed with TLA+'s EXCEPT; a group is a
recursively defined set (`closure`): the points of its colour reached through neighbours. -/

/-- A point (column, row) of the stored board, and its four neighbours. -/
abbrev Pt := Nat × Nat
def nbrs : Pt → List Pt | (x, y) => [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)]

/-- The group at `p`: the points of its colour reached through neighbours. -/
def group (n : Nat) (b : Pt → Cell k) (p : Pt) : List Pt := closure nbrs (b · == b p) [p] (n * n)

/-- Whether a group touches an empty point. -/
def free (b : Pt → Cell k) (g : List Pt) : Bool := g.any fun q => (nbrs q).any (b · == .empty)

/-- The board with the points of `g` empty. -/
def without (b : Pt → Cell k) (g : List Pt) : Pt → Cell k := fun q => if g.contains q then .empty else b q

/-- What placing at `p` does: the board after, and the stones each player lost. -/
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

/-- One move. A playable point (x, y) is (x + 1, y + 1) on the stored board. -/
def play (s : State n k) : Move n → State n k
  | .pass => { s with toMove := nextPlayer s.toMove, passed := except s.passed s.toMove.val true }
  | .place x y =>
    let (b, lost) := rules n (fun p => get s.board p.1 p.2) s.toMove (x.val + 1, y.val + 1)
    { board := tabulate n b, losses := s.losses.mapIdx fun i l => l + (if h : i < k then lost ⟨i, h⟩ else 0),
      toMove := nextPlayer s.toMove, passed := Array.replicate k false }

/-- A move is legal when it is a pass, or places on an empty point. -/
def legal (s : State n k) : Move n → Prop
  | .pass => True
  | .place x y => get s.board (x.val + 1) (y.val + 1) = .empty

instance (s : State n k) (mv : Move n) : Decidable (legal s mv) := by
  cases mv <;> unfold legal <;> infer_instance

/-- The specification of one move: the move is legal and `s'` is what it leaves. -/
def Plays (s : State n k) (mv : Move n) (s' : State n k) : Prop := legal s mv ∧ s' = play s mv

/-- Placing on an occupied point is not a move. -/
theorem occupied_has_no_result (s s' : State n k) (x y : Fin n)
    (h : get s.board (x.val + 1) (y.val + 1) ≠ .empty) : ¬ Plays s (.place x y) s' :=
  fun hp => h hp.1

/-- Passing leaves the board as it was. -/
theorem pass_keeps_board (s s' : State n k) (h : Plays s .pass s') : s'.board = s.board := by
  rw [h.2]; rfl

/-- Two results of the same move are the same position. -/
theorem deterministic (s s₁ s₂ : State n k) (mv : Move n) (h₁ : Plays s mv s₁) (h₂ : Plays s mv s₂) :
    s₁ = s₂ := h₁.2.trans h₂.2.symm

/-- Not vacuous: every legal move has a result. -/
theorem not_vacuous (s : State n k) (mv : Move n) (h : legal s mv) : ∃ s', Plays s mv s' :=
  ⟨play s mv, h, rfl⟩

/-- When an engine with its own state `E` meets the specification: it starts where a game starts,
refuses no legal move, and every move it accepts is a `Plays` step of what it reads as. -/
structure Refines {E : Type} (abs : E → State n (k + 1)) (init : E) (step : E → Move n → E)
    (accepts : E → Move n → Prop) : Prop where
  starts : abs init = start n k
  refusesNone : ∀ e mv, legal (abs e) mv → accepts e mv
  steps : ∀ e mv, accepts e mv → Plays (abs e) mv (abs (step e mv))

/-! ## The handler of `PlayMove`

The protocol binds the message to this function, `m: PlayMove from Person to Server handled by
GoServer.Board.onPlayMove`, answered by `MovePlayed` or `RequestRejected`, a played move also told
to the watchers as `MoveNotice`. `make spec-check` checks the binding against the protocol. -/

/-- The fields of `PlayMove` the board reads: `kind` is "place" or "pass"; `x`, `y` count from 0. -/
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

/-- The action of `PlayMove`: enabled when the message names a legal move, which is played. -/
def doPlay : LeanFM.Session.Action (State n k) PlayMoveIn Reply := fun s m => do
  let mv ← decode (n := n) m
  guard (legal s mv)
  pure (play s mv, .played)

/-- Why a message `doPlay` does not take is refused. -/
def refusal (_ : State n k) (m : PlayMoveIn) : Reply :=
  if (decode (n := n) m).isNone then .rejected "not a move on this board"
  else .rejected "point is occupied"

/-- The handler: `doPlay` with the watchers told, or the position kept and the refusal sent. -/
def onPlayMove : State n k → PlayMoveIn → State n k × Reply × List Notice :=
  LeanFM.Session.handler (doPlay.sending fun _ _ _ => [.moveNotice])
    (LeanFM.Session.quietly refusal)

/-! ## Exploring the handler, as TLC does

From the empty 2 by 2 board for 2 players, every message offered in every reached position; a
position with a loss over 2 is reached but not expanded, as TLC's CONSTRAINT does. Tested, not
proved. -/

deriving instance Hashable for Cell
deriving instance Hashable for State

/-- Every stone's group touches an empty point. -/
def valid (n : Nat) (b : Board k) : Bool :=
  let f := fun (p : Pt) => get b p.1 p.2
  ((List.range n).flatMap fun y => (List.range n).map fun x => (x + 1, y + 1)).all fun p =>
    match f p with | .stone _ => free f (group n f p) | _ => true

/-- Every message offered on an n by n board: a pass, each point, and one point off the board. -/
def offered (n : Nat) : List PlayMoveIn :=
  { kind := "pass", x := 0, y := 0 } :: { kind := "place", x := n, y := 0 } ::
    (List.range n).flatMap fun y => (List.range n).map fun x => { kind := "place", x, y }

/-- TLC's configuration of `onPlayMove`: start, messages offered, constraint, invariant. -/
def model2 : Model (State 2 2) PlayMoveIn (Reply × List Notice) :=
  { next := onPlayMove, init := start 2 1, offered := fun _ => offered 2,
    constraint := fun s => s.losses.all (· ≤ 2), invariant := fun s => valid 2 s.board }

/-- Explore `model2`, counting the replies `fires` accepts. -/
def explore2 (fires : Reply → Bool) : LeanFM.Session.HandlerExplored (State 2 2) :=
  model2.explore (fun r => fires r.1) 100000

-- 680 positions reached, none invalid, the constrained space complete; both replies occur
#guard let r := explore2 (· == .played)
  r.states == 680 && r.steps == 3672 && r.failures == 0 && r.complete && r.fired == 1524
#guard (explore2 (· != .played)).fired == 2148

/-! ## CTL over the handler, and the machine it yields

The reachable positions as a graph of (position, reply) nodes, checked in the protocol's words:
`on "MovePlayed"` holds just after a played move. Tested over the 2 by 2 board, not proved. -/

section HandlerCtl

/-- The event of a step: the reply's message name. -/
def event (_ : PlayMoveIn) : Reply × List Notice → String
  | (.played, _) => "MovePlayed"
  | (.rejected _, _) => "RequestRejected"

def graph2 : HandlerGraph (State 2 2) := model2.graph event 100000

-- 1292 nodes, the whole constrained space
#guard graph2.nodes.size == 1292 && graph2.complete

/-- The assumption that a client sends only legal moves. -/
def legalOnly : Assume (State 2 2) PlayMoveIn :=
  { name := "a client sends only moves that are legal in the position",
    allows := fun s m => enabled (doPlay (n := 2) (k := 2)) s m }

/-- The graph of `model2` under that assumption. -/
def legal2 : HandlerGraph (State 2 2) := (model2.assuming [legalOnly]).graph event 100000

/-! Each property is written once, as a formula that carries its own text. -/

open Said in
def turn (t : Nat) : Said (State 2 2) := atom s!"(turn {t})" (inState (·.toMove.val == t))
open Said in
def over : Said (State 2 2) := atom "over" (inState (·.passed.all id))
open Said in
def captured : Said (State 2 2) := atom "captured" (inState (·.losses.any (· > 0)))
open Said in
def invalid : Said (State 2 2) := atom "invalid" (inState (!valid 2 ·.board))

open Said in
/-- What `onPlayMove` is checked against: features strongly, guarantees weakly. -/
def checks : List (Checked (State 2 2)) :=
  [ { said := stronglyImplies (and (turn 0) withinConstraint) (someNext (on "MovePlayed")),
      meaning := "on player 0's turn a move can always be played", graph := graph2, expect := some true },
    { said := stronglyImplies withinConstraint (possibly over),
      meaning := "the game can always end, both players having passed", graph := graph2, expect := some true },
    { said := possibly (and (on "MovePlayed") captured),
      meaning := "a capture can happen", graph := graph2, expect := some true },
    { said := weaklyImplies (turn 0) (allNext (implies (on "MovePlayed") (turn 1))),
      meaning := "a played move hands the turn on", graph := graph2, expect := some true },
    { said := weaklyImplies (turn 0) (allNext (implies (on "RequestRejected") (turn 0))),
      meaning := "a refused move keeps the turn", graph := graph2, expect := some true },
    { said := never invalid,
      meaning := "no reached position has a group without a liberty", graph := graph2, expect := some true },
    { said := inevitably over,
      meaning := "the game inevitably ends (it need not: a client may send refused moves for ever)", graph := graph2, expect := some false },
    { said := always (implies (turn 0) (allNext (turn 1))),
      meaning := "the turns alternate at every step (a refusal keeps the turn)", graph := graph2, expect := some false },
    { said := always (implies (turn 0) (allNext (turn 1))),
      meaning := "the turns alternate at every step", graph := legal2, expect := some true,
      assuming := [legalOnly.name] } ]

-- every verdict is the one expected
#guard checks.all Checked.ok
-- the assumption leaves out the 2148 refusals, none of which changed the position
#guard model2.check event 100000 [legalOnly] (Said.always (Said.implies (turn 0) (Said.allNext (turn 1)))).formula ==
  { verdict := some true, assuming := [legalOnly.name], droppedSteps := 2148, droppedChanging := 0 }

/-- Whose turn it is: what the machine observes. -/
def player (s : State 2 2) : String := s!"player {s.toMove.val}"

/-- The machine within the constraint, observing whose turn it is. -/
def machine2 : HandlerGraph String := graph2.within.quotient player

#guard machine2.rows ==
  ["(transition start[player 0] MovePlayed[player 1] RequestRejected[player 0])",
   "(transition MovePlayed[player 1] MovePlayed[player 0] RequestRejected[player 1])",
   "(transition RequestRejected[player 0] MovePlayed[player 1] RequestRejected[player 0])",
   "(transition MovePlayed[player 0] MovePlayed[player 1] RequestRejected[player 0])",
   "(transition RequestRejected[player 1] MovePlayed[player 0] RequestRejected[player 1])"]

/-- The machines the protocol view shows beside a message bound to these handlers, with the
properties read on them. -/
def machines : List MachineView :=
  [MachineView.of "GoServer.Board.onPlayMove"
    "onPlayMove on the 2 by 2 board for 2 players from the empty board (model2), every pass, every place and one place off the board offered; positions with a loss over 2 not expanded"
    "whose turn it is" graph2 player checks]

end HandlerCtl

end GoServer.Board
