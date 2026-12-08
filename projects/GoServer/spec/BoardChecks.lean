import LeanFM.Session.HandlerCtl
import spec.Board

/-! # The board's engine, laws and examples

spec/Board.lean says what one move does. This file gathers the evidence, elaborated joined after
spec/Board.lean (make spec-check reads the two as one): a move's laws, proved; the search an
engine uses to find a group fast, checked to agree with `play` case by case; the laws of a move,
checked exhaustively on small boards; the rules on examples; the handler's laws, proved; the
readers the OpenSpec scenarios are decided with; and the handler explored as TLC does, with its CTL
properties and the machine the protocol view shows. -/

namespace GoServer.Board
open LeanFM.Session

variable {n k : Nat}

deriving instance Hashable for Cell
deriving instance Hashable for State

/-- Every stone's group touches an empty point. -/
def valid (n : Nat) (b : Board k) : Bool :=
  let f := fun (p : Pt) => get b p.1 p.2
  ((List.range n).flatMap fun y => (List.range n).map fun x => (x + 1, y + 1)).all fun p =>
    match f p with | .stone _ => free f (group n f p) | _ => true

/-! ## A move's laws, proved -/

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

/-! ## The search, with a scratch board

The scratch board is what keeps the recursion from going round in circles: a stone is marked before
its neighbours are visited, and a marked stone is never visited again. So each search visits each
stone of its group once, and a move costs time linear in the stones of at most five groups. -/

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

/-- The engine's placement at column `x`, row `y` of the stored board, by the five steps. -/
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

/-! ## The engine meets the rules, and the laws hold, on every small board

For every position whose every group touches an empty point, every mover and every legal placement
of the sizes below: the engine's `place` gives exactly the position `play` gives, and five laws hold:
* the result is valid too;
* the border is never captured: no border point changes;
* the frame: a point other than the play point changes only by losing a stone;
* no stone appears except the mover's, at the play point;
* each player's losses grow by exactly the stones of theirs that left the board.

The cases are counted, so zero failures is not zero cases. That is exhaustive testing: its standing
is tested, not proved. Beyond these sizes the laws are the conjecture `MoveLawsHold`, assumed by no
theorem. -/

/-- The playable points, as (column, row) on the stored board. -/
def points (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun y => (List.range n).map fun x => (x + 1, y + 1)

/-- Every point of the stored board, border included. -/
def allPoints (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 2)).flatMap fun y => (List.range (n + 2)).map fun x => (x, y)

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

/-- Over every (position, mover, point) case of side `n` and `k` players: how many there are, and
how many fail `ok`. -/
def countCases (n k : Nat) (ok : State n k → Nat → Nat → Bool) : Nat × Nat :=
  (boards n k).foldl (fun acc b =>
    if !valid n b then acc else
    (List.finRange k).foldl (fun acc t =>
      let s : State n k := { board := b, losses := Array.replicate k 0, toMove := t,
                             passed := Array.replicate k false }
      (points n).foldl (fun (cases, breaks) (x, y) =>
        if get b x y != .empty then (cases, breaks)
        else (cases + 1, if ok s x y then breaks else breaks + 1)) acc) acc) (0, 0)

/-- The cases, and how many break a law. -/
def checkLaws (n k : Nat) : Nat × Nat := countCases n k lawsHold

/-- Whether the engine's placement is the specification's move, at stored (x, y). -/
def agrees (s : State n k) (x y : Nat) : Bool :=
  if h : 0 < x ∧ x ≤ n ∧ 0 < y ∧ y ≤ n then
    place s x y == play s (.place ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩)
  else false

/-- The cases, and how many the engine and `play` disagree on. -/
def checkEngine (n k : Nat) : Nat × Nat := countCases n k agrees

-- Every valid position, mover and legal placement of each size: many cases, no law broken.
#guard checkLaws 2 2 == (200, 0)
#guard checkLaws 2 3 == (624, 0)
#guard checkLaws 2 4 == (1424, 0)
#guard checkLaws 3 2 == (89926, 0)
-- The engine gives the position the rules give in every case: tested, not proved.
#guard checkEngine 2 2 == (200, 0)
#guard checkEngine 2 3 == (624, 0)
#guard checkEngine 2 4 == (1424, 0)
#guard checkEngine 3 2 == (89926, 0)

/-- The specification refines itself, read through the identity. -/
theorem play_refines : Refines (n := n) (k := k) id (start n k) play legal :=
  ⟨rfl, fun _ _ h => h, fun _ _ h => ⟨h, rfl⟩⟩

/-- An engine that accepts no move does not refine it: passing is always legal. -/
theorem refusing_fails : ¬ Refines (n := n) (k := k) id (start n k) play (fun _ _ => False) :=
  fun r => r.refusesNone (start n k) .pass trivial

/-! ## The rules, on examples

Three players on a 3 by 3 board, players 0, 1 and 2; player 0 moves. A board is written as rows
of characters: `.` empty, `0` to `2` a player's stone. -/

/-- A board of side `n`, with its border, from `n` rows of characters. -/
def boardOf (n : Nat) (rows : List String) : Board 3 :=
  tabulate n fun (x, y) => match (rows.getD (y - 1) "").toList.getD (x - 1) '.' with
    | '0' => .stone 0 | '1' => .stone 1 | '2' => .stone 2 | _ => .empty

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

/-! ## The handler's laws -/

/-- The handler as a TLA-style action over (s, message, s', reply), whatever it tells the watchers. -/
def HandlePlayMove (s : State n k) (m : PlayMoveIn) (s' : State n k) (r : Reply) : Prop :=
  ∃ out, onPlayMove s m = (s', r, out)

/-- Every `MovePlayed` is a step of the specification. -/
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

/-- A `RequestRejected` leaves the state as it was. -/
theorem rejected_keeps_state (s s' : State n k) (m : PlayMoveIn) (why : String)
    (h : HandlePlayMove s m s' (.rejected why)) : s' = s := by
  obtain ⟨out, h⟩ := h
  rcases LeanFM.Session.handler_cases _ _ s s' m _ h with h | ⟨_, h, _⟩
  · unfold LeanFM.Session.Action.sending doPlay at h
    cases e : decode (n := n) m with
    | none => simp [e] at h
    | some mv => by_cases hl : legal s mv <;> simp [e, hl, guard, failure] at h
  · exact h

/-- A move `doPlay` does not take tells the watchers nothing. -/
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
-- A played move tells the watchers; a refused one tells no one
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

/-! ## Exploring the handler, as TLC does

From the empty 2 by 2 board for 2 players, every message offered in every reached position; a
position with a loss over 2 is reached but not expanded, as TLC's CONSTRAINT does. Tested, not
proved. -/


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
-- the watchers are told in exactly the steps that play a move
#guard (model2.explore (fun r => r.2 == [.moveNotice]) 100000).fired == 1524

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

section Properties
open Said

def turn (t : Nat) : Said (State 2 2) := atom s!"(turn {t})" (inState (·.toMove.val == t))
def over : Said (State 2 2) := atom "over" (inState (·.passed.all id))
def captured : Said (State 2 2) := atom "captured" (inState (·.losses.any (· > 0)))
def invalid : Said (State 2 2) := atom "invalid" (inState (!valid 2 ·.board))

/-- After player 0's turn comes player 1's. -/
def alternates : Said (State 2 2) := always (implies (turn 0) (allNext (turn 1)))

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
    { said := alternates,
      meaning := "the turns alternate at every step (a refusal keeps the turn)", graph := graph2, expect := some false },
    { said := alternates,
      meaning := "the turns alternate at every step", graph := legal2, expect := some true,
      assuming := [legalOnly.name] } ]

-- every verdict is the one expected
#guard checks.all Checked.ok
-- the assumption leaves out the 2148 refusals, none of which changed the position
#guard model2.check event 100000 [legalOnly] alternates.formula ==
  { verdict := some true, assuming := [legalOnly.name], droppedSteps := 2148, droppedChanging := 0 }

end Properties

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
