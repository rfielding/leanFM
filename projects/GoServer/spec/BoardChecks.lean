import LeanFM.Session.HandlerCtl

/-! # The board's engine, laws and examples

spec/Board.lean says what one move does. This file holds an engine to it and gathers the evidence,
elaborated joined after spec/Board.lean (make spec-check's scenario check reads the two as one):
the search an engine uses to find a group fast, checked to agree with `play` case by case; the laws
of a move, checked exhaustively on small boards; the rules on examples; the handler's laws, proved;
and the readers the OpenSpec scenarios are decided with. -/

namespace GoServer.Board

variable {n k : Nat}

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
-- the watchers are told in exactly the steps that play a move
#guard (model2.explore (fun r => r.2 == [.moveNotice]) 100000).fired == 1524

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

end GoServer.Board
