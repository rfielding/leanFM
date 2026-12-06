/-! # The board of n-player Go, specified without its implementation

This is the bottom layer under GoServer's protocol. The protocol (spec/GoServer.leanfm) says when a
`PlayMove` may arrive; this file says what one move does to the board. It is the handler of one
message, so nothing interleaves inside it: share memory by communicating leaves a plain function
to specify, not a TLA+-style relation over every thread's steps.

The rules are the engine's (source/engine.go, from the N-Player Go Lab): after a stone is placed,
every adjacent group of another player with no liberty is removed and counted as that owner's
losses; if nothing was captured and the placed group has no liberty, it is removed as suicide and
counted as the mover's losses. Ko, resignation, timeouts and scoring are left out here.

What is pinned down is the result: which cells change, and to what. What is left free is the
representation and the algorithm. `group` below is the meaning of a group, computed naively by
growing a set one ring at a time (cubic in the cells at least); the engine's flood fill with
liberty limits is a different, fast algorithm. `Refines` says when such an engine meets this
specification. Running cost and checking cost are different axes: the specification is slow on
purpose, and is only ever run on small boards. -/

namespace GoServer.Board

/-- A point of an `n` by `n` board. Off the board is the wall. -/
abbrev Pos (n : Nat) := Fin n × Fin n

/-- What a point holds, for `k` players. -/
inductive Cell (k : Nat) where
  | empty
  | stone (p : Fin k)
  deriving DecidableEq, Repr


/-- One position: the board, each player's losses (stones removed), whose turn it is, and who has
passed since the last stone. -/
structure State (n k : Nat) where
  board : Pos n → Cell k
  losses : Fin k → Nat
  toMove : Fin k
  passed : Fin k → Bool

/-- A move: pass, or place a stone at a point. -/
inductive Move (n : Nat) where
  | pass
  | place (m : Pos n)

variable {n k : Nat}

/-! ## The meaning of groups and liberties -/

/-- Every point of the board. -/
def cells (n : Nat) : List (Pos n) :=
  (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x, y)

/-- Two points are neighbours when they differ by one step along a row or a column. -/
def adj (a b : Pos n) : Bool :=
  (a.1.val == b.1.val && (a.2.val + 1 == b.2.val || b.2.val + 1 == a.2.val)) ||
  (a.2.val == b.2.val && (a.1.val + 1 == b.1.val || b.1.val + 1 == a.1.val))

/-- A set of points as a table, one entry per point in the order of `cells`. -/
def tab (f : Pos n → Bool) : Array Bool := ((cells n).map f).toArray

/-- Whether a point is in a tabulated set. -/
def look (a : Array Bool) (d : Pos n) : Bool := a.getD (d.1.val * n + d.2.val) false

/-- One ring of growth: a point joins when it holds `col` and neighbours a member. -/
def grow (b : Pos n → Cell k) (col : Cell k) (s : Pos n → Bool) : Pos n → Bool :=
  fun d => s d || (b d == col && (cells n).any fun e => s e && adj e d)

/-- The group of `c`: the points of `c`'s colour connected to it. A path visits each point at most
once, so `n * n` rings reach all of it. -/
def group (b : Pos n → Cell k) (c : Pos n) : Pos n → Bool :=
  look (Nat.repeat (fun a => tab (grow b (b c) (look a))) (n * n) (tab (· == c)))

/-- The group of `c` touches an empty point. -/
def hasLiberty (b : Pos n → Cell k) (c : Pos n) : Bool :=
  (cells n).any fun d => group b c d && (cells n).any fun e => adj d e && b e == .empty

/-- How many points satisfy `p`. -/
def count (p : Pos n → Bool) : Nat := (cells n).countP p

/-- The board with `m` set to `v`. -/
def set (b : Pos n → Cell k) (m : Pos n) (v : Cell k) : Pos n → Cell k :=
  fun d => if d = m then v else b d

/-- The next player in turn. -/
def next (t : Fin k) : Fin k := ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩

/-! ## What one move does -/

/-- The board just after the stone lands, before anything is removed. -/
def placed (s : State n k) (m : Pos n) : Pos n → Cell k := set s.board m (.stone s.toMove)

/-- A point is captured when it holds another player's stone, its group touches `m`, and that
group has no liberty once the stone has landed. -/
def captured (s : State n k) (m : Pos n) (d : Pos n) : Bool :=
  let b := placed s m
  match b d with
  | .stone q => q != s.toMove && (cells n).any (fun a => adj a m && group b a d) && !hasLiberty b d
  | .empty => false

/-- A point is removed as suicide when nothing was captured, it is in the placed stone's group, and
that group has no liberty. -/
def suicide (s : State n k) (m : Pos n) (d : Pos n) : Bool :=
  !(cells n).any (captured s m) && group (placed s m) m d && !hasLiberty (placed s m) m

/-- A point is removed by the move. -/
def removed (s : State n k) (m : Pos n) (d : Pos n) : Bool := captured s m d || suicide s m d

/-- The specification of one move: `Plays s mv s'` says that `s'` is what playing `mv` in `s`
leaves. Placing on an occupied point has no result at all. -/
def Plays (s : State n k) : Move n → State n k → Prop
  | .pass, s' =>
      s'.board = s.board ∧ s'.losses = s.losses ∧ s'.toMove = next s.toMove ∧
      s'.passed = fun q => q == s.toMove || s.passed q
  | .place m, s' =>
      s.board m = .empty ∧
      (∀ d, s'.board d = if removed s m d then .empty else placed s m d) ∧
      (∀ q, s'.losses q = s.losses q + count (fun d => removed s m d && placed s m d == .stone q)) ∧
      s'.toMove = next s.toMove ∧
      s'.passed = fun _ => false

/-! ## Laws: what follows from the specification, proved -/

/-- Placing on an occupied point is not a move. -/
theorem occupied_has_no_result (s s' : State n k) (m : Pos n) (h : s.board m ≠ .empty) :
    ¬ Plays s (.place m) s' := fun hp => h hp.1

/-- Passing leaves the board as it was. -/
theorem pass_keeps_board (s s' : State n k) (h : Plays s .pass s') : s'.board = s.board := h.1

/-- The frame: away from the placed point, a point changes only by losing a stone. TLA+ would list
every unchanged variable; here it is a consequence. -/
theorem frame (s s' : State n k) (m d : Pos n) (h : Plays s (.place m) s') (hd : d ≠ m)
    (hc : s'.board d ≠ s.board d) : s'.board d = .empty := by
  have hb := h.2.1 d
  have hp : placed s m d = s.board d := by simp [placed, set, hd]
  rw [hp] at hb
  cases hr : removed s m d with
  | true => simpa [hr] using hb
  | false => exact absurd (by simpa [hr] using hb) hc

/-- No player's stone appears except the mover's, at the placed point. -/
theorem no_stone_appears (s s' : State n k) (m d : Pos n) (q : Fin k) (h : Plays s (.place m) s')
    (hq : s'.board d = .stone q) : s.board d = .stone q ∨ (d = m ∧ q = s.toMove) := by
  have hb := h.2.1 d
  rw [hq] at hb
  cases hr : removed s m d with
  | true => simp [hr] at hb
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte, placed, set] at hb
    by_cases hdm : d = m
    · simp [hdm] at hb; exact Or.inr ⟨hdm, hb⟩
    · simp [hdm] at hb; exact Or.inl hb.symm

/-- The specification pins the result: two results of the same move are the same position. What it
leaves free is how the result is computed. -/
theorem deterministic (s s₁ s₂ : State n k) (mv : Move n) (h₁ : Plays s mv s₁) (h₂ : Plays s mv s₂) :
    s₁ = s₂ := by
  cases s₁; cases s₂
  cases mv with
  | pass =>
    obtain ⟨b₁, l₁, t₁, p₁⟩ := h₁
    obtain ⟨b₂, l₂, t₂, p₂⟩ := h₂
    simp_all
  | place m =>
    obtain ⟨_, b₁, l₁, t₁, p₁⟩ := h₁
    obtain ⟨_, b₂, l₂, t₂, p₂⟩ := h₂
    simp only at *
    have hb : _ := funext fun d => (b₁ d).trans (b₂ d).symm
    have hl : _ := funext fun q => (l₁ q).trans (l₂ q).symm
    subst hb hl
    simp_all

/-! ## Not vacuous: every legal move has a result

A specification nothing can meet passes every check for free, as `(always (implies a b))` does when
`a` cannot happen. This is the function-level `possibly`: a result exists for every legal move. -/

/-- The result the specification describes, written out. It is one implementation, the slow one. -/
def play (s : State n k) : Move n → State n k
  | .pass => { s with toMove := next s.toMove, passed := fun q => q == s.toMove || s.passed q }
  | .place m =>
    { board := fun d => if removed s m d then .empty else placed s m d
      losses := fun q => s.losses q + count (fun d => removed s m d && placed s m d == .stone q)
      toMove := next s.toMove
      passed := fun _ => false }

theorem play_meets_spec (s : State n k) (mv : Move n)
    (legal : ∀ m, mv = .place m → s.board m = .empty) : Plays s mv (play s mv) := by
  cases mv with
  | pass => exact ⟨rfl, rfl, rfl, rfl⟩
  | place m => exact ⟨legal m rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem not_vacuous (s : State n k) (mv : Move n) (legal : ∀ m, mv = .place m → s.board m = .empty) :
    ∃ s', Plays s mv s' := ⟨play s mv, play_meets_spec s mv legal⟩

/-! ## Refinement: when a fast engine meets the specification

An engine has its own state `E` (packed cells, hashes, scratch space) and its own step. It refines
the specification when an abstraction function reads each engine state as a position, and every
legal step of the engine is a `Plays` step of what it reads as. This is TLA+'s refinement mapping as
an ordinary proposition. For the Go engine it is checked on logs, not proved: each logged
(before, move, after) is read as positions and held to `Plays`. -/

def Refines {E : Type} (abs : E → State n k) (step : E → Move n → E) (legal : E → Move n → Prop) : Prop :=
  ∀ e mv, legal e mv → Plays (abs e) mv (abs (step e mv))

/-- The slow implementation refines the specification, read through the identity. -/
theorem play_refines :
    Refines (n := n) (k := k) id play (fun s mv => ∀ m, mv = .place m → s.board m = .empty) :=
  fun s mv legal => play_meets_spec s mv legal

/-! ## The invariant: every stone on the board has a liberty

The rules promise that a position never holds a group without a liberty. It holds before any move
on an empty board; the question is whether each move keeps it. Proving it in general means reasoning
about `group` over any board, which is not done here. Below, it is checked for every position of
small boards, every mover and every legal move: a theorem within those bounds. Beyond them it is a
conjecture, stated here and assumed nowhere. -/

/-- Every stone's group touches an empty point. -/
def valid (b : Pos n → Cell k) : Bool :=
  (cells n).all fun d => b d == .empty || hasLiberty b d

/-- The conjecture beyond the checked bounds: a legal move from a valid position leaves a valid one. -/
def LibertiesKept : Prop :=
  ∀ (n k : Nat) (s : State n k) (m : Pos n),
    valid s.board = true → s.board m = .empty → valid (play s (.place m)).board = true

/-- Every board of side `n` for `k` players. -/
def boards (n k : Nat) : List (Pos n → Cell k) :=
  let vals : List (Cell k) := .empty :: (List.finRange k).map .stone
  let lists := (List.range (n * n)).foldl (fun acc _ => acc.flatMap fun l => vals.map (· :: l)) [[]]
  lists.map fun l => fun p => l.getD (p.1.val * n + p.2.val) .empty

/-- Count the (position, mover, point) triples of side `n` and `k` players where a legal move from
a valid position leaves an invalid one. -/
def libertyBreaks (n k : Nat) : Nat :=
  (boards n k).foldl (fun acc b =>
    if !valid b then acc else
    (List.finRange k).foldl (fun acc t =>
      let s : State n k := { board := b, losses := fun _ => 0, toMove := t, passed := fun _ => false }
      (cells n).foldl (fun acc m =>
        if b m != .empty then acc else
        -- the result board, tabulated once so `valid` reads it in constant time per point
        let r := ((cells n).map (play s (.place m)).board).toArray
        let b' : Pos n → Cell k := fun d => r.getD (d.1.val * n + d.2.val) .empty
        if valid b' then acc else acc + 1) acc) acc) 0

/-- How many triples the check covers, so a count of zero is not zero for lack of cases. -/
def tripleCount (n k : Nat) : Nat :=
  (boards n k).foldl (fun acc b =>
    if !valid b then acc else acc + k * (cells n).countP (fun m => b m == .empty)) 0

-- The bounded checks: every valid position, mover and legal move of each size.
#guard libertyBreaks 2 2 == 0
#guard libertyBreaks 2 3 == 0
#guard libertyBreaks 2 4 == 0
#guard tripleCount 2 4 > 0

/-! ## The rules, on examples

Three players on a 3 by 3 board. Players are 0, 1 and 2. -/

/-- A board from rows of characters: `.` empty, `0`–`3` a player's stone. -/
def ofRows (rows : List String) : Pos 3 → Cell 3 := fun p =>
  match (rows.getD p.1.val "").toList.getD p.2.val '.' with
  | '0' => .stone 0 | '1' => .stone 1 | '2' => .stone 2
  | _ => .empty

def at3 (b : Pos 3 → Cell 3) : State 3 3 :=
  { board := b, losses := fun _ => 0, toMove := 0, passed := fun _ => false }

def p (x y : Nat) (hx : x < 3 := by decide) (hy : y < 3 := by decide) : Pos 3 := (⟨x, hx⟩, ⟨y, hy⟩)

-- Player 0 fills player 1's last liberty at (0,1): the stone at (0,0) is captured.
#guard (play (at3 (ofRows ["1..", "0..", "..."])) (.place (p 0 1))).board (p 0 0) == .empty
#guard (play (at3 (ofRows ["1..", "0..", "..."])) (.place (p 0 1))).losses 1 == 1
-- Suicide is legal and costs the mover: player 0 plays into a point surrounded by 1 and 2.
#guard (play (at3 (ofRows [".1.", "2..", "..."])) (.place (p 0 0))).board (p 0 0) == .empty
#guard (play (at3 (ofRows [".1.", "2..", "..."])) (.place (p 0 0))).losses 0 == 1
-- A capture comes first: the placed stone at (0,0) has no empty neighbour, but it captures both of
-- player 1's stones, so it stays.
#guard (play (at3 (ofRows [".10", "10.", "0.."])) (.place (p 0 0))).board (p 0 0) == .stone 0
#guard (play (at3 (ofRows [".10", "10.", "0.."])) (.place (p 0 0))).losses 1 == 2
-- With three players, a move can capture two players' stones at once.
#guard (play (at3 (ofRows ["1.2", "0.0", "..."])) (.place (p 0 1))).losses 1 == 1
#guard (play (at3 (ofRows ["1.2", "0.0", "..."])) (.place (p 0 1))).losses 2 == 1
-- The turn passes to the next player, and back to the first after the last.
#guard (play (at3 (ofRows ["...", "...", "..."])) .pass).toMove == 1
#guard (play { at3 (ofRows ["...", "...", "..."]) with toMove := 2 } .pass).toMove == 0

end GoServer.Board
