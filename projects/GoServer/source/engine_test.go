package goserver

// Requirement refs: property:play_move rules; game rules markdown.

import (
	"testing"
	"time"
)

func place(t *testing.T, g *Geom, w *Work, s *State, seat, x, y int) PlayResult {
	t.Helper()
	s.ToMove = seat
	m, ok := g.Point(x, y)
	if !ok || !g.IsLegal(s, m) {
		t.Fatalf("illegal %d,%d for %d", x, y, seat)
	}
	return w.Play(s, m)
}

func TestCaptureCountsVictimLosses(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 3, false)
	place(t, g, w, s, 2, 1, 1)
	place(t, g, w, s, 1, 0, 1)
	place(t, g, w, s, 1, 2, 1)
	place(t, g, w, s, 3, 1, 0) // a third colour also surrounds
	r := place(t, g, w, s, 1, 1, 2)
	if r.Captured != 1 || s.Losses[2] != 1 || s.Losses[1] != 0 {
		t.Fatalf("capture: %+v losses %v", r, s.Losses)
	}
}

func TestWallBoundsAndSuicideIsLegalButCosts(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 2, false)
	place(t, g, w, s, 1, 1, 0)
	place(t, g, w, s, 1, 0, 1)
	r := place(t, g, w, s, 2, 0, 0) // corner: walls plus two black stones
	if r.Suicide != 1 || s.Losses[2] != 1 {
		t.Fatalf("suicide: %+v losses %v", r, s.Losses)
	}
	if _, ok := g.Point(5, 0); ok {
		t.Fatal("off-board point accepted")
	}
}

func TestTerritoryMinusLosses(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 2, false)
	// Black wall on column 1: both empty sides border only Black (5 + 15 points).
	for y := 0; y < 5; y++ {
		place(t, g, w, s, 1, 1, y)
	}
	s.Losses[1] = 2
	sc := w.Score(s, true)
	if sc.Territory[1] != 20 || sc.Scores[1] != 18 || sc.Territory[2] != 0 {
		t.Fatalf("score: terr %v scores %v", sc.Territory, sc.Scores)
	}
	m, _ := g.Point(0, 0)
	if sc.Owner[m] != 1 {
		t.Fatal("owner map")
	}
}

func TestSimpleKo(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 2, true)
	// classic ko shape around (1,1)/(2,1)
	place(t, g, w, s, 1, 1, 0)
	place(t, g, w, s, 1, 0, 1)
	place(t, g, w, s, 1, 1, 2)
	place(t, g, w, s, 2, 2, 0)
	place(t, g, w, s, 2, 3, 1)
	place(t, g, w, s, 2, 2, 2)
	place(t, g, w, s, 2, 1, 1)
	r := place(t, g, w, s, 1, 2, 1) // black captures at (1,1)
	if r.Captured != 1 {
		t.Fatalf("ko capture: %+v", r)
	}
	m, _ := g.Point(1, 1)
	if s.ToMove != 2 || g.IsLegal(s, m) {
		t.Fatal("immediate ko recapture must be illegal")
	}
}

func TestPassesEndTheGame(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 3, false)
	for i := 0; i < 3; i++ {
		if g.Terminal(s) {
			t.Fatal("ended early")
		}
		w.Play(s, MovePass)
	}
	if !g.Terminal(s) {
		t.Fatal("all passed but not terminal")
	}
	s2 := NewState(g, 2, false)
	w.Play(s2, MoveTimeout)
	if g.Terminal(s2) {
		t.Fatal("one timeout must not end")
	}
	w.Play(s2, MoveTimeout)
	if !g.Terminal(s2) || !s2.Abandoned() {
		t.Fatal("a full round of timeouts abandons")
	}
}

func TestSearchCapturesAtari(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 2, false)
	place(t, g, w, s, 2, 2, 2)
	place(t, g, w, s, 1, 1, 2)
	place(t, g, w, s, 1, 3, 2)
	place(t, g, w, s, 1, 2, 1)
	s.ToMove = 1
	// a time budget, not a count: under the race detector on a loaded CI machine 300 ms gave only
	// about 600 iterations, too few to find the capture
	res := Search(g, s, SearchParams{Budget: 2 * time.Second, Seed: 1})
	want, _ := g.Point(2, 3)
	if res.Move != want || res.Iterations == 0 {
		x, y := g.XY(res.Move)
		t.Fatalf("expected capture at 2,3, got %d (%d,%d) after %d", res.Move, x, y, res.Iterations)
	}
}

// Requirement refs: property:bot results are bound to their turn (search quality); Implementation gameplay decision on saturated rewards.
func TestWinningBotPassesInsteadOfFillingItsTerritory(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 2, false)
	// Seat 1 walls off the whole board on column 1 and row 1; seat 2 has nothing.
	for y := 0; y < 5; y++ {
		place(t, g, w, s, 1, 1, y)
	}
	for x := 2; x < 5; x++ {
		place(t, g, w, s, 1, x, 1)
	}
	s.ToMove = 2
	w.Play(s, MovePass) // seat 2 passes; seat 1 to move
	// as the atari test: 2 s is enough under the race detector
	res := Search(g, s, SearchParams{Budget: 2 * time.Second, Seed: 3})
	if res.Move != MovePass {
		x, y := g.XY(res.Move)
		t.Fatalf("a won position should pass, got %d,%d (top %+v)", x, y, res.Top[0])
	}
}

// spec/Board.lean's mark-first position, in the corner of a 5x5 board (seat s is Lean's player
// s-1; seat 1 also holds 3,0 and 3,1 so seat 3's group has no liberty off the 3x3 corner):
//
//	2 2 3 1
//	2 . 3 1
//	1 1 1
//
// Seat 1 plays the centre. Seats 2 and 3 are both dead on the board with the stone placed;
// removing seat 2's group first would give seat 3's a liberty at 1,0.
func TestDeadGroupsAreAllMarkedBeforeAnyIsRemoved(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 3, false)
	for _, st := range []struct{ x, y, seat int }{
		{0, 0, 2}, {1, 0, 2}, {2, 0, 3}, {3, 0, 1},
		{0, 1, 2}, {2, 1, 3}, {3, 1, 1},
		{0, 2, 1}, {1, 2, 1}, {2, 2, 1},
	} {
		m, _ := g.Point(st.x, st.y)
		s.Cells[m] = int8(st.seat)
	}
	r := place(t, g, w, s, 1, 1, 1)
	if r.Captured != 5 || s.Losses[2] != 3 || s.Losses[3] != 2 || r.Suicide != 0 {
		t.Fatalf("mark first: %+v losses %v", r, s.Losses)
	}
	for _, p := range [][2]int{{0, 0}, {1, 0}, {2, 0}, {0, 1}, {2, 1}} {
		if m, _ := g.Point(p[0], p[1]); s.Cells[m] != Open {
			t.Fatalf("%v still holds %d", p, s.Cells[m])
		}
	}
}

// One group touching the placed stone on three sides (west, north and east) is judged and
// counted once: the four judgements share one scratch board, as in spec/Board.lean.
//
//	2 2 2 1
//	2 . 2 1
//	1 1 1
func TestOneGroupOnSeveralSidesIsCapturedOnce(t *testing.T) {
	g := GeomFor(5)
	w := NewWork(g)
	s := NewState(g, 2, false)
	for _, st := range []struct{ x, y, seat int }{
		{0, 0, 2}, {1, 0, 2}, {2, 0, 2}, {3, 0, 1},
		{0, 1, 2}, {2, 1, 2}, {3, 1, 1},
		{0, 2, 1}, {1, 2, 1}, {2, 2, 1},
	} {
		m, _ := g.Point(st.x, st.y)
		s.Cells[m] = int8(st.seat)
		s.Hash ^= g.zob[m*(MaxPlayers+1)+st.seat]
	}
	r := place(t, g, w, s, 1, 1, 1)
	if r.Captured != 5 || s.Losses[2] != 5 || r.Victims[2] != 5 {
		t.Fatalf("captured once: %+v losses %v", r, s.Losses)
	}
	empty := NewState(g, 2, false)
	m, _ := g.Point(1, 1)
	want := empty.Hash
	for _, p := range [][2]int{{3, 0}, {3, 1}, {0, 2}, {1, 2}, {2, 2}, {1, 1}} {
		q, _ := g.Point(p[0], p[1])
		want ^= g.zob[q*(MaxPlayers+1)+1]
	}
	if s.Hash != want || s.Cells[m] != 1 {
		t.Fatalf("hash after capture %x, want %x", s.Hash, want)
	}
}
