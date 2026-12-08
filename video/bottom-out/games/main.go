// Plays one 4-player 11 by 11 game between GoServer's own Search bots, 150 ms a move, and writes
// every position as JSON to the path given (video/bottom-out/capture.py runs it).
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"time"

	gs "github.com/leanfm/goserver"
)

// Frame is one position after a move. Cells are row-major: 0 empty, 1..4 the engine's seats,
// which are players 0..3.
type Frame struct {
	Cells    []int8 `json:"cells"`
	Move     []int  `json:"move"` // [x, y], or [] for a pass
	Seat     int    `json:"seat"`
	Losses   []int  `json:"losses"`
	Captured int    `json:"captured"`
}

// Game is a whole game: its seed, every position, and the final score.
type Game struct {
	N         int     `json:"n"`
	Players   int     `json:"players"`
	BudgetMs  int64   `json:"budgetMs"`
	Seed      int64   `json:"seed"`
	Frames    []Frame `json:"frames"`
	Score     []int   `json:"score"`
	Territory []int   `json:"territory"`
}

func cells(g *gs.Geom, s *gs.State) []int8 {
	out := make([]int8, 0, g.N*g.N)
	for y := 0; y < g.N; y++ {
		for x := 0; x < g.N; x++ {
			i, _ := g.Point(x, y)
			out = append(out, s.Cells[i])
		}
	}
	return out
}

func play(n, k int, seed int64, budget time.Duration) Game {
	g := gs.GeomFor(n)
	s := gs.NewState(g, k, true)
	w := gs.NewWork(g)
	hist := map[uint64]bool{g.Key(s): true}
	game := Game{N: n, Players: k, BudgetMs: budget.Milliseconds(), Seed: seed}
	game.Frames = append(game.Frames, Frame{Cells: cells(g, s), Move: []int{}, Losses: make([]int, k)})
	for i := 0; !g.Terminal(s); i++ {
		res := gs.Search(g, s, gs.SearchParams{Budget: budget, C: 0.7, T: 4, Mode: "margin", Seed: seed*1000 + int64(i), History: hist})
		seat := s.ToMove
		m := res.Move
		if m != gs.MovePass && !g.IsLegal(s, m) {
			m = gs.MovePass
		}
		r := w.Play(s, m)
		hist[g.Key(s)] = true
		mv := []int{}
		if m >= 0 {
			x, y := g.XY(m)
			mv = []int{x, y}
		}
		f := Frame{Cells: cells(g, s), Move: mv, Seat: seat, Captured: r.Captured}
		for p := 1; p <= k; p++ {
			f.Losses = append(f.Losses, s.Losses[p])
		}
		game.Frames = append(game.Frames, f)
	}
	sc := w.Score(s, true)
	for p := 1; p <= k; p++ {
		game.Score = append(game.Score, sc.Scores[p])
		game.Territory = append(game.Territory, sc.Territory[p])
	}
	return game
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: games <out.json>")
		os.Exit(2)
	}
	game := play(11, 4, 1, 150*time.Millisecond)
	b, err := json.Marshal(game)
	if err == nil {
		err = os.WriteFile(os.Args[1], b, 0o644)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Println("moves", len(game.Frames)-1, "score", game.Score, "territory", game.Territory)
}
