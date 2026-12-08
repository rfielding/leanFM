package goserver

// Requirement refs: property:watchers are told of played moves; property:watchers are told of bot moves; proof:a refused move never notifies;
// proof:watching never crosses authority or scope; proof:a slow watcher never delays play;
// proof:watch streams are never unbounded; proof:a watch stream never outlives its client or the server.

import (
	"testing"
	"time"
)

// playingTable is a 5 by 5 game of alice (seat 1) and bob (seat 2), started, alice to move.
func playingTable(t *testing.T) *table {
	t.Helper()
	tb, _ := seatedTable(t, 2, "alice", "bob")
	if _, ok := tb.s.Handle(StartGame{SessionID: tb.alice, GameID: tb.game, RequestID: tb.id()}).(GameStarted); !ok {
		t.Fatal("start rejected")
	}
	return tb
}

func (tb *table) watch(t *testing.T, who string) *Watcher {
	t.Helper()
	w, answer := tb.s.Watch(WatchGame{SessionID: who, GameID: tb.game, RequestID: tb.id()})
	if w == nil {
		t.Fatalf("watch rejected: %#v", answer)
	}
	return w
}

func (tb *table) place(t *testing.T, who string, x, y uint32) any {
	t.Helper()
	no := tb.state(t, who).MoveNo
	return tb.s.Handle(PlayMove{SessionID: who, GameID: tb.game, MoveNo: no, Kind: "place", X: x, Y: y, RequestID: tb.id()})
}

func pending(w *Watcher) int { return len(w.w.ch) }

func TestWatcherIsToldOfAPlayedMove(t *testing.T) {
	tb := playingTable(t)
	w := tb.watch(t, tb.bob)
	other := newTable(t, CreateGame{BoardSize: 5, Seats: 2})
	elsewhere := other.watch(t, other.alice)
	if _, ok := tb.place(t, tb.alice, 2, 2).(MovePlayed); !ok {
		t.Fatal("move refused")
	}
	select {
	case n := <-w.Notices():
		if n.GameID != tb.game || n.MoveNo != 0 || n.Seat != 1 || n.Kind != "place" || n.X != 2 || n.Y != 2 {
			t.Fatalf("notice: %+v", n)
		}
	default:
		t.Fatal("no notice after a played move")
	}
	if pending(elsewhere) != 0 {
		t.Fatal("a watcher of another game was told")
	}
}

func TestRefusedMoveNotifiesNoOne(t *testing.T) {
	tb := playingTable(t)
	w := tb.watch(t, tb.alice)
	// out of turn, then a played move and its replay, then an occupied point
	if code(tb.place(t, tb.bob, 0, 0)) != "not_your_turn" {
		t.Fatal("out of turn accepted")
	}
	move := PlayMove{SessionID: tb.alice, GameID: tb.game, MoveNo: 0, Kind: "place", X: 1, Y: 1, RequestID: tb.id()}
	tb.s.Handle(move)
	<-w.Notices()
	if _, ok := tb.s.Handle(move).(MovePlayed); !ok {
		t.Fatal("replay did not return the cached answer")
	}
	if code(tb.place(t, tb.bob, 1, 1)) != "occupied" {
		t.Fatal("occupied point accepted")
	}
	if n := pending(w); n != 0 {
		t.Fatalf("%d notices after refused and replayed moves", n)
	}
}

func TestWatchIsAuthorizedLikeGameState(t *testing.T) {
	tb := playingTable(t)
	for name, r := range map[string]WatchGame{
		"unknown session": {SessionID: "nope", GameID: tb.game, RequestID: tb.id()},
		"outsider":        {SessionID: tb.eve, GameID: tb.game, RequestID: tb.id()},
		"unknown game":    {SessionID: tb.alice, GameID: "game-404", RequestID: tb.id()},
		"no request id":   {SessionID: tb.alice, GameID: tb.game},
	} {
		w, answer := tb.s.Watch(r)
		if w != nil || code(answer) == "" {
			t.Fatalf("%s: watch accepted", name)
		}
		if gs := tb.s.Handle(GetGameState{SessionID: r.SessionID, GameID: r.GameID, RequestID: r.RequestID}); code(gs) == "" {
			t.Fatalf("%s: GetGameState accepted where Watch refused", name)
		}
	}
	if tb.s.WatcherCount(tb.game) != 0 {
		t.Fatal("a refused watch registered")
	}
}

func TestSlowWatcherIsDroppedWithoutBlocking(t *testing.T) {
	tb := playingTable(t)
	slow, quick := tb.watch(t, tb.bob), tb.watch(t, tb.alice)
	// the slow watcher's queue is full: WatcherQueue notices it never reads
	tb.s.mu.Lock()
	for i := 0; i < WatcherQueue; i++ {
		select {
		case slow.w.ch <- MoveNotice{}:
		default:
			t.Fatal("queue smaller than WatcherQueue")
		}
	}
	tb.s.mu.Unlock()
	done := make(chan any, 1)
	go func() { done <- tb.place(t, tb.alice, 0, 0) }()
	select {
	case r := <-done:
		if _, ok := r.(MovePlayed); !ok {
			t.Fatalf("move: %#v", r)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("a slow watcher blocked the move")
	}
	if n := <-quick.Notices(); n.MoveNo != 0 {
		t.Fatalf("quick watcher: %+v", n)
	}
	for range slow.Notices() { // drains what was queued, then finds the channel closed
	}
	if tb.s.WatcherCount(tb.game) != 1 {
		t.Fatalf("watchers: %d, want the quick one only", tb.s.WatcherCount(tb.game))
	}
}

func TestWatchLimitsAreEnforced(t *testing.T) {
	tb := playingTable(t)
	for i := 0; i < MaxWatchersPerSession; i++ {
		tb.watch(t, tb.alice)
	}
	if w, answer := tb.s.Watch(WatchGame{SessionID: tb.alice, GameID: tb.game, RequestID: tb.id()}); w != nil || code(answer) != "busy" {
		t.Fatal("a session opened more than MaxWatchersPerSession streams")
	}
	tb.s.mu.Lock()
	for len(tb.s.watchers[tb.game]) < MaxWatchersPerGame {
		tb.s.watchers[tb.game][&watcher{session: "filler", game: tb.game, ch: make(chan MoveNotice, 1)}] = true
	}
	tb.s.mu.Unlock()
	if w, answer := tb.s.Watch(WatchGame{SessionID: tb.bob, GameID: tb.game, RequestID: tb.id()}); w != nil || code(answer) != "busy" {
		t.Fatal("a game took more than MaxWatchersPerGame streams")
	}
}

func TestUnwatchAndDisconnectUnregister(t *testing.T) {
	tb := playingTable(t)
	w := tb.watch(t, tb.alice)
	w.Close()
	w.Close() // twice is harmless
	if tb.s.WatcherCount(tb.game) != 0 {
		t.Fatal("closed watcher still registered")
	}
	if _, open := <-w.Notices(); open {
		t.Fatal("closed watcher's channel still open")
	}
	tb.watch(t, tb.alice) // the slot is free again
}

func TestCloseEndsWatchers(t *testing.T) {
	tb := playingTable(t)
	w := tb.watch(t, tb.bob)
	tb.s.Close()
	if _, open := <-w.Notices(); open {
		t.Fatal("watcher outlived the server")
	}
	if w2, _ := tb.s.Watch(WatchGame{SessionID: tb.bob, GameID: tb.game, RequestID: tb.id()}); w2 != nil {
		t.Fatal("watch opened after shutdown")
	}
}

func TestSignOutEndsWatchers(t *testing.T) {
	tb := playingTable(t)
	w := tb.watch(t, tb.bob)
	keep := tb.watch(t, tb.alice)
	tb.s.Handle(SignOut{SessionID: tb.bob, RequestID: tb.id()})
	if _, open := <-w.Notices(); open {
		t.Fatal("watcher outlived its session")
	}
	if tb.s.SessionLive(tb.bob) || tb.s.WatcherCount(tb.game) != 1 || pending(keep) != 0 {
		t.Fatal("sign-out ended the wrong watchers")
	}
}

func TestWatcherIsToldOfABotMove(t *testing.T) {
	tb := newTable(t, CreateGame{BoardSize: 5, Seats: 2})
	tb.s.botBudgetOverride = 5 * time.Millisecond
	tb.s.Handle(TakeSeat{SessionID: tb.alice, GameID: tb.game, Seat: 2, RequestID: tb.id()})
	w := tb.watch(t, tb.alice)
	tb.s.Handle(StartGame{SessionID: tb.alice, GameID: tb.game, RequestID: tb.id()})
	// seat 1 is a bot's: its first move is applied and told, marked Bot
	select {
	case n := <-w.Notices():
		if !n.Bot || n.Event() != "BotMoveNotice" || n.GameID != tb.game || n.MoveNo != 0 || n.Seat != 1 {
			t.Fatalf("notice: %+v", n)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("no notice after the bot's move")
	}
}

func TestStaleBotResultNotifiesNoOne(t *testing.T) {
	tb := playingTable(t)
	w := tb.watch(t, tb.alice)
	tb.s.mu.RLock()
	g, _ := tb.s.findGame(tb.game)
	seq := g.play.turnSeq
	tb.s.mu.RUnlock()
	// a result for an old turn revision, and one for a seat no bot controls, are applied to nothing
	tb.s.applyBotResult(botJob{gameID: tb.game, seq: seq + 1}, SearchResult{})
	tb.s.applyBotResult(botJob{gameID: tb.game, seq: seq}, SearchResult{})
	if n := pending(w); n != 0 {
		t.Fatalf("%d notices after stale bot results", n)
	}
	if tb.state(t, tb.alice).MoveNo != 0 {
		t.Fatal("a stale bot result changed the game")
	}
}
