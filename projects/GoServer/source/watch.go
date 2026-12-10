package goserver

// Requirement refs: property:watchers are told of played moves; property:a cut stream only slows the viewer;
// proof:a refused move never notifies; proof:watching never crosses authority or scope;
// proof:a slow watcher never delays play; proof:watch streams are never unbounded;
// proof:a watch stream never outlives its client or the server.
//
// A watcher is one open watch stream: protocol WatchGameP opens it, and PlayMoveP's MoveNotice and
// BotTurnP's BotMoveNotice go to it. A notice only says "fetch GameState now"; it may be lost, so nothing depends on it. ServerCore
// offers each notice without blocking: a watcher whose queue is full is dropped, its channel closed,
// and its browser reconnects and fetches the state again.

const (
	// WatcherQueue is how many notices a watcher may have waiting before it is dropped.
	WatcherQueue = 32
	// MaxWatchersPerSession bounds the streams one session holds open.
	MaxWatchersPerSession = 4
	// MaxWatchersPerGame bounds the streams open on one game.
	MaxWatchersPerGame = 256
)

type WatchGame struct {
	SessionID string `json:"sessionId"`
	GameID    string `json:"gameId"`
	RequestID uint64 `json:"requestId"`
}
type WatchStarted struct {
	GameID    string `json:"gameId"`
	MoveNo    uint32 `json:"moveNo"`
	RequestID uint64 `json:"requestId"`
}
type MoveNotice struct {
	GameID string `json:"gameId"`
	MoveNo uint32 `json:"moveNo"`
	Seat   uint32 `json:"seat"`
	Kind   string `json:"kind"`
	X      uint32 `json:"x"`
	Y      uint32 `json:"y"`
	// Bot marks a bot's or an autopilot's move, written as BotMoveNotice with the same fields.
	Bot bool `json:"-"`
}

// Event is the server-sent event name the notice is written with.
func (n MoveNotice) Event() string {
	if n.Bot {
		return "BotMoveNotice"
	}
	return "MoveNotice"
}

type watcher struct {
	session, game string
	ch            chan MoveNotice
}

// Watcher is an open watch stream, drained by the HTTP layer; Close unregisters it.
type Watcher struct {
	s *ServerCore
	w *watcher
}

// Notices is closed when the watcher is dropped: its queue was full, its session ended, or the
// server shut down.
func (w *Watcher) Notices() <-chan MoveNotice { return w.w.ch }

// Close unregisters the watcher; calling it again does nothing.
func (w *Watcher) Close() {
	w.s.mu.Lock()
	defer w.s.mu.Unlock()
	w.s.dropWatcherLocked(w.w)
}

// Watch opens a watch stream for a person who may read the game's state, under the same rule as
// GetGameState, within the stream limits. It answers the Watcher and WatchStarted, or nil and
// RequestRejected.
func (s *ServerCore) Watch(r WatchGame) (*Watcher, any) {
	session, cause, logged := s.logRequest(r)
	w, answer := s.watch(r)
	if logged {
		s.logAnswer(r, answer, session, cause)
	}
	return w, answer
}

func (s *ServerCore) watch(r WatchGame) (*Watcher, any) {
	if r.RequestID == 0 {
		return nil, reject(0, "invalid_request_id", "watch_game")
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	identity, ok := s.sessions[r.SessionID]
	if !ok {
		return nil, reject(r.RequestID, "unauthorized", "watch_game")
	}
	g, _ := s.findGame(r.GameID)
	if g == nil || !g.members[identity] {
		return nil, reject(r.RequestID, "forbidden", "watch_game")
	}
	if s.closed {
		return nil, reject(r.RequestID, "busy", "watch_game")
	}
	if s.watchers == nil {
		s.watchers = make(map[string]map[*watcher]bool)
		s.watchCounts = make(map[string]int)
	}
	if s.watchCounts[r.SessionID] >= MaxWatchersPerSession || len(s.watchers[g.id]) >= MaxWatchersPerGame {
		return nil, reject(r.RequestID, "busy", "watch_game")
	}
	w := &watcher{session: r.SessionID, game: g.id, ch: make(chan MoveNotice, WatcherQueue)}
	if s.watchers[g.id] == nil {
		s.watchers[g.id] = make(map[*watcher]bool)
	}
	s.watchers[g.id][w] = true
	s.watchCounts[r.SessionID]++
	moveNo := uint32(0)
	if g.play != nil {
		moveNo = uint32(g.play.state.MoveNo)
	}
	return &Watcher{s: s, w: w}, WatchStarted{GameID: g.id, MoveNo: moveNo, RequestID: r.RequestID}
}

// SessionLive says whether a session is still signed in; a stream checks it on each keepalive.
func (s *ServerCore) SessionLive(session string) bool {
	_, ok := s.identityFor(session)
	return ok
}

// WatcherCount is the number of open watch streams on a game, for tests.
func (s *ServerCore) WatcherCount(gameID string) int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return len(s.watchers[gameID])
}

// noticeLocked offers the move to every watcher of the game without blocking. Called under s.mu
// on PlayMove's success path (bot false) and when a bot's result is applied (bot true) only.
func (s *ServerCore) noticeLocked(gameID string, rec MoveRecord, bot bool) {
	n := MoveNotice{GameID: gameID, MoveNo: rec.MoveNo, Seat: rec.Seat, Kind: rec.Kind, X: rec.X, Y: rec.Y, Bot: bot}
	for w := range s.watchers[gameID] {
		select {
		case w.ch <- n:
		default:
			// a slow watcher never holds up the move or the others: it is dropped and reconnects
			s.dropWatcherLocked(w)
		}
	}
}

// dropWatcherLocked unregisters w and closes its channel, once.
func (s *ServerCore) dropWatcherLocked(w *watcher) {
	set := s.watchers[w.game]
	if !set[w] {
		return
	}
	delete(set, w)
	if len(set) == 0 {
		delete(s.watchers, w.game)
	}
	if s.watchCounts[w.session]--; s.watchCounts[w.session] <= 0 {
		delete(s.watchCounts, w.session)
	}
	close(w.ch)
}

// dropSessionWatchersLocked ends every stream of a session that has ended.
func (s *ServerCore) dropSessionWatchersLocked(session string) {
	if s.watchCounts[session] == 0 {
		return
	}
	for _, set := range s.watchers {
		for w := range set {
			if w.session == session {
				s.dropWatcherLocked(w)
			}
		}
	}
}

// dropAllWatchersLocked ends every stream, at shutdown.
func (s *ServerCore) dropAllWatchersLocked() {
	for _, set := range s.watchers {
		for w := range set {
			s.dropWatcherLocked(w)
		}
	}
}
