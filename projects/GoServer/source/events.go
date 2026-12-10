package goserver

// Requirement refs: property:turns are logged as LeanFM events (LeanFM's selfhost.project.logs).
//
// GoServer logs as every LeanFM project app does: one LeanFM event line per protocol message,
// appended to logs/events.log under the project root, so LeanFM's MCP tools read it by the name
// GoServer/events and check it against the protocol while games run. Writing is best effort: a
// failure is counted and never reaches a game. No line carries a password, token or session id.

import (
	"bytes"
	"reflect"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
)

// EventLogEnabled says whether the app writes LeanFM event lines: only when DEBUG=1, read once at
// startup (selfhost.project.logs). A deployment that sets nothing pays no disk writes for them.
func EventLogEnabled(getenv func(string) string) bool {
	return getenv("DEBUG") == "1"
}

// EventLog appends event lines to one file.
type EventLog struct {
	mu       sync.Mutex
	f        *os.File
	req      atomic.Uint64 // request sessions
	Failures atomic.Uint64
}

// DefaultEventLogPath is logs/events.log in the project whose source directory is cwd.
func DefaultEventLogPath(cwd string) (string, error) {
	project := filepath.Clean(filepath.Join(cwd, ".."))
	if _, err := os.Stat(filepath.Join(project, "spec", "runtime.json")); err != nil {
		return "", errors.New("set GOSERVER_EVENT_LOG: the working directory is not the project's source directory")
	}
	return filepath.Join(project, "logs", "events.log"), nil
}

// OpenEventLog opens path for appending, creating its directory.
func OpenEventLog(path string) (*EventLog, error) {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, err
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return nil, err
	}
	return &EventLog{f: f}, nil
}

// Close closes the file.
func (l *EventLog) Close() error {
	if l == nil {
		return nil
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.f.Close()
}

// event is one line's fields after the marker, in the order LeanFM writes them.
type event struct {
	ID       string            `json:"id"`
	TS       string            `json:"ts"`
	Session  string            `json:"session"`
	Protocol string            `json:"protocol"`
	From     string            `json:"from,omitempty"`
	To       string            `json:"to,omitempty"`
	At       string            `json:"at,omitempty"`
	Act      bool              `json:"act,omitempty"`
	Label    string            `json:"label"`
	Cause    string            `json:"cause,omitempty"`
	Fields   map[string]any    `json:"fields,omitempty"`
}

// idPrefix names this process, so runs appended to one log never share an id (as LeanFM's own
// lines, writer@pid:N).
var eventSeq atomic.Uint64 // every event of the process, whatever log writes it

var idPrefix = "goserver@" + strconv.Itoa(os.Getpid()) + ":"

// write numbers e, appends it as one line and returns its id ("" when the log is off).
func (l *EventLog) write(e event) string {
	if l == nil {
		return ""
	}
	e.ID = idPrefix + strconv.FormatUint(eventSeq.Add(1), 10)
	e.TS = strconv.FormatInt(time.Now().UnixNano(), 10)
	b, err := json.Marshal(e)
	if err != nil {
		l.Failures.Add(1)
		return e.ID
	}
	line := append([]byte(`{"type":"leanFM",`), b[1:]...)
	line = append(line, '\n')
	l.mu.Lock()
	_, err = l.f.Write(line)
	l.mu.Unlock()
	if err != nil {
		l.Failures.Add(1)
	}
	return e.ID
}

// SetEventLog turns on the event log (main does; tests may).
func (s *ServerCore) SetEventLog(l *EventLog) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.events = l
	s.turnCause = make(map[string]string)
}

func turnSession(gameID string, seq uint64) string {
	return gameID + ":t" + strconv.FormatUint(seq, 10)
}

func num(n int) string { return strconv.Itoa(n) }

// logBotTurnLocked writes BotTurn for the turn's first bot dispatch (an autopilot rearm of the same
// turn writes nothing more). Called under s.mu.
func (s *ServerCore) logBotTurnLocked(g *game, seq uint64, seat, moveNo int, budget time.Duration) {
	if s.events == nil {
		return
	}
	key := turnSession(g.id, seq)
	if _, ok := s.turnCause[key]; ok {
		return
	}
	s.turnCause[key] = s.events.write(event{Session: key, Protocol: "Turn", From: "Server", To: "Bot", Label: "BotTurn",
		Fields: map[string]any{"turnSeq": strconv.FormatUint(seq, 10), "seat": num(seat), "moveNo": num(moveNo), "budgetMs": num(int(budget / time.Millisecond))}})
}

// logBotResultLocked writes BotMoveChosen (caused by the turn's BotTurn) and then Applied or Stale,
// and answers BotMoveChosen's id, the cause of an applied move's BotMoveNotice ("" when nothing was written).
func (s *ServerCore) logBotResultLocked(job botJob, res SearchResult, applied bool) string {
	if s.events == nil {
		return ""
	}
	key := turnSession(job.gameID, job.seq)
	cause, ok := s.turnCause[key]
	if !ok {
		return ""
	}
	delete(s.turnCause, key)
	kind, x, y := "pass", 0, 0
	if res.Move >= 0 && job.geom != nil {
		xx, yy := job.geom.XY(res.Move)
		kind, x, y = "place", xx, yy
	}
	chosen := s.events.write(event{Session: key, Protocol: "Turn", From: "Bot", To: "Server", Label: "BotMoveChosen", Cause: cause,
		Fields: map[string]any{"turnSeq": strconv.FormatUint(job.seq, 10), "kind": kind, "x": num(x), "y": num(y)}})
	label := "Stale"
	if applied {
		label = "Applied"
	}
	s.events.write(event{Session: key, Protocol: "Turn", At: "Server", Act: true, Label: label})
	return chosen
}

// logBotNoticeLocked writes an applied bot move's BotMoveNotice to Watcher, caused by its BotMoveChosen:
// once per move, whatever watchers noticeLocked reaches, since a notice may be lost.
// gameId is a Link minted by the game's own session, which this log does not hold, so no line carries
// it: the session's name (<gameId>:t<turnSeq>) says the game.
func (s *ServerCore) logBotNoticeLocked(job botJob, chosen string, rec MoveRecord) {
	if s.events == nil || chosen == "" {
		return
	}
	s.events.write(event{Session: turnSession(job.gameID, job.seq), Protocol: "Turn", From: "Server", To: "Watcher", Label: "BotMoveNotice", Cause: chosen,
		Fields: map[string]any{"moveNo": strconv.FormatUint(uint64(rec.MoveNo), 10), "seat": strconv.FormatUint(uint64(rec.Seat), 10),
			"kind": rec.Kind, "x": strconv.FormatUint(uint64(rec.X), 10), "y": strconv.FormatUint(uint64(rec.Y), 10)}})
}

// logServerTurnLocked writes a turn the server ends itself (Passed, ClockRanOut), unless a bot was
// asked to play it: that turn is a BotTurnP and ends as Applied or Stale.
func (s *ServerCore) logServerTurnLocked(g *game, seq uint64, label string) {
	if s.events == nil {
		return
	}
	key := turnSession(g.id, seq)
	if _, ok := s.turnCause[key]; ok {
		return
	}
	s.events.write(event{Session: key, Protocol: "Turn", At: "Server", Act: true, Label: label})
}

// requestProtocols names, for each request answered on its own, the protocol a session of it follows
// (property:requests are logged as LeanFM events). A request of a longer conversation is not here.
var requestProtocols = map[string]string{
	"CreateRoom": "CreateRoomP", "ListGames": "ListGamesP", "SendRoomChat": "RoomChatP", "TakeSeat": "TakeSeatP",
	"SetAutopilot": "SetAutopilotP", "ProposeMerge": "ProposeMergeP", "RespondMerge": "RespondMergeP",
	"GetGameState": "GameStateP", "PlayMove": "PlayMoveP", "WatchGame": "WatchGameP",
}

// eventFields are a message's JSON fields that a log line may carry: strings, whole numbers as decimal
// strings and booleans; never sessionId or gameId (Links minted in sessions the log does not hold), a
// password, or a list or object.
func eventFields(msg any) map[string]any {
	b, err := json.Marshal(msg)
	if err != nil {
		return nil
	}
	var all map[string]any
	d := json.NewDecoder(bytes.NewReader(b))
	d.UseNumber()
	if d.Decode(&all) != nil {
		return nil
	}
	out := map[string]any{}
	for k, v := range all {
		switch k {
		case "sessionId", "gameId", "password":
			continue
		}
		switch x := v.(type) {
		case string, bool:
			out[k] = x
		case json.Number:
			if _, err := strconv.ParseInt(x.String(), 10, 64); err == nil {
				out[k] = x.String()
			} else if _, err := strconv.ParseUint(x.String(), 10, 64); err == nil {
				out[k] = x.String()
			}
		}
	}
	return out
}

// logRequest writes a request answered on its own as the first event of a fresh session of its
// protocol and answers that session and the event's id; ok is false when the request is not logged.
func (s *ServerCore) logRequest(request any) (session, id string, ok bool) {
	s.mu.Lock()
	l := s.events
	s.mu.Unlock()
	name := reflect.TypeOf(request).Name()
	protocol, known := requestProtocols[name]
	if l == nil || !known {
		return "", "", false
	}
	session = "goserver-req:" + strconv.FormatUint(l.req.Add(1), 10)
	id = l.write(event{Session: session, Protocol: protocol, From: "Person", To: "Server", Label: name, Fields: eventFields(request)})
	return session, id, true
}

// logAnswer writes a request's answer, caused by the request's event, in the request's session.
func (s *ServerCore) logAnswer(request, answer any, session, cause string) {
	protocol := requestProtocols[reflect.TypeOf(request).Name()]
	s.mu.Lock()
	l := s.events
	s.mu.Unlock()
	l.write(event{Session: session, Protocol: protocol, From: "Server", To: "Person", Label: reflect.TypeOf(answer).Name(), Cause: cause, Fields: eventFields(answer)})
	if p, ok := answer.(MovePlayed); ok {
		l.write(event{Session: session, Protocol: protocol, From: "Server", To: "Watcher", Label: "MoveNotice", Cause: cause,
			Fields: eventFields(MoveNotice{MoveNo: p.MoveNo, Seat: p.Seat, Kind: p.Kind, X: p.X, Y: p.Y})})
	}
}
