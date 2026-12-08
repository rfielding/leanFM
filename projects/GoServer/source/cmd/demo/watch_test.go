package main

// Requirement refs: property:watchers are told of played moves; property:a cut stream only slows the viewer;
// proof:a watch stream never outlives its client or the server; proof:watching never crosses authority or scope.

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"github.com/leanfm/goserver"
	"net"
	"net/http"
	"runtime"
	"strings"
	"testing"
	"time"
)

// eventually waits, polling, until cond holds or the deadline passes.
func eventually(t *testing.T, what string, cond func() bool) {
	t.Helper()
	deadline := time.After(10 * time.Second)
	tick := time.NewTicker(5 * time.Millisecond)
	defer tick.Stop()
	for !cond() {
		select {
		case <-deadline:
			t.Fatalf("%s: not within 10 s", what)
		case <-tick.C:
		}
	}
}

// A real server with the short-request timeouts much shorter than the stream: WatchStarted comes
// first, keepalives keep it open past ReadTimeout and WriteTimeout, a played move arrives as an
// event: MoveNotice, and a client that goes away leaves no watcher and no goroutine behind.
func TestWatchGameStreamsServerSentEvents(t *testing.T) {
	old := watchKeepalive
	watchKeepalive = 40 * time.Millisecond
	defer func() { watchKeepalive = old }()
	core := goserver.NewServer()
	defer core.Close()
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	_, port, _ := net.SplitHostPort(ln.Addr().String())
	srv := &http.Server{Handler: newHandler(core, port), ReadTimeout: 200 * time.Millisecond, WriteTimeout: 200 * time.Millisecond}
	go srv.Serve(ln)
	defer srv.Close()
	base := "http://127.0.0.1:" + port

	alice, _ := core.IssueSession("alice")
	bob, _ := core.IssueSession("bob")
	eve, _ := core.IssueSession("eve")
	n := uint64(0)
	id := func() uint64 { n++; return n }
	for _, who := range []string{alice, bob, eve} {
		core.Handle(goserver.EnterRoom{SessionID: who, RoomID: "lobby", RequestID: id()})
	}
	game := core.Handle(goserver.CreateGame{SessionID: alice, RoomID: "lobby", GameName: "watched", BoardSize: 5, Seats: 2, MainTimeMS: 60000, RequestID: id()}).(goserver.GameCreated).GameID
	core.Handle(goserver.JoinGame{SessionID: bob, GameID: game, RequestID: id()})
	core.Handle(goserver.TakeSeat{SessionID: alice, GameID: game, Seat: 1, RequestID: id()})
	core.Handle(goserver.TakeSeat{SessionID: bob, GameID: game, Seat: 2, RequestID: id()})
	core.Handle(goserver.StartGame{SessionID: alice, GameID: game, RequestID: id()})

	post := func(ctx context.Context, body any) *http.Response {
		b, _ := json.Marshal(body)
		r, _ := http.NewRequestWithContext(ctx, "POST", base+"/api/watch_game", bytes.NewReader(b))
		r.Header.Set("Content-Type", "application/json")
		resp, err := http.DefaultClient.Do(r)
		if err != nil {
			t.Fatal(err)
		}
		return resp
	}
	// negative: a person outside the game gets an ordinary JSON rejection and no stream
	refused := post(context.Background(), map[string]any{"sessionId": eve, "gameId": game, "requestId": 1})
	var rej map[string]any
	_ = json.NewDecoder(refused.Body).Decode(&rej)
	refused.Body.Close()
	if refused.StatusCode != 200 || rej["code"] != "forbidden" || !strings.HasPrefix(refused.Header.Get("Content-Type"), "application/json") {
		t.Fatalf("outsider: %d %v", refused.StatusCode, rej)
	}

	before := runtime.NumGoroutine()
	ctx, cancel := context.WithCancel(context.Background())
	resp := post(ctx, map[string]any{"sessionId": bob, "gameId": game, "requestId": 2})
	for k, v := range map[string]string{"Content-Type": "text/event-stream", "Cache-Control": "no-cache", "X-Accel-Buffering": "no"} {
		if got := resp.Header.Get(k); got != v {
			t.Fatalf("%s: %q, want %q", k, got, v)
		}
	}
	rd := bufio.NewReader(resp.Body)
	// next reads one event (name and data), counting the keepalive comments before it
	next := func() (string, string, int) {
		name, data, comments := "", "", 0
		for {
			line, err := rd.ReadString('\n')
			if err != nil {
				t.Fatalf("stream ended: %v", err)
			}
			line = strings.TrimRight(line, "\n")
			switch {
			case strings.HasPrefix(line, ":"):
				comments++
			case strings.HasPrefix(line, "event: "):
				name = strings.TrimPrefix(line, "event: ")
			case strings.HasPrefix(line, "data: "):
				data = strings.TrimPrefix(line, "data: ")
			case line == "" && name != "":
				return name, data, comments
			}
		}
	}
	name, data, _ := next()
	var started goserver.WatchStarted
	if name != "WatchStarted" || json.Unmarshal([]byte(data), &started) != nil || started.GameID != game || started.MoveNo != 0 || started.RequestID != 2 {
		t.Fatalf("first event: %s %s", name, data)
	}
	// stay open past ReadTimeout and WriteTimeout, on keepalives, before the move
	opened := time.Now()
	for comments := 0; time.Since(opened) < 600*time.Millisecond; {
		line, err := rd.ReadString('\n')
		if err != nil {
			t.Fatalf("stream cut after %v: %v", time.Since(opened), err)
		}
		if strings.HasPrefix(line, ":") {
			comments++
		}
	}
	core.Handle(goserver.PlayMove{SessionID: alice, GameID: game, MoveNo: 0, Kind: "place", X: 2, Y: 3, RequestID: id()})
	name, data, _ = next()
	var notice goserver.MoveNotice
	if name != "MoveNotice" || json.Unmarshal([]byte(data), &notice) != nil || notice.GameID != game || notice.MoveNo != 0 || notice.Seat != 1 || notice.X != 2 || notice.Y != 3 {
		t.Fatalf("notice: %s %s", name, data)
	}
	// the client goes away: the watcher is unregistered and the handler's goroutine ends
	cancel()
	resp.Body.Close()
	eventually(t, "watcher unregistered after disconnect", func() bool { return core.WatcherCount(game) == 0 })
	http.DefaultClient.CloseIdleConnections()
	eventually(t, "no goroutine left", func() bool { return runtime.NumGoroutine() <= before })
}

// A watch stream ends when the server shuts down, and when its session signs out.
func TestWatchStreamEndsAtShutdownAndSignOut(t *testing.T) {
	core := goserver.NewServer()
	h := newHandler(core, "8081")
	token := call(t, h, "/api/issue_session", map[string]any{"identity": "alice"})["session"].(string)
	call(t, h, "/api/enter_room", map[string]any{"sessionId": token, "roomId": "lobby", "requestId": 1})
	game := call(t, h, "/api/create_game", map[string]any{"sessionId": token, "roomId": "lobby", "gameName": "g", "requestId": 2})["gameId"].(string)
	open := func() chan struct{} {
		b, _ := json.Marshal(map[string]any{"sessionId": token, "gameId": game, "requestId": 3})
		r, _ := http.NewRequest("POST", "http://127.0.0.1:8081/api/watch_game", bytes.NewReader(b))
		r.Header.Set("Content-Type", "application/json")
		done := make(chan struct{})
		go func() { h.ServeHTTP(&flushRecorder{header: http.Header{}}, r); close(done) }()
		eventually(t, "watcher registered", func() bool { return core.WatcherCount(game) == 1 })
		return done
	}
	done := open()
	call(t, h, "/api/sign_out", map[string]any{"sessionId": token, "requestId": 4})
	select {
	case <-done:
	case <-time.After(10 * time.Second):
		t.Fatal("stream outlived its session")
	}
	token = call(t, h, "/api/issue_session", map[string]any{"identity": "alice"})["session"].(string)
	done = open()
	core.Close()
	select {
	case <-done:
	case <-time.After(10 * time.Second):
		t.Fatal("stream outlived the server")
	}
}

// flushRecorder is a ResponseWriter that can flush, for a stream served without a network.
type flushRecorder struct {
	header http.Header
	buf    bytes.Buffer
}

func (f *flushRecorder) Header() http.Header         { return f.header }
func (f *flushRecorder) Write(b []byte) (int, error) { return f.buf.Write(b) }
func (f *flushRecorder) WriteHeader(int)             {}
func (f *flushRecorder) Flush()                      {}
