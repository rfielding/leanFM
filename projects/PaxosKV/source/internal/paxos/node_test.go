package paxos

import (
	"context"
	"encoding/json"
	"fmt"
	"hash/fnv"
	"io"
	"leanfm/paxoskv/internal/protocol"
	"leanfm/paxoskv/internal/trace"
	"math/rand"
	"net"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// listen opens addr, or fails the test saying why. A port that a stopped replica let go can be taken
// for a moment by some other connection, so it tries for a second.
func listen(t *testing.T, addr string) net.Listener {
	deadline := time.Now().Add(time.Second)
	for {
		l, e := net.Listen("tcp", addr)
		if e == nil {
			return l
		}
		if time.Now().After(deadline) {
			t.Fatal(e)
		}
		time.Sleep(10 * time.Millisecond)
	}
}

// replicaPorts opens a port for each of three replicas and keeps it open, so nothing else can take
// it before the replica serves on it.
func replicaPorts(t *testing.T) (map[string]string, map[string]net.Listener) {
	peers, open := map[string]string{}, map[string]net.Listener{}
	for i := 0; i < 3; i++ {
		id := fmt.Sprintf("kv-%d", i)
		open[id] = listen(t, "127.0.0.1:0")
		peers[id] = open[id].Addr().String()
	}
	return peers, open
}

type cluster struct {
	nodes  []*Node
	cancel context.CancelFunc
	dirs   []string
	peers  map[string]string
}

// startCluster starts three replicas, each on its listener in open, or on its address in peers when
// open has none for it (a restart).
func startCluster(t *testing.T, dirs []string, peers map[string]string, open map[string]net.Listener) *cluster {
	ctx, cancel := context.WithCancel(context.Background())
	c := &cluster{cancel: cancel, dirs: dirs, peers: peers}
	for i := 0; i < 3; i++ {
		id := fmt.Sprintf("kv-%d", i)
		n, e := NewNode(id, peers[id], dirs[i], peers, &trace.Sink{})
		if e != nil {
			t.Fatal(e)
		}
		c.nodes = append(c.nodes, n)
		ln := open[id]
		if ln == nil {
			ln = listen(t, peers[id])
		}
		go func() { _ = n.serve(ctx, ln) }()
	}
	for _, n := range c.nodes {
		waitReady(t, n)
	}
	return c
}

// waitReady waits for a replica's Recovery to finish.
func waitReady(t *testing.T, n *Node) {
	deadline := time.Now().Add(3 * time.Second)
	for !n.ready.Load() {
		if time.Now().After(deadline) {
			t.Fatalf("replica %s did not recover", n.ID)
		}
		time.Sleep(5 * time.Millisecond)
	}
}
func newCluster(t *testing.T) *cluster {
	peers, open := replicaPorts(t)
	return startCluster(t, []string{t.TempDir(), t.TempDir(), t.TempDir()}, peers, open)
}

// addrs are the replicas' addresses, kv-0 first: the order the web tier tries them in.
func (c *cluster) addrs() []string {
	a := []string{}
	for _, n := range c.nodes {
		a = append(a, n.Addr)
	}
	return a
}
func (c *cluster) stop() {
	c.cancel()
	for _, n := range c.nodes {
		n.Close()
	}
	time.Sleep(30 * time.Millisecond)
}
func TestTwoConcurrentSessionsConverge(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	addrs := c.addrs()
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	var wg sync.WaitGroup
	errs := make(chan error, 2)
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			_, e := ClientPut(ctx, addrs, nil, fmt.Sprintf("s%d", i), fmt.Sprintf("r%d", i), fmt.Sprintf("k%d", i), fmt.Sprintf("v%d", i))
			errs <- e
		}(i)
	}
	wg.Wait()
	close(errs)
	for e := range errs {
		if e != nil {
			t.Fatal(e)
		}
	}
	r, e := ClientList(ctx, addrs, "s0", "list")
	if e != nil {
		t.Fatal(e)
	}
	if len(r.Entries) != 2 {
		t.Fatalf("want 2 entries, got %#v", r.Entries)
	}
}
func TestLastCommittedSlotWins(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	a := c.addrs()
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	r1, e := ClientPut(ctx, a, nil, "s1", "r1", "same", "first")
	if e != nil {
		t.Fatal(e)
	}
	r2, e := ClientPut(ctx, a, nil, "s2", "r2", "same", "second")
	if e != nil {
		t.Fatal(e)
	}
	if r2.Slot <= r1.Slot {
		t.Fatalf("slots not increasing: %d %d", r1.Slot, r2.Slot)
	}
	if len(r2.Entries) != 1 || r2.Entries[0].Value != "second" {
		t.Fatalf("last slot did not win: %#v", r2.Entries)
	}
	retry, e := ClientPut(ctx, a, nil, "s2", "r2", "same", "second")
	if e != nil {
		t.Fatal(e)
	}
	if retry.Slot != r2.Slot {
		t.Fatalf("idempotent retry allocated slot %d after %d", retry.Slot, r2.Slot)
	}
}
func TestOneDownStillWritesAndAllDownRecovers(t *testing.T) {
	c := newCluster(t)
	a := c.addrs()
	ctx, cancel := context.WithTimeout(context.Background(), 12*time.Second)
	defer cancel()
	if _, e := ClientPut(ctx, a, nil, "s", "r1", "before", "shutdown"); e != nil {
		t.Fatal(e)
	}
	c.nodes[2].listener.Close()
	c.nodes[2].Store.Close()
	if _, e := ClientPut(ctx, a[:2], nil, "s", "r2", "while", "two-up"); e != nil {
		t.Fatal(e)
	}
	dirs, peers := c.dirs, c.peers
	c.stop()
	c2 := startCluster(t, dirs, peers, nil)
	defer c2.stop()
	r, e := ClientList(ctx, c2.addrs(), "s", "after-restart")
	if e != nil {
		t.Fatal(e)
	}
	m := map[string]string{}
	for _, x := range r.Entries {
		m[x.Key] = x.Value
	}
	if m["before"] != "shutdown" || m["while"] != "two-up" {
		t.Fatalf("full shutdown lost acknowledged data: %#v", m)
	}
}

func TestAbandonedPrepareDoesNotLeaveLogGap(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	for _, addr := range c.addrs() {
		if _, e := call(ctx, addr, protocol.Envelope{Type: "prepare", Slot: 1, BallotCounter: 99, BallotNode: "abandoned"}, nil); e != nil {
			t.Fatal(e)
		}
	}
	r, e := ClientPut(ctx, c.addrs(), nil, "s", "after-abandoned", "key", "value")
	if e != nil {
		t.Fatal(e)
	}
	if r.Slot != 1 {
		t.Fatalf("abandoned prepare left a gap; committed slot %d", r.Slot)
	}
}

// QuorumWrite answers after two of three durable acceptances: a peer that never answers does not
// hold the write up, and its Accept may still be outstanding when the browser is answered.
func TestWriteAnsweredAfterTwoOfThree(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	if _, e := ClientPut(ctx, c.addrs(), nil, "s", "warm", "k0", "v0"); e != nil {
		t.Fatal(e)
	}
	// kv-2 stops answering: a listener that accepts and never replies
	c.nodes[2].listener.Close()
	silent, e := net.Listen("tcp", c.nodes[2].Addr)
	if e != nil {
		t.Fatal(e)
	}
	defer silent.Close()
	go func() {
		for {
			conn, e := silent.Accept()
			if e != nil {
				return
			}
			defer conn.Close()
		}
	}()
	start := time.Now()
	if _, e := ClientPut(ctx, c.addrs(), nil, "s", "r1", "k1", "v1"); e != nil {
		t.Fatal(e)
	}
	if d := time.Since(start); d > time.Second {
		t.Fatalf("the write waited for the third acceptance: %v", d)
	}
}

// A replica that does not lead takes over; the old leader's next request finds a higher ballot,
// takes over again, and every acknowledged write is still listed.
func TestTakeoverKeepsAcknowledgedWrites(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	a := c.addrs()
	if _, e := ClientPut(ctx, a[:1], nil, "s", "r1", "a", "1"); e != nil {
		t.Fatal(e)
	}
	if _, e := ClientPut(ctx, a[1:2], nil, "s", "r2", "b", "2"); e != nil {
		t.Fatal(e)
	}
	c.nodes[0].mu.Lock()
	stale := c.nodes[0].leading
	c.nodes[0].mu.Unlock()
	if stale {
		t.Fatal("the old leader still leads after a higher prepare")
	}
	r, e := ClientList(ctx, a[:1], "s", "list")
	if e != nil {
		t.Fatal(e)
	}
	if len(r.Entries) != 2 {
		t.Fatalf("an acknowledged write was lost in the takeover: %#v", r.Entries)
	}
}

// A run's events, written as LeanFM event lines by the web tier and the replicas, for make log-check
// to hold to QuorumWrite and Recovery in spec/PaxosKV.leanfm. PAXOSKV_EVENTS names where the log goes.
func TestWriteLogForQuorumWrite(t *testing.T) {
	out := os.Getenv("PAXOSKV_EVENTS")
	if out == "" {
		out = filepath.Join(t.TempDir(), "events.log")
	}
	os.Remove(out)
	peers, open := replicaPorts(t)
	dirs := []string{t.TempDir(), t.TempDir(), t.TempDir()}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	var nodes []*Node
	for i := 0; i < 3; i++ {
		id := fmt.Sprintf("kv-%d", i)
		sink, e := trace.Open(out, id)
		if e != nil {
			t.Fatal(e)
		}
		defer sink.Close()
		n, e := NewNode(id, peers[id], dirs[i], peers, sink)
		if e != nil {
			t.Fatal(e)
		}
		defer n.Close()
		nodes = append(nodes, n)
		go func() { _ = n.serve(ctx, open[id]) }()
	}
	web, e := trace.Open(out, "web-0")
	if e != nil {
		t.Fatal(e)
	}
	defer web.Close()
	addrs := []string{peers["kv-0"], peers["kv-1"], peers["kv-2"]}
	call, done := context.WithTimeout(context.Background(), 8*time.Second)
	defer done()
	for i := 0; i < 4; i++ {
		for {
			if _, e = ClientPut(call, addrs, web, "s", fmt.Sprintf("w%d", i), fmt.Sprintf("k%d", i), "v"); e == nil {
				break
			}
			if call.Err() != nil {
				t.Fatal(e)
			}
			time.Sleep(10 * time.Millisecond) // the replicas are still starting
		}
	}
	// then concurrent writes over a few keys, so the log shows slots assigned, accepted and answered
	// out of step with each other, as spec/WriteTrace.lean replays them against the model
	var wg sync.WaitGroup
	for i := 4; i < 28; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			if _, e := ClientPut(call, addrs, web, "s", fmt.Sprintf("w%d", i), fmt.Sprintf("k%d", i%5), fmt.Sprintf("v%d", i)); e != nil {
				t.Error(e)
			}
		}(i)
	}
	wg.Wait()
	time.Sleep(100 * time.Millisecond) // the late acceptances
	// kv-2 restarts: it reopens its log, recovers from a peer, and is Available (Recovery)
	stopped := nodes[2]
	stopped.listener.Close()
	stopped.Store.Close()
	sink, e := trace.Open(out, "kv-2")
	if e != nil {
		t.Fatal(e)
	}
	defer sink.Close()
	again, e := NewNode("kv-2", peers["kv-2"], dirs[2], peers, sink)
	if e != nil {
		t.Fatal(e)
	}
	defer again.Close()
	back := listen(t, peers["kv-2"])
	go func() { _ = again.serve(ctx, back) }()
	waitReady(t, again)
	got := again.Store.Snapshot()
	for slot := uint64(1); slot <= 4; slot++ {
		if !got[slot].HasAccepted || got[slot].Value.Value != "v" {
			t.Fatalf("the restarted replica did not recover slot %d: %+v", slot, got[slot])
		}
	}
	data, _ := os.ReadFile(out)
	for _, label := range []string{"PutRequest", "Propose", "Assign", "Fsync", "Accept", "DurableAccepted", "PutResult", "PutResponse", "Unavailable", "Restarted", "RecoverAcceptedLog", "Available"} {
		if !strings.Contains(string(data), `"label":"`+label+`"`) {
			t.Fatalf("no %s event in the log", label)
		}
	}
	// each replica's answered prefixes, in the log's order, never go back (the model's answered
	// prefix only grows): concurrent writes read their listing and log PutResult as one step
	answered := map[string]uint64{}
	for _, line := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		var ev struct {
			Actor  string         `json:"actor"`
			Label  string         `json:"label"`
			Fields map[string]any `json:"fields"`
		}
		if json.Unmarshal([]byte(line), &ev) != nil || ev.Label != "PutResult" {
			continue
		}
		s, _ := ev.Fields["committed"].(string)
		c, e := strconv.ParseUint(s, 10, 64)
		if e != nil {
			t.Fatalf("a PutResult without a committed prefix: %s", line)
		}
		if c < answered[ev.Actor] {
			t.Fatalf("%s's answered prefix goes back from %d to %d", ev.Actor, answered[ev.Actor], c)
		}
		answered[ev.Actor] = c
	}
	if len(answered) == 0 {
		t.Fatal("no PutResult was read from the log")
	}
}

// Each answer lists the committed prefix through its own slot, so it shows its own write even while
// other writes, in lower slots, are still in flight.
func TestEachAnswerListsItsOwnWrite(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	var wg sync.WaitGroup
	errs := make(chan error, 20)
	for i := 0; i < 20; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			k := fmt.Sprintf("k%d", i)
			r, e := ClientPut(ctx, c.addrs(), nil, "s", fmt.Sprintf("r%d", i), k, "v")
			if e != nil {
				errs <- e
				return
			}
			for _, x := range r.Entries {
				if x.Key == k {
					return
				}
			}
			errs <- fmt.Errorf("the answer for slot %d does not list %s: %v", r.Slot, k, r.Entries)
		}(i)
	}
	wg.Wait()
	close(errs)
	for e := range errs {
		t.Fatal(e)
	}
}

// lossyProxy forwards connections to target, but drops one in five: it accepts and closes it
// unread, so that message and its answer are lost.
func lossyProxy(t *testing.T, target string, seed int64) string {
	l, e := net.Listen("tcp", "127.0.0.1:0")
	if e != nil {
		t.Fatal(e)
	}
	t.Cleanup(func() { l.Close() })
	var mu sync.Mutex
	rng := rand.New(rand.NewSource(seed))
	go func() {
		for {
			in, e := l.Accept()
			if e != nil {
				return
			}
			mu.Lock()
			drop := rng.Intn(5) == 0
			mu.Unlock()
			if drop {
				in.Close()
				continue
			}
			go func() {
				defer in.Close()
				out, e := net.Dial("tcp", target)
				if e != nil {
					return
				}
				defer out.Close()
				go io.Copy(out, in)
				io.Copy(in, out)
			}()
		}
	}()
	return l.Addr().String()
}

// Evidence (one run, not a proof) for "a write is answered when replica messages may be lost or
// reordered": the leader reaches both followers through proxies that lose one connection in five,
// and every write is still answered and listed.
func TestWritesAnsweredUnderMessageLoss(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	leader := c.nodes[0]
	lossy := map[string]string{"kv-0": leader.Addr}
	for i, id := range []string{"kv-1", "kv-2"} {
		lossy[id] = lossyProxy(t, c.peers[id], int64(i+1))
	}
	leader.Peers = lossy
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
	defer cancel()
	for i := 0; i < 20; i++ {
		if _, e := ClientPut(ctx, c.addrs()[:1], nil, "s", fmt.Sprintf("r%d", i), fmt.Sprintf("k%d", i), "v"); e != nil {
			t.Fatalf("write %d not answered under loss: %v", i, e)
		}
	}
	r, e := ClientList(ctx, c.addrs()[:1], "s", "list")
	if e != nil {
		t.Fatal(e)
	}
	if len(r.Entries) != 20 {
		t.Fatalf("want 20 entries under loss, got %d", len(r.Entries))
	}
}

// A follower that takes over commits the slots it and the promising peer accepted under one ballot
// without accepting them again, so a long log does not slow the takeover down.
func TestTakeoverCommitsAgreedSlotsWithoutReaccepting(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
	defer cancel()
	a := c.addrs()
	for i := 0; i < 200; i++ {
		if _, e := ClientPut(ctx, a[:1], nil, "s", fmt.Sprintf("r%d", i), fmt.Sprintf("k%d", i), "v"); e != nil {
			t.Fatal(e)
		}
	}
	time.Sleep(50 * time.Millisecond) // the late acceptances
	before := c.nodes[1].Store.Snapshot()
	r, e := ClientList(ctx, a[1:2], "s", "list") // kv-1 takes over
	if e != nil {
		t.Fatal(e)
	}
	if len(r.Entries) != 200 {
		t.Fatalf("want 200 entries after the takeover, got %d", len(r.Entries))
	}
	after := c.nodes[1].Store.Snapshot()
	for slot, x := range before {
		if x.HasAccepted && !after[slot].Accepted.Equal(x.Accepted) {
			t.Fatalf("slot %d was accepted again under %v", slot, after[slot].Accepted)
		}
	}
}

// A takeover follows Takeover while its first OldA is down: that attempt's one Accept goes unanswered,
// and the next, with OldA and OldB swapped, is acknowledged; no session sends more than one Accept,
// and every Accept goes to OldA.
func TestTakeoverGoesOnWithOldADown(t *testing.T) {
	c := newCluster(t)
	defer c.stop()
	path := filepath.Join(t.TempDir(), "events.log")
	sink, e := trace.Open(path, "kv-0")
	if e != nil {
		t.Fatal(e)
	}
	c.nodes[0].Trace = sink
	c.nodes[1].Close() // kv-1, kv-0's first OldA
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	if _, e := ClientPut(ctx, c.addrs()[:1], nil, "s", "r1", "k", "v"); e != nil {
		t.Fatal(e)
	}
	sink.Close()
	data, _ := os.ReadFile(path)
	accepts, acked := map[string]int{}, map[string]bool{}
	var order []string
	for _, line := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		var ev trace.Event
		if json.Unmarshal([]byte(line), &ev) != nil || ev.Protocol != "Takeover" {
			continue
		}
		if _, seen := accepts[ev.Session]; !seen {
			order = append(order, ev.Session)
			accepts[ev.Session] = 0
		}
		switch ev.Label {
		case "Accept":
			accepts[ev.Session]++
			if ev.To != "OldA" {
				t.Fatalf("an Accept to %s", ev.To)
			}
		case "DurableAccepted":
			acked[ev.Session] = true
		}
	}
	if len(order) < 2 || acked[order[0]] || !acked[order[len(order)-1]] {
		t.Fatalf("want an unanswered attempt, then an acknowledged one: %v %v", order, acked)
	}
	for s, n := range accepts {
		if n > 1 {
			t.Fatalf("session %s sent %d Accepts", s, n)
		}
	}
}

// Digest agrees with spec/WriteTrace.lean's digest on the values its #guard lines check.
func TestDigestMatchesTheModel(t *testing.T) {
	if d := Digest(map[string]string{}); d != "cbf29ce484222325" {
		t.Fatalf("empty listing: %s", d)
	}
	h := fnv.New64a()
	h.Write([]byte("1:k1:v"))
	if d, want := Digest(map[string]string{"k": "v"}), fmt.Sprintf("%016x", h.Sum64()); d != want {
		t.Fatalf("one entry: %s, want %s", d, want)
	}
	if Digest(map[string]string{"b": "2", "a": "3"}) == Digest(map[string]string{"a": "2", "b": "3"}) {
		t.Fatal("the digest ignores which key holds which value")
	}
}
