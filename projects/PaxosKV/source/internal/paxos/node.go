// requirement:grammar:quorum_write -- stable-leader Multi-Paxos over three durable replicas, as
// QuorumWrite and Takeover in spec/PaxosKV.leanfm run it. The replica the web tier reaches first
// leads: once it holds a ballot every slot was promised to, a write is phase 2 only (its own fsync
// and Accept to both peers at once, answered after two of the three acceptances are durable). A
// replica that does not lead takes over first: one Prepare for the whole log, one promise of the
// two peers, then the accepted values the promises report re-accepted (a no-op fills a gap).
package paxos

import (
	"context"
	"errors"
	"fmt"
	"hash/fnv"
	"math/rand"
	"net"
	"sort"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
	"unicode/utf8"

	"leanfm/paxoskv/internal/protocol"
	"leanfm/paxoskv/internal/trace"
)

// Quorum is two of the three replicas; the leader's own fsync is one of them.
const Quorum = 2

type Node struct {
	ID, Addr string
	Peers    map[string]string // every replica by id, this one included
	Store    *Store
	Trace    *trace.Sink
	counter  atomic.Uint64
	listener net.Listener

	ready    atomic.Bool // set once Recovery is done: only then does the replica answer clients
	takeover sync.Mutex  // one takeover at a time
	mu       sync.Mutex  // guards leading, ballot and next
	answer   sync.Mutex  // a write's listing is read and its PutResult logged as one step, so logged prefixes never go back
	leading  bool
	ballot   Ballot
	next     uint64
}

func NewNode(id, addr, dir string, peers map[string]string, tr *trace.Sink) (*Node, error) {
	s, e := OpenStore(dir)
	if e != nil {
		return nil, e
	}
	n := &Node{ID: id, Addr: addr, Peers: peers, Store: s, Trace: tr}
	n.counter.Store(uint64(time.Now().UnixNano()))
	return n, nil
}
func (n *Node) nextBallot() Ballot      { return Ballot{Counter: n.counter.Add(1), Node: n.ID} }
func ballot(e protocol.Envelope) Ballot { return Ballot{Counter: e.BallotCounter, Node: e.BallotNode} }

// raise keeps the ballot counter above one seen elsewhere.
func (n *Node) raise(seen uint64) {
	for cur := n.counter.Load(); cur < seen; cur = n.counter.Load() {
		if n.counter.CompareAndSwap(cur, seen) {
			return
		}
	}
}

func (n *Node) Serve(ctx context.Context) error {
	ln, e := net.Listen("tcp", n.Addr)
	if e != nil {
		return e
	}
	return n.serve(ctx, ln)
}

// serve is Serve on a listener already open at n.Addr.
func (n *Node) serve(ctx context.Context, ln net.Listener) error {
	n.listener = ln
	go func() { <-ctx.Done(); ln.Close() }()
	go n.recoverLog(ctx)
	for {
		c, e := ln.Accept()
		if e != nil {
			if ctx.Err() != nil || errors.Is(e, net.ErrClosed) {
				return nil
			}
			continue
		}
		go n.handleConn(c)
	}
}
func (n *Node) Close() error {
	if n.listener != nil {
		n.listener.Close()
	}
	return n.Store.Close()
}
func (n *Node) handleConn(c net.Conn) {
	defer c.Close()
	c.SetDeadline(time.Now().Add(10 * time.Second))
	req, e := protocol.ReadFrame(c)
	if e != nil {
		return
	}
	resp := n.handle(req)
	_ = protocol.WriteFrame(c, resp)
}
func (n *Node) handle(req protocol.Envelope) protocol.Envelope {
	switch req.Type {
	case "prepare": // Prepare for every slot; the Promise carries every accepted slot
		promised, ok, e := n.Store.Promise(ballot(req))
		if ok {
			n.stepDown(promised)
		}
		r := protocol.Envelope{Type: "promise", Success: ok, BallotCounter: promised.Counter, BallotNode: promised.Node}
		if e != nil {
			r.Error = e.Error()
		}
		if ok {
			r.Slots = acceptedSlots(n.Store.Snapshot())
		}
		return r
	case "accept": // Accept, answered DurableAccepted once fsynced
		ok, e := n.Store.Accept(req.Slot, ballot(req), Value{Key: req.Key, Value: req.Value, RequestID: req.RequestID})
		promised := n.Store.Promised()
		r := protocol.Envelope{Type: "accepted", Success: ok, Slot: req.Slot, BallotCounter: promised.Counter, BallotNode: promised.Node}
		if e != nil {
			r.Error = e.Error()
		}
		return r
	case "accept_log": // Takeover's one Accept, every slot it settles, answered DurableAccepted after one fsync
		vs := map[uint64]Value{}
		for _, x := range req.Slots {
			vs[x.Slot] = Value{Key: x.Key, Value: x.Value, RequestID: x.RequestID}
		}
		ok, e := n.Store.AcceptAll(ballot(req), vs)
		if ok {
			n.stepDown(ballot(req))
		}
		promised := n.Store.Promised()
		r := protocol.Envelope{Type: "log_accepted", Success: ok, BallotCounter: promised.Counter, BallotNode: promised.Node}
		if e != nil {
			r.Error, r.Success = e.Error(), false
		}
		return r
	case "recover": // RecoverAcceptedLog: this replica's accepted slots, for a restarted peer
		return protocol.Envelope{Type: "accepted_log", Success: true, Slots: acceptedSlots(n.Store.Snapshot())}
	case "read_barrier": // ReadBarrierAck: the leader's ballot is still the highest promised here
		return protocol.Envelope{Type: "read_barrier_ack", Success: n.Store.Promised().Equal(ballot(req))}
	case "client_put", "client_list":
		if !n.ready.Load() {
			return protocol.Envelope{Type: req.Type + "_result", Error: "replica recovering"}
		}
		return n.client(req)
	default:
		return protocol.Envelope{Type: "error", Error: "unknown message type"}
	}
}
func (n *Node) client(req protocol.Envelope) protocol.Envelope {
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	switch req.Type {
	case "client_put": // Propose
		entries, slot, res, e := n.Put(ctx, req.RequestID, req.Key, req.Value, req.Cause)
		r := result("client_put_result", entries, slot, e)
		r.Cause = res
		return r
	default: // client_list: ReadBarrier
		entries, slot, e := n.List(ctx)
		return result("client_list_result", entries, slot, e)
	}
}

// recoverLog runs Recovery for a replica that reopened a log it wrote before: it records the outage
// and the restart, takes one peer's accepted slots (each applied as a delayed Accept, which the store
// refuses below its promise, and committed where the value is known chosen), and only then is
// Available.
// A replica with a fresh log has nothing to recover and is available at once.
func (n *Node) recoverLog(ctx context.Context) {
	if !n.Store.Reopened {
		n.ready.Store(true)
		return
	}
	session := fmt.Sprintf("recover-%s-%d", n.ID, time.Now().UnixNano())
	ev := func(e trace.Event) string { e.Session, e.Protocol = session, "Recovery"; return n.Trace.Emit(e) }
	down := ev(trace.Event{Label: "Unavailable", From: "Kv", To: "Web"})
	ev(trace.Event{Label: "Restarted", From: "Kv", To: "Web", Cause: down})
	for ctx.Err() == nil {
		for _, id := range n.others() {
			r, e := call(ctx, n.Peers[id], protocol.Envelope{Type: "recover"}, nil)
			if e != nil || !r.Success {
				continue
			}
			got := ev(trace.Event{Label: "RecoverAcceptedLog", From: "Peer", To: "Kv"}) // the peer never saw the restart: no cause
			mine := n.Store.Snapshot()
			chosen := map[uint64]Value{}
			for _, x := range r.Slots {
				v := Value{Key: x.Key, Value: x.Value, RequestID: x.RequestID}
				b := Ballot{x.AcceptedCounter, x.AcceptedNode}
				had := mine[x.Slot]
				ok, _ := n.Store.Accept(x.Slot, b, v)
				// chosen: the peer committed it, or this replica had accepted it under the same
				// ballot before the restart (two of three)
				if ok && !had.Committed && (x.Committed || (had.HasAccepted && had.Accepted.Equal(b))) {
					chosen[x.Slot] = v
				}
			}
			_ = n.Store.CommitAll(chosen)
			ev(trace.Event{Label: "Available", From: "Kv", To: "Web", Cause: got})
			n.ready.Store(true)
			return
		}
		select {
		case <-ctx.Done():
		case <-time.After(100 * time.Millisecond):
		}
	}
}
func acceptedSlots(m map[uint64]Slot) []protocol.SlotState {
	out := []protocol.SlotState{}
	for id, x := range m {
		if x.HasAccepted {
			out = append(out, protocol.SlotState{Slot: id, AcceptedCounter: x.Accepted.Counter, AcceptedNode: x.Accepted.Node, Key: x.Value.Key, Value: x.Value.Value, RequestID: x.Value.RequestID, Committed: x.Committed})
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Slot < out[j].Slot })
	return out
}
func result(kind string, m map[string]string, slot uint64, e error) protocol.Envelope {
	r := protocol.Envelope{Type: kind, Success: e == nil, Slot: slot}
	if e != nil {
		r.Error = e.Error()
		return r
	}
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		r.Entries = append(r.Entries, protocol.Entry{Key: k, Value: m[k]})
	}
	return r
}

// call sends req to addr and reads the answer; sent runs once the connection is up, just before the
// request is written, so a message is logged only when it goes out.
func call(ctx context.Context, addr string, req protocol.Envelope, sent func(*protocol.Envelope)) (protocol.Envelope, error) {
	d := net.Dialer{Timeout: 750 * time.Millisecond}
	c, e := d.DialContext(ctx, "tcp", addr)
	if e != nil {
		return protocol.Envelope{}, e
	}
	defer c.Close()
	deadline := time.Now().Add(2 * time.Second)
	if d, ok := ctx.Deadline(); ok && d.After(deadline) {
		deadline = d // a client's call may wait for a takeover
	}
	c.SetDeadline(deadline)
	if sent != nil {
		sent(&req)
	}
	if e = protocol.WriteFrame(c, req); e != nil {
		return protocol.Envelope{}, e
	}
	return protocol.ReadFrame(c)
}

// others are the two peers sorted by id: QuorumWrite's Kv1 and Kv2 when this replica is Kv0.
func (n *Node) others() []string {
	ids := []string{}
	for id := range n.Peers {
		if id != n.ID {
			ids = append(ids, id)
		}
	}
	sort.Strings(ids)
	return ids
}

func (n *Node) stepDown(seen Ballot) {
	n.mu.Lock()
	if n.leading && n.ballot.Less(seen) {
		n.leading = false
	}
	n.mu.Unlock()
}
func (n *Node) resign(b Ballot) {
	n.mu.Lock()
	if n.ballot.Equal(b) {
		n.leading = false
	}
	n.mu.Unlock()
}

// writeTrace logs one write as QuorumWrite names it, from the leader's side.
type writeTrace struct {
	sink             *trace.Sink
	session, propose string
	roles            map[string]string
}

func (w *writeTrace) emit(e trace.Event) string {
	if w == nil {
		return ""
	}
	e.Session, e.Protocol = w.session, "QuorumWrite"
	return w.sink.Emit(e)
}

// replicate makes v durable in slot under ballot b on two of the three replicas: this one's fsync and
// an Accept to each peer, sent at once. It returns after the second durable acceptance and commits
// the slot; the third acceptance may arrive later.
func (n *Node) replicate(b Ballot, slot uint64, v Value, w *writeTrace) error {
	type ack struct {
		ok       bool
		promised Ballot
	}
	acks := make(chan ack, 3)
	go func() {
		ok, e := n.Store.Accept(slot, b, v)
		if ok && e == nil {
			w.emit(trace.Event{Label: "Fsync", At: "Kv0", Act: true, Fields: map[string]any{"slot": strconv.FormatUint(slot, 10)}})
		}
		acks <- ack{ok: ok && e == nil}
	}()
	for _, id := range n.others() {
		go func(id string) {
			req := protocol.Envelope{Type: "accept", BallotCounter: b.Counter, BallotNode: b.Node, Slot: slot, Key: v.Key, Value: v.Value, RequestID: v.RequestID}
			var acceptID string
			// the late acceptance must still reach the peer after the write is answered
			r, e := call(context.Background(), n.Peers[id], req, func(*protocol.Envelope) {
				acceptID = w.emit(trace.Event{Label: "Accept", From: "Kv0", To: w.role(id), Cause: w.cause(), Fields: map[string]any{"ballot": strconv.FormatUint(b.Counter, 10), "value": v.Value, "slot": strconv.FormatUint(slot, 10)}})
			})
			if e == nil && r.Success {
				w.emit(trace.Event{Label: "DurableAccepted", From: w.role(id), To: "Kv0", Cause: acceptID, Fields: map[string]any{"ballot": strconv.FormatUint(b.Counter, 10), "slot": strconv.FormatUint(slot, 10)}})
			}
			acks <- ack{ok: e == nil && r.Success, promised: ballot(r)}
		}(id)
	}
	good, bad := 0, 0
	for good < Quorum && bad <= 3-Quorum {
		a := <-acks
		if a.ok {
			good++
		} else {
			bad++
			n.stepDown(a.promised)
		}
	}
	if good < Quorum {
		return fmt.Errorf("slot %d: no durable acceptance on two of three replicas", slot)
	}
	return n.Store.Commit(slot, v)
}
func (w *writeTrace) role(id string) string {
	if w == nil {
		return ""
	}
	return w.roles[id]
}
func (w *writeTrace) cause() string {
	if w == nil {
		return ""
	}
	return w.propose
}

// lead answers this replica's ballot, taking over first when it does not lead. Each attempt is one
// session of Takeover; an attempt that fails is retried with a higher ballot and OldA and OldB
// swapped, so a takeover goes on while either peer is down.
func (n *Node) lead() (Ballot, error) {
	n.mu.Lock()
	if n.leading {
		b := n.ballot
		n.mu.Unlock()
		return b, nil
	}
	n.mu.Unlock()
	n.takeover.Lock()
	defer n.takeover.Unlock()
	n.mu.Lock()
	if n.leading {
		b := n.ballot
		n.mu.Unlock()
		return b, nil
	}
	n.mu.Unlock()
	last := errors.New("no takeover attempted")
	for attempt := 0; attempt < 6; attempt++ {
		if attempt > 0 {
			time.Sleep(time.Duration(rand.Intn(20*attempt)) * time.Millisecond)
		}
		n.raise(n.Store.Promised().Counter)
		b := n.nextBallot()
		if _, ok, e := n.Store.Promise(b); e != nil {
			return Ballot{}, e
		} else if !ok {
			continue
		}
		peers := n.others()
		if attempt%2 == 1 {
			peers[0], peers[1] = peers[1], peers[0]
		}
		max, e := n.takeoverOnce(b, peers[0], peers[1])
		if e != nil {
			last = e
			continue
		}
		n.mu.Lock()
		n.leading, n.ballot, n.next = true, b, max+1
		n.mu.Unlock()
		return b, nil
	}
	return Ballot{}, fmt.Errorf("no leadership: %w", last)
}

// takeoverOnce runs one session of Takeover under ballot b, already promised here: Prepare to oldA
// and then to oldB, going on with the first Promise (the other is logged when it comes), then one
// Accept to oldA alone carrying every slot to settle, and its DurableAccepted. Self and the
// promising peer are a quorum for the log; self and oldA for the acceptance. It answers the highest
// slot known.
func (n *Node) takeoverOnce(b Ballot, oldA, oldB string) (uint64, error) {
	session := fmt.Sprintf("takeover-%s-%d", n.ID, b.Counter)
	ev := func(e trace.Event) string { e.Session, e.Protocol = session, "Takeover"; return n.Trace.Emit(e) }
	bal := strconv.FormatUint(b.Counter, 10)
	type answer struct {
		r  protocol.Envelope
		ok bool
	}
	ch := make(chan answer, 2)
	// both prepares are logged in the protocol's order as they are sent; a peer that is down loses its own
	for _, x := range []struct{ role, id string }{{"OldA", oldA}, {"OldB", oldB}} {
		pid := ev(trace.Event{Label: "Prepare", From: "New", To: x.role, Fields: map[string]any{"ballot": bal}})
		go func(role, addr, pid string) {
			r, e := call(context.Background(), addr, protocol.Envelope{Type: "prepare", BallotCounter: b.Counter, BallotNode: b.Node}, nil)
			ok := e == nil && r.Success
			if ok {
				ev(trace.Event{Label: "Promise", From: role, To: "New", Cause: pid, Fields: map[string]any{"ballot": bal, "acceptedBallot": strconv.FormatUint(highestAccepted(r.Slots), 10)}})
			}
			ch <- answer{r, ok}
		}(x.role, n.Peers[x.id], pid)
	}
	var promise protocol.Envelope
	var high uint64
	promised := false
	for range 2 {
		a := <-ch
		if a.ok {
			promise, promised = a.r, true
			break
		}
		if a.r.BallotCounter > high {
			high = a.r.BallotCounter
		}
	}
	if !promised {
		n.raise(high)
		return 0, errors.New("no peer promised")
	}
	local := n.Store.Snapshot()
	chosen := map[uint64]protocol.SlotState{}
	var max uint64
	for id, x := range local {
		if x.HasAccepted {
			chosen[id] = protocol.SlotState{Slot: id, AcceptedCounter: x.Accepted.Counter, AcceptedNode: x.Accepted.Node, Key: x.Value.Key, Value: x.Value.Value, RequestID: x.Value.RequestID}
		}
		if (x.HasAccepted || x.Committed) && id > max {
			max = id
		}
	}
	// a slot this replica and the promising peer accepted under one ballot was accepted by two of
	// three, so its value is chosen (one proposer proposes one value per ballot and slot), as is one
	// the peer committed: commit those here without accepting them again
	agreed := map[uint64]Value{}
	for _, x := range promise.Slots {
		mine := local[x.Slot]
		if !mine.Committed && (x.Committed || (mine.HasAccepted && mine.Accepted.Equal(Ballot{x.AcceptedCounter, x.AcceptedNode}))) {
			agreed[x.Slot] = Value{Key: x.Key, Value: x.Value, RequestID: x.RequestID}
		}
		old, seen := chosen[x.Slot]
		if !seen || (Ballot{old.AcceptedCounter, old.AcceptedNode}).Less(Ballot{x.AcceptedCounter, x.AcceptedNode}) {
			chosen[x.Slot] = x
		}
		if x.Slot > max {
			max = x.Slot
		}
	}
	if e := n.Store.CommitAll(agreed); e != nil {
		return 0, e
	}
	// every other slot not committed here: the highest ballot's value, a gap the no-op (the zero value)
	settle := map[uint64]Value{}
	var slots []protocol.SlotState
	for slot := uint64(1); slot <= max; slot++ {
		if _, done := agreed[slot]; done || local[slot].Committed {
			continue
		}
		x := chosen[slot]
		settle[slot] = Value{Key: x.Key, Value: x.Value, RequestID: x.RequestID}
		slots = append(slots, protocol.SlotState{Slot: slot, Key: x.Key, Value: x.Value, RequestID: x.RequestID})
	}
	if ok, e := n.Store.AcceptAll(b, settle); e != nil || !ok {
		return 0, fmt.Errorf("own acceptance refused: %v", e)
	}
	var aid string
	r, e := call(context.Background(), n.Peers[oldA], protocol.Envelope{Type: "accept_log", BallotCounter: b.Counter, BallotNode: b.Node, Slots: slots}, func(*protocol.Envelope) {
		aid = ev(trace.Event{Label: "Accept", From: "New", To: "OldA", Fields: map[string]any{"ballot": bal}})
	})
	if e != nil || !r.Success {
		n.raise(r.BallotCounter)
		return 0, fmt.Errorf("OldA %s did not accept: %v %s", oldA, e, r.Error)
	}
	ev(trace.Event{Label: "DurableAccepted", From: "OldA", To: "New", Cause: aid, Fields: map[string]any{"ballot": bal}})
	if e := n.Store.CommitAll(settle); e != nil {
		return 0, e
	}
	return max, nil
}

func highestAccepted(slots []protocol.SlotState) uint64 {
	var h uint64
	for _, x := range slots {
		h = max(h, x.AcceptedCounter)
	}
	return h
}

// slot assigns the next slot under ballot b, unless this replica no longer leads with it.
// slot gives v the next slot under ballot b, and logs it as Assign while holding the lock, so the
// log's Assign events are in slot order, as spec/WriteTrace.lean replays them.
func (n *Node) slot(b Ballot, v Value, w *writeTrace) (uint64, bool) {
	n.mu.Lock()
	defer n.mu.Unlock()
	if !n.leading || !n.ballot.Equal(b) {
		return 0, false
	}
	s := n.next
	n.next++
	w.emit(trace.Event{Label: "Assign", At: "Kv0", Act: true, Fields: map[string]any{
		"slot": strconv.FormatUint(s, 10), "key": v.Key, "value": v.Value, "ballot": strconv.FormatUint(b.Counter, 10)}})
	return s, true
}

// Digest is the listing's digest spec/WriteTrace.lean computes: FNV-1a 64 over the entries sorted by
// key, each as the key's byte length, a colon, the key, the value's byte length, a colon, the value.
func Digest(m map[string]string) string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	h := fnv.New64a()
	for _, k := range keys {
		fmt.Fprintf(h, "%d:%s%d:%s", len(k), k, len(m[k]), m[k])
	}
	return fmt.Sprintf("%016x", h.Sum64())
}

func (n *Node) roles() map[string]string {
	r := map[string]string{n.ID: "Kv0"}
	for i, id := range n.others() {
		r[id] = fmt.Sprintf("Kv%d", i+1)
	}
	return r
}

// Put runs one write as QuorumWrite's Kv0 and answers the listing, its slot and its PutResult's id.
// propose is the id of the web tier's Propose, the cause of this replica's Accepts and PutResult.
func (n *Node) Put(ctx context.Context, requestID, key, value, propose string) (map[string]string, uint64, string, error) {
	if !utf8.ValidString(key) || key == "" || len([]byte(key)) > 128 {
		return nil, 0, "", errors.New("key must contain 1..128 UTF-8 bytes")
	}
	if !utf8.ValidString(value) || len([]byte(value)) > 4096 {
		return nil, 0, "", errors.New("value exceeds 4096 UTF-8 bytes")
	}
	if requestID == "" {
		return nil, 0, "", errors.New("request_id is required")
	}
	w := &writeTrace{sink: n.Trace, session: requestID, propose: propose, roles: n.roles()}
	last := errors.New("write not attempted")
	for attempt := 0; attempt < 3 && ctx.Err() == nil; attempt++ {
		b, e := n.lead()
		if e != nil {
			return nil, 0, "", e
		}
		if done, found := n.Store.FindCommittedRequest(requestID); found {
			m, _, e := n.applied(ctx, done) // a retried request: its write is already chosen
			return m, done, "", e
		}
		entries, _ := n.Store.Entries()
		if _, exists := entries[key]; !exists && len(entries) >= 10000 {
			return nil, 0, "", errors.New("database key capacity reached")
		}
		v := Value{Key: key, Value: value, RequestID: requestID}
		slot, ok := n.slot(b, v, w)
		if !ok {
			continue
		}
		if e = n.replicate(b, slot, v, w); e != nil {
			n.resign(b) // the next attempt's takeover fills this slot
			last = e
			continue
		}
		if _, _, e := n.applied(ctx, slot); e != nil {
			return nil, 0, "", e
		}
		// read again under the answer lock: the committed prefix only grows, so the prefixes logged
		// in PutResult order never go back, as the model's answered prefix never does
		n.answer.Lock()
		m, last := n.Store.Entries()
		res := w.emit(trace.Event{Label: "PutResult", From: "Kv0", To: "Web", Cause: propose, Fields: map[string]any{
			"requestId": requestID, "success": true, "slot": strconv.FormatUint(slot, 10),
			"committed": strconv.FormatUint(last, 10), "store": Digest(m)}})
		n.answer.Unlock()
		return m, slot, res, nil
	}
	return nil, 0, "", fmt.Errorf("write failed: %w", last)
}

// applied waits until the committed prefix reaches slot and answers its listing and the prefix's last
// slot, so a write's answer lists its own write. A lower slot still in flight commits or fails within its call's deadline; when
// it fails this replica resigns, and taking over again fills it.
func (n *Node) applied(ctx context.Context, slot uint64) (map[string]string, uint64, error) {
	for {
		m, last := n.Store.Entries()
		if last >= slot {
			return m, last, nil
		}
		if ctx.Err() != nil {
			return nil, 0, fmt.Errorf("slot %d committed, but a lower slot is not yet: %w", slot, ctx.Err())
		}
		if _, e := n.lead(); e != nil {
			return nil, 0, e
		}
		time.Sleep(2 * time.Millisecond)
	}
}

// List answers the committed prefix once a peer confirms this replica still leads (ReadBarrier).
func (n *Node) List(ctx context.Context) (map[string]string, uint64, error) {
	for attempt := 0; attempt < 3 && ctx.Err() == nil; attempt++ {
		b, e := n.lead()
		if e != nil {
			return nil, 0, e
		}
		if n.barrier(b) {
			m, slot := n.Store.Entries()
			return m, slot, nil
		}
		n.resign(b)
	}
	return nil, 0, errors.New("no read barrier quorum")
}
func (n *Node) barrier(b Ballot) bool {
	ch := make(chan bool, 2)
	for _, id := range n.others() {
		go func(addr string) {
			r, e := call(context.Background(), addr, protocol.Envelope{Type: "read_barrier", BallotCounter: b.Counter, BallotNode: b.Node}, nil)
			ch <- e == nil && r.Success
		}(n.Peers[id])
	}
	for range 2 {
		if <-ch {
			return true // with this replica's own promise, two of three
		}
	}
	return false
}

// ClientPut is the web tier's side of QuorumWrite: PutRequest received, Propose to the first replica
// that answers (the stable leader, or one that takes over), PutResponse once PutResult arrives.
func ClientPut(ctx context.Context, replicas []string, tr *trace.Sink, session, requestID, key, value string) (protocol.Envelope, error) {
	ev := func(e trace.Event) string { e.Session, e.Protocol = requestID, "QuorumWrite"; return tr.Emit(e) }
	put := ev(trace.Event{Label: "PutRequest", From: "Browser", To: "Web", Fields: map[string]any{"requestId": requestID, "key": key, "value": value}})
	req := protocol.Envelope{Type: "client_put", Session: session, RequestID: requestID, Key: key, Value: value}
	r, e := clientCall(ctx, replicas, req, func(x *protocol.Envelope) {
		x.Cause = ev(trace.Event{Label: "Propose", From: "Web", To: "Kv0", Cause: put, Fields: map[string]any{"requestId": requestID, "key": key, "value": value}})
	})
	if e == nil {
		ev(trace.Event{Label: "PutResponse", From: "Web", To: "Browser", Cause: r.Cause, Fields: map[string]any{"requestId": requestID, "success": true}})
	}
	return r, e
}
func ClientList(ctx context.Context, replicas []string, session, requestID string) (protocol.Envelope, error) {
	return clientCall(ctx, replicas, protocol.Envelope{Type: "client_list", Session: session, RequestID: requestID}, nil)
}
func clientCall(ctx context.Context, replicas []string, req protocol.Envelope, sent func(*protocol.Envelope)) (protocol.Envelope, error) {
	var last error
	for _, a := range replicas {
		r, e := call(ctx, a, req, sent)
		if e == nil && r.Success {
			return r, nil
		}
		if e != nil {
			last = e
		} else {
			last = errors.New(r.Error)
		}
	}
	if last == nil {
		last = errors.New("no replicas configured")
	}
	return protocol.Envelope{}, last
}
