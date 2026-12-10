// requirement:proof:durable quorum -- accepted state is fsynced before acknowledgment. One promised
// ballot covers every slot (Multi-Paxos: a Prepare promises the whole log).
package paxos

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sync"
)

type Ballot struct {
	Counter uint64 `json:"counter"`
	Node    string `json:"node"`
}

func (b Ballot) Less(o Ballot) bool {
	return b.Counter < o.Counter || (b.Counter == o.Counter && b.Node < o.Node)
}
func (b Ballot) Equal(o Ballot) bool { return b.Counter == o.Counter && b.Node == o.Node }

type Value struct {
	Key       string `json:"key"`
	Value     string `json:"value"`
	RequestID string `json:"request_id"`
}
type Slot struct {
	Accepted    Ballot `json:"accepted"`
	Value       Value  `json:"value"`
	HasAccepted bool   `json:"has_accepted"`
	Committed   bool   `json:"committed"`
}
type walRecord struct {
	Kind   string `json:"kind"`
	Slot   uint64 `json:"slot"`
	Ballot Ballot `json:"ballot"`
	Value  Value  `json:"value"`
}

type Store struct {
	mu       sync.Mutex
	path     string
	file     *os.File
	promised Ballot
	slots    map[uint64]Slot
	// Reopened is true when the log held records from an earlier run: the replica restarted
	Reopened bool
}

func OpenStore(dir string) (*Store, error) {
	if err := os.MkdirAll(dir, 0700); err != nil {
		return nil, err
	}
	path := filepath.Join(dir, "accepted.wal")
	f, err := os.OpenFile(path, os.O_CREATE|os.O_RDWR, 0600)
	if err != nil {
		return nil, err
	}
	s := &Store{path: path, file: f, slots: map[uint64]Slot{}}
	if err = s.recover(); err != nil {
		f.Close()
		return nil, err
	}
	if _, err = f.Seek(0, io.SeekEnd); err != nil {
		f.Close()
		return nil, err
	}
	return s, nil
}
func (s *Store) recover() error {
	if _, err := s.file.Seek(0, io.SeekStart); err != nil {
		return err
	}
	r := bufio.NewReader(s.file)
	var good int64
	for {
		line, err := r.ReadBytes('\n')
		if len(line) > 0 && line[len(line)-1] == '\n' {
			var rec walRecord
			if e := json.Unmarshal(line[:len(line)-1], &rec); e != nil {
				return fmt.Errorf("corrupt durable record at %d: %w", good, e)
			}
			s.apply(rec)
			good += int64(len(line))
			if err == nil {
				continue
			}
		}
		if errors.Is(err, io.EOF) {
			break
		}
		if err != nil {
			return err
		}
	}
	s.Reopened = good > 0
	st, err := s.file.Stat()
	if err != nil {
		return err
	}
	if st.Size() != good {
		if err = s.file.Truncate(good); err != nil {
			return err
		}
		if err = s.file.Sync(); err != nil {
			return err
		}
	}
	return nil
}
func (s *Store) apply(r walRecord) {
	if s.promised.Less(r.Ballot) && (r.Kind == "promise" || r.Kind == "accept") {
		s.promised = r.Ballot
	}
	if r.Kind == "promise" {
		return
	}
	x := s.slots[r.Slot]
	switch r.Kind {
	case "accept":
		x.Accepted = r.Ballot
		x.Value = r.Value
		x.HasAccepted = true
	case "commit":
		x.Value = r.Value
		x.Committed = true
	}
	s.slots[r.Slot] = x
}
func (s *Store) append(rec walRecord) error {
	b, err := json.Marshal(rec)
	if err != nil {
		return err
	}
	b = append(b, '\n')
	if _, err = s.file.Write(b); err != nil {
		return err
	}
	if err = s.file.Sync(); err != nil {
		return err
	}
	s.apply(rec)
	return nil
}

// Promise promises b for every slot: it succeeds when no higher ballot was promised, and answers
// the promised ballot either way.
func (s *Store) Promise(b Ballot) (Ballot, bool, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if b.Less(s.promised) {
		return s.promised, false, nil
	}
	if s.promised.Equal(b) {
		return b, true, nil
	}
	if err := s.append(walRecord{Kind: "promise", Ballot: b}); err != nil {
		return s.promised, false, err
	}
	return b, true, nil
}
func (s *Store) Promised() Ballot { s.mu.Lock(); defer s.mu.Unlock(); return s.promised }
func (s *Store) Accept(slot uint64, b Ballot, v Value) (bool, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if b.Less(s.promised) {
		return false, nil
	}
	x := s.slots[slot]
	if x.HasAccepted && x.Accepted.Equal(b) && (x.Value != v) {
		return false, errors.New("conflicting value for ballot and slot")
	}
	if err := s.append(walRecord{Kind: "accept", Slot: slot, Ballot: b, Value: v}); err != nil {
		return false, err
	}
	return true, nil
}
func (s *Store) Commit(slot uint64, v Value) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	x := s.slots[slot]
	if x.Committed && x.Value != v {
		return errors.New("conflicting committed value")
	}
	return s.append(walRecord{Kind: "commit", Slot: slot, Value: v})
}

// AcceptAll accepts every slot's value under b with one fsync, as one Takeover Accept carries them;
// with no slots it durably promises b. It refuses, changing nothing, below the promised ballot.
func (s *Store) AcceptAll(b Ballot, vs map[uint64]Value) (bool, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if b.Less(s.promised) {
		return false, nil
	}
	if len(vs) == 0 {
		if s.promised.Equal(b) {
			return true, nil
		}
		return true, s.append(walRecord{Kind: "promise", Ballot: b})
	}
	var buf []byte
	recs := make([]walRecord, 0, len(vs))
	for slot, v := range vs {
		if x := s.slots[slot]; x.HasAccepted && x.Accepted.Equal(b) && x.Value != v {
			return false, fmt.Errorf("slot %d: conflicting value for ballot and slot", slot)
		}
		rec := walRecord{Kind: "accept", Slot: slot, Ballot: b, Value: v}
		j, err := json.Marshal(rec)
		if err != nil {
			return false, err
		}
		buf = append(append(buf, j...), '\n')
		recs = append(recs, rec)
	}
	if _, err := s.file.Write(buf); err != nil {
		return false, err
	}
	if err := s.file.Sync(); err != nil {
		return false, err
	}
	for _, rec := range recs {
		s.apply(rec)
	}
	return true, nil
}

// CommitAll records every slot's chosen value with one fsync.
func (s *Store) CommitAll(vs map[uint64]Value) error {
	if len(vs) == 0 {
		return nil
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	var buf []byte
	recs := make([]walRecord, 0, len(vs))
	for slot, v := range vs {
		if x := s.slots[slot]; x.Committed && x.Value != v {
			return fmt.Errorf("slot %d: conflicting committed value", slot)
		}
		rec := walRecord{Kind: "commit", Slot: slot, Value: v}
		b, err := json.Marshal(rec)
		if err != nil {
			return err
		}
		buf = append(append(buf, b...), '\n')
		recs = append(recs, rec)
	}
	if _, err := s.file.Write(buf); err != nil {
		return err
	}
	if err := s.file.Sync(); err != nil {
		return err
	}
	for _, rec := range recs {
		s.apply(rec)
	}
	return nil
}
func (s *Store) Snapshot() map[uint64]Slot {
	s.mu.Lock()
	defer s.mu.Unlock()
	out := make(map[uint64]Slot, len(s.slots))
	for k, v := range s.slots {
		out[k] = v
	}
	return out
}

// Entries is the committed prefix: the map after applying slots 1, 2, ... in order up to the first
// slot not committed, later slots winning, and the last slot applied.
func (s *Store) Entries() (map[string]string, uint64) {
	s.mu.Lock()
	defer s.mu.Unlock()
	m := map[string]string{}
	var last uint64
	for id := uint64(1); ; id++ {
		x, ok := s.slots[id]
		if !ok || !x.Committed {
			return m, last
		}
		if x.Value.Key != "" { // an empty key is the no-op a takeover fills a gap with
			m[x.Value.Key] = x.Value.Value
		}
		last = id
	}
}
func (s *Store) FindCommittedRequest(requestID string) (uint64, bool) {
	slots := s.Snapshot()
	for id, x := range slots {
		if x.Committed && requestID != "" && x.Value.RequestID == requestID {
			return id, true
		}
	}
	return 0, false
}
func (s *Store) Close() error { s.mu.Lock(); defer s.mu.Unlock(); return s.file.Close() }
