package paxos

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"
)

func TestDurableAcceptedAndCommittedSurviveRestart(t *testing.T) {
	dir := t.TempDir()
	s, e := OpenStore(dir)
	if e != nil {
		t.Fatal(e)
	}
	b := Ballot{1, "kv-0"}
	v := Value{"key", "value", "request"}
	if ok, e := s.Accept(1, b, v); e != nil || !ok {
		t.Fatalf("accept %v %v", ok, e)
	}
	if e = s.Commit(1, v); e != nil {
		t.Fatal(e)
	}
	s.Close()
	s, e = OpenStore(dir)
	if e != nil {
		t.Fatal(e)
	}
	defer s.Close()
	m, slot := s.Entries()
	if slot != 1 || m["key"] != "value" {
		t.Fatalf("lost durable state: %#v slot=%d", m, slot)
	}
}
func TestRecoveryTruncatesOnlyIncompleteFinalRecord(t *testing.T) {
	dir := t.TempDir()
	s, e := OpenStore(dir)
	if e != nil {
		t.Fatal(e)
	}
	if _, _, e = s.Promise(Ballot{1, "kv-0"}); e != nil {
		t.Fatal(e)
	}
	s.Close()
	p := filepath.Join(dir, "accepted.wal")
	f, e := os.OpenFile(p, os.O_APPEND|os.O_WRONLY, 0600)
	if e != nil {
		t.Fatal(e)
	}
	f.WriteString("{partial")
	f.Close()
	s, e = OpenStore(dir)
	if e != nil {
		t.Fatal(e)
	}
	defer s.Close()
	if got := s.Promised(); got.Counter != 1 {
		t.Fatalf("valid prefix lost: %#v", got)
	}
}
func TestRejectsConflictingSameBallotSlot(t *testing.T) {
	s, e := OpenStore(t.TempDir())
	if e != nil {
		t.Fatal(e)
	}
	defer s.Close()
	b := Ballot{1, "kv-0"}
	if ok, e := s.Accept(1, b, Value{"a", "1", "r1"}); e != nil || !ok {
		t.Fatal(ok, e)
	}
	if _, e = s.Accept(1, b, Value{"a", "2", "r2"}); e == nil {
		t.Fatal("conflicting acceptance succeeded")
	}
}
func TestPromiseCoversEverySlot(t *testing.T) {
	s, e := OpenStore(t.TempDir())
	if e != nil {
		t.Fatal(e)
	}
	defer s.Close()
	if _, ok, e := s.Promise(Ballot{5, "kv-1"}); !ok || e != nil {
		t.Fatal(ok, e)
	}
	for _, slot := range []uint64{1, 7, 900} {
		if ok, _ := s.Accept(slot, Ballot{4, "kv-0"}, Value{"k", "v", "r"}); ok {
			t.Fatalf("slot %d accepted a ballot below the promise", slot)
		}
	}
	if got, ok, _ := s.Promise(Ballot{3, "kv-0"}); ok || got.Counter != 5 {
		t.Fatalf("a lower prepare was promised, or the promised ballot not answered: %v %v", got, ok)
	}
	if ok, _ := s.Accept(2, Ballot{5, "kv-1"}, Value{"k", "v", "r"}); !ok {
		t.Fatal("the promised ballot was refused")
	}
}
func TestEntriesStopAtTheFirstUncommittedSlot(t *testing.T) {
	s, e := OpenStore(t.TempDir())
	if e != nil {
		t.Fatal(e)
	}
	defer s.Close()
	for _, slot := range []uint64{1, 3} {
		if e = s.Commit(slot, Value{"k", fmt.Sprint(slot), fmt.Sprint(slot)}); e != nil {
			t.Fatal(e)
		}
	}
	if m, last := s.Entries(); last != 1 || m["k"] != "1" {
		t.Fatalf("listed past the gap at slot 2: %v through %d", m, last)
	}
	if e = s.Commit(2, Value{}); e != nil { // a no-op fills the gap
		t.Fatal(e)
	}
	if m, last := s.Entries(); last != 3 || m["k"] != "3" || len(m) != 1 {
		t.Fatalf("the prefix did not reach slot 3 once slot 2 committed: %v through %d", m, last)
	}
}
