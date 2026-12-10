package trace

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestEventLinesBeginWithTheMarker(t *testing.T) {
	p := filepath.Join(t.TempDir(), "events.log")
	s, e := Open(p, "kv-0")
	if e != nil {
		t.Fatal(e)
	}
	a := s.Emit(Event{Session: "r1", Protocol: "QuorumWrite", Label: "Fsync", At: "Kv0/kv-0", Act: true})
	b := s.Emit(Event{Session: "r1", Protocol: "QuorumWrite", Label: "Accept", From: "Kv0/kv-0", To: "Kv1/kv-1", Cause: a})
	s.Close()
	if a == b || !strings.HasPrefix(a, "kv-0@") {
		t.Fatalf("ids not unique per actor: %q %q", a, b)
	}
	data, _ := os.ReadFile(p)
	lines := strings.Split(strings.TrimSpace(string(data)), "\n")
	if len(lines) != 2 {
		t.Fatalf("want 2 lines, got %q", data)
	}
	for _, l := range lines {
		if !strings.HasPrefix(l, `{"type":"leanFM",`) {
			t.Fatalf("line does not begin with the marker: %s", l)
		}
	}
	if !strings.Contains(lines[1], `"cause":"`+a+`"`) {
		t.Fatalf("cause not written: %s", lines[1])
	}
}

// A sink reopened for a restarted actor, appending to the same log, never repeats an id.
func TestReopenedSinkNeverRepeatsAnId(t *testing.T) {
	path := filepath.Join(t.TempDir(), "events.log")
	a, err := Open(path, "kv-2")
	if err != nil {
		t.Fatal(err)
	}
	first := a.Emit(Event{Label: "Unavailable"})
	a.Close()
	b, err := Open(path, "kv-2")
	if err != nil {
		t.Fatal(err)
	}
	second := b.Emit(Event{Label: "Restarted"})
	b.Close()
	if first == second || !strings.HasPrefix(first, "kv-2@") {
		t.Fatalf("ids %q and %q", first, second)
	}
}
