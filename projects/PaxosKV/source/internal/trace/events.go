// requirement:output:paxos.concurrent.order -- observable events as LeanFM event lines, so a run is
// checked against the protocols in spec/PaxosKV.leanfm (make log-check).
package trace

import (
	"encoding/json"
	"os"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
)

// Event is one LeanFM event line: a message (From and To, each Role/instance) or a role's own
// event (At). Cause names the event that caused it; Fields are the message's declared fields.
type Event struct {
	Type     string         `json:"type"`
	TS       string         `json:"ts"`
	ID       string         `json:"id"`
	Session  string         `json:"session"`
	Label    string         `json:"label"`
	From     string         `json:"from,omitempty"`
	To       string         `json:"to,omitempty"`
	At       string         `json:"at,omitempty"`
	Act      bool           `json:"act,omitempty"`
	Cause    string         `json:"cause,omitempty"`
	Protocol string         `json:"protocol"`
	Actor    string         `json:"actor"`
	Fields   map[string]any `json:"fields,omitempty"`
}

// Sink writes one process's events; an empty Sink (no file) writes nothing but still names events.
type Sink struct {
	Actor string
	mu    sync.Mutex
	file  *os.File
}

// seq numbers every event of the process, whatever sink writes it, so a sink reopened for a
// restarted actor in the same process never repeats an id.
var seq atomic.Uint64

func Open(path, actor string) (*Sink, error) {
	if path == "" {
		return &Sink{Actor: actor}, nil
	}
	f, e := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0600)
	return &Sink{Actor: actor, file: f}, e
}

// Emit writes e as one line in one write and returns its id, actor@pid:n, unique across processes and across restarts appended to one log.
func (s *Sink) Emit(e Event) string {
	if s == nil {
		return ""
	}
	e.Type = "leanFM"
	e.Actor = s.Actor
	if e.ID == "" {
		e.ID = s.Actor + "@" + strconv.Itoa(os.Getpid()) + ":" + strconv.FormatUint(seq.Add(1), 10)
	}
	if e.TS == "" {
		e.TS = strconv.FormatInt(time.Now().UnixNano(), 10)
	}
	if s.file != nil {
		b, _ := json.Marshal(e)
		s.mu.Lock()
		s.file.Write(append(b, '\n'))
		s.mu.Unlock()
	}
	return e.ID
}

func (s *Sink) Close() error {
	if s != nil && s.file != nil {
		return s.file.Close()
	}
	return nil
}
