import Lean.Data.Json
import Std.Time
import LeanFM.EventLine

/-! Writing event lines (clause selfhost.session.event-log): this process's sink, ids and clock, and
`emit`. The line format, and reading events back out of a log, are pure and in `LeanFM.EventLine`. -/

namespace LeanFM.EventLog
open Lean


/-- Where this process writes its event lines: set by a server's main (standard output, or standard
error where standard output carries a protocol), empty elsewhere, so tests write none. -/
initialize sink : IO.Ref (Option IO.FS.Stream) ← IO.mkRef none

/-- This process's events so far, for ids and prev. -/
initialize counter : IO.Ref Nat ← IO.mkRef 0
initialize lastId : IO.Ref (Option String) ← IO.mkRef none
/-- Host events refused and not written (selfhost.session.real-events). -/
initialize droppedHostEvents : IO.Ref Nat ← IO.mkRef 0

/-- Nanoseconds since the Unix epoch now. -/
def nowNs : IO Nat := do
  return (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val.toNat

/-- Write one event of `protocol` (and its version, only when the protocol declares versions) on `h`
with a single write, and return its id. `kind` is either a message `(from, to)` or a role's own event
`at`. `ts` defaults to now. -/
def emit (h : IO.FS.Stream) (actor session protocol label : String)
    (kind : Sum (String × String) String) (ts : Option Nat := none) (cause : Option String := none)
    (payload : Json := Json.null) (version : Option Nat := none) : IO String := do
  let n ← counter.modifyGet fun c => (c + 1, c + 1)
  let id := s!"{actor}:{n}"
  let prev ← lastId.get
  let ts ← match ts with | some t => pure t | none => nowNs
  let roles : List (String × Json) := match kind with
    | .inl (f, t) => [("from", Json.str f), ("to", Json.str t)]
    | .inr r => [("at", Json.str r), ("act", Json.bool true)]
  let fields : List (String × Json) :=
    [("ts", Json.str (toString ts)), ("id", Json.str id), ("session", Json.str session), ("label", Json.str label)] ++ roles ++
    (match prev with | some p => [("prev", Json.arr #[Json.str p])] | none => []) ++
    (match cause with | some c => [("cause", Json.str c)] | none => []) ++
    [("protocol", Json.str protocol)] ++ (match version with | some v => [("version", toJson v)] | none => []) ++
    [("actor", Json.str actor)]
  h.putStr (line fields payload ++ "\n")
  h.flush
  lastId.set (some id)
  return id

end LeanFM.EventLog
