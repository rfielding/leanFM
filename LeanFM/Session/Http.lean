import LeanFM.Session.Global
import Std.Data.HashSet

/-!
# The HTTP call discipline

Optional. Over HTTP a response travels back on the connection its request came in on. So every
message on an HTTP channel is either a request to a role that serves requests, or the response
to the nearest pending request in its `cause` chain, sent back to the role that asked. A global
type that breaks the rule is *cut*: it must be un-cut by writing the missing calls and returns,
or by giving the receiver an interface to call.
-/

namespace LeanFM.Session.Global

variable {R : Type} [DecidableEq R] [ToString R]

/-- Runs that reach the end of the protocol: like `runs`, but a run that goes round a loop again
(ends at `continue`) is left out, since it has not finished. -/
partial def finishedRuns : Global R → List (List (Step R))
  | .msg i k => (finishedRuns k).map (.msg i :: ·)
  | .act r l k => (finishedRuns k).map (.act r l :: ·)
  -- every finished run of a branch, then of what follows (paths listed: HTTP's checks read runs)
  | .choice bs k => (bs.flatMap finishedRuns).flatMap (fun p => (finishedRuns k).map (p ++ ·))
  | .par bs k | .join _ bs k =>
    let front := bs.foldl (fun acc b => acc.flatMap (fun p => (finishedRuns b).map (p ++ ·))) [[]]
    front.flatMap (fun p => (finishedRuns k).map (p ++ ·))
  | .loop _ b => finishedRuns b
  | .sessions b k => finishedRuns k ++ (finishedRuns b).flatMap (fun p => (finishedRuns k).map (p ++ ·))
  | .box _ b k => finishedRuns (andThen b k)
  | .var _ => []
  | .done => [[]]

/-- Replays one run on the HTTP channels: the requests still waiting for a response at its end
(id or label, caller, callee, label) and the cuts found on the way. -/
def replay (isHttp : R → R → Bool) (mayCall : R → R → Bool) (streams : R → R → Bool)
    (run : List (Step R)) : List (String × R × R × String) × List String :=
  let msgs := run.filterMap (fun s => match s with | .msg i => some i | .act _ _ => none)
  let byId (id : String) := msgs.find? (·.id == some id)
  let chain (i : Interaction R) : List String :=
    let rec go (fuel : Nat) (c : Option String) : List String :=
      match fuel, c with
      | fuel + 1, some id => id :: go fuel ((byId id).bind (·.cause))
      | _, _ => []
    go 64 i.cause
  -- pending: (key, caller, callee, label, answered at least once)
  let step := fun (acc : List (String × R × R × String × Bool) × List String) (i : Interaction R) =>
    let (pending, cuts) := acc
    if !isHttp i.src i.dst then acc else
    let inChain := (chain i).filterMap (fun id => pending.find? (·.1 == id))
    -- a response: the nearest pending request in the cause chain made by the receiver of this
    -- message to its sender
    match inChain.find? (fun (_, caller, callee, _, _) => callee == i.src && caller == i.dst) with
    | some (p, caller, callee, _, _) =>
      (if streams caller callee
        then pending.map (fun e => if e.1 == p then (e.1, e.2.1, e.2.2.1, e.2.2.2.1, true) else e)
        else pending.filter (·.1 != p), cuts)
    | none =>
      let cuts :=
        if mayCall i.src i.dst then cuts
        else match inChain.find? (fun (_, _, callee, _, _) => callee == i.src) with
          | some (p, caller, _, _, _) => cuts ++ [s!"{i.label} answers {p}, which {caller} sent to {i.src}, but goes to {i.dst}"]
          | none => cuts ++ [s!"{i.label} is a request from {i.src} to {i.dst}, which {i.src} may not call"]
      (pending ++ [((i.id.getD i.label), i.src, i.dst, i.label, false)], cuts)
  let (pending, cuts) := msgs.foldl step ([], [])
  (pending.filterMap (fun (k, a, b, l, answered) => if answered then none else some (k, a, b, l)), cuts)

/-- One replay state on the HTTP channels: the requests still pending (key, caller, callee, label,
answered at least once) and the cause of each message with an id seen so far, for cause chains. -/
structure HttpState (R : Type) where
  pending : List (String × R × R × String × Bool) := []
  causes : List (String × Option String) := []
  /-- the number of `causes`: equal lists have equal numbers, so states are compared without
  writing the list out (selfhost.session.no-path-listing) -/
  causesKey : Nat := 0

/-- Numbers for lists of causes: a list is the number of its tail with the newest (id, cause). -/
abbrev CauseKeys := StateM (Std.HashMap (Nat × String × String) Nat)

def causeKey (tail : Nat) (id : String) (cause : Option String) : CauseKeys Nat := do
  let m ← get
  let k := (tail, id, cause.getD "\u0000")
  match m.get? k with
  | some n => pure n
  | none => let n := m.size + 1; set (m.insert k n); pure n

/-- Replay one message from a state: the state after it and the cuts it makes. -/
def replayStep (isHttp : R → R → Bool) (mayCall : R → R → Bool) (streams : R → R → Bool)
    (st : HttpState R) (i : Interaction R) : CauseKeys (HttpState R × List String) := do
  let st ← match i.id with
    | some id => do pure { st with causes := (id, i.cause) :: st.causes, causesKey := ← causeKey st.causesKey id i.cause }
    | none => pure st
  if !isHttp i.src i.dst then return (st, [])
  let chain : List String :=
    let rec go (fuel : Nat) (c : Option String) : List String :=
      match fuel, c with
      | fuel + 1, some id => id :: go fuel ((st.causes.lookup id).join)
      | _, _ => []
    go 64 i.cause
  let pending := st.pending
  let inChain := chain.filterMap (fun id => pending.find? (·.1 == id))
  -- a response: the nearest pending request in the cause chain made by the receiver of this
  -- message to its sender
  match inChain.find? (fun (_, caller, callee, _, _) => callee == i.src && caller == i.dst) with
  | some (p, caller, callee, _, _) =>
    return ({ st with pending := if streams caller callee
        then pending.map (fun e => if e.1 == p then (e.1, e.2.1, e.2.2.1, e.2.2.2.1, true) else e)
        else pending.filter (·.1 != p) }, [])
  | none =>
    let cuts :=
      if mayCall i.src i.dst then []
      else match inChain.find? (fun (_, _, callee, _, _) => callee == i.src) with
        | some (p, caller, _, _, _) => [s!"{i.label} answers {p}, which {caller} sent to {i.src}, but goes to {i.dst}"]
        | none => [s!"{i.label} is a request from {i.src} to {i.dst}, which {i.src} may not call"]
    return ({ st with pending := pending ++ [((i.id.getD i.label), i.src, i.dst, i.label, false)] }, cuts)

/-- The states without repeats: two paths that leave the same requests pending and saw the same
messages with ids are one state from here on, so a long protocol is not replayed path by path. -/
def dedupeHttp (sts : List (HttpState R)) : List (HttpState R) := Id.run do
  let mut keys : Std.HashSet String := {}
  let mut out : Array (HttpState R) := #[]
  for st in sts do
    let k := toString (st.pending.map fun (a, b, c, d, e) => (a, toString b, toString c, d, e)) ++ "|" ++ toString st.causesKey
    if !keys.contains k then
      keys := keys.insert k
      out := out.push st
  return out.toList

/-- Replay a global type from the states given: the states where it finishes, those that went back
into a loop, and the cuts found, each once in the order found. Each part is walked once with the
distinct states that reach it (selfhost.session.no-path-listing), as the paths through it were. -/
partial def replayAll (isHttp : R → R → Bool) (mayCall : R → R → Bool) (streams : R → R → Bool) :
    List (HttpState R) → Global R → CauseKeys (List (HttpState R) × List (HttpState R) × List String)
  | sts, .msg i k => do
    let rs ← sts.mapM (replayStep isHttp mayCall streams · i)
    let (fin, back, cuts) ← replayAll isHttp mayCall streams (dedupeHttp (rs.map (·.1))) k
    pure (fin, back, rs.flatMap (·.2) ++ cuts)
  | sts, .act _ _ k => replayAll isHttp mayCall streams sts k
  | sts, .choice bs k => do
    let rs ← bs.mapM (replayAll isHttp mayCall streams sts)
    let (fin, back, cuts) ← replayAll isHttp mayCall streams (dedupeHttp (rs.flatMap (·.1))) k
    pure (fin, dedupeHttp (rs.flatMap (·.2.1) ++ back), rs.flatMap (·.2.2) ++ cuts)
  | sts, .par bs k | sts, .join _ bs k => inOrder sts (bs ++ [k])
  | sts, .loop _ b => replayAll isHttp mayCall streams sts b
  | sts, .sessions b k => do
    let (f1, b1, c1) ← replayAll isHttp mayCall streams sts k
    let (f2, b2, c2) ← inOrder sts [b, k]
    pure (dedupeHttp (f1 ++ f2), dedupeHttp (b1 ++ b2), c1 ++ c2)
  | sts, .box _ b k => inOrder sts [b, k]
  | sts, .var _ => pure ([], sts, [])
  | sts, .done => pure (sts, [], [])
where
  inOrder (sts : List (HttpState R)) : List (Global R) → CauseKeys (List (HttpState R) × List (HttpState R) × List String)
    | [] => pure (sts, [], [])
    | g :: rest => do
      let (fin, back, cuts) ← replayAll isHttp mayCall streams sts g
      let (f2, b2, c2) ← inOrder fin rest
      pure (f2, dedupeHttp (back ++ b2), cuts ++ c2)

/-- Cuts when some responses are streams. `streams a b` says that a response from `b` to `a` may
be a stream (server-sent events, chunked transfer): any number of messages travel back on the
connection the request came in on, so answering a request does not close it. A request that a
run reaching the end of the protocol leaves without any response is a cut too: over HTTP every
request gets one. Replayed over the distinct states that reach each part, not path by path. -/
def httpCutsStreaming (g : Global R) (isHttp : R → R → Bool) (mayCall : R → R → Bool)
    (streams : R → R → Bool) : List String :=
  let (fin, _, cuts) := (replayAll isHttp mayCall streams [{}] g).run' {}
  let unanswered := fin.flatMap fun st =>
    (st.pending.filterMap fun (k, a, b, l, answered) => if answered then none else some (k, a, b, l)).map fun (k, caller, callee, label) =>
      let name := if k == label then label else s!"{label} ({k})"
      s!"{name} from {caller} to {callee} never gets a response"
  (cuts ++ unanswered).eraseDups

/-- Cuts on HTTP channels. `isHttp a b` says whether the channel from `a` to `b` is HTTP, and
`mayCall a b` whether `a` may start a request to `b` (in a deployment, whether `b` exposes an
interface that `a` can reach). -/
def httpCuts (g : Global R) (isHttp : R → R → Bool) (mayCall : R → R → Bool) : List String :=
  httpCutsStreaming g isHttp mayCall (fun _ _ => false)

end LeanFM.Session.Global
