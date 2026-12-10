import Lean.Data.Json
import LeanFM.Session.HandlerExplore

/-! # The Lean the server is written in, small enough to run

The video "Lean as a programming language" shows LeanFM's server (Server.lean, LeanFM/MCP.lean)
and then these small copies of the same constructs, each with what Lean prints for it. make
video-check compiles this file; capture.py saves Lean's own messages for it. -/

open Lean

namespace LeanProgramming

--@scene except
/-- A port read from text, as Server.lean's configuredPort reads LEANFM_PORT: `Except` carries
the error, `do` sequences the steps, `match` takes the `Option` apart. -/
def port (raw : String) : Except String UInt16 := do
  match raw.toNat? with
  | some p =>
      if p ≤ 65535 then pure (UInt16.ofNat p)
      else throw "the port must be between 0 and 65535"
  | none => throw "the port must be a decimal number"

#eval port "8080"
#eval port "99999"
#eval port "http"
--@end

--@scene json
/-- A tool call's arguments, as MCP's tools/call carries them. -/
def args : Json := Json.mkObj [("formula", "(possibly (on PutResponse))"), ("states", 100)]

#eval args.compress
#eval args.getObjValAs? String "formula"
#eval args.getObjValAs? Nat "states"
#eval (args.getObjVal? "missing").isOk
-- the cache key protocolViewCached uses: a hash of the arguments' text
#eval hash args.compress == hash (Json.mkObj [("formula", "(possibly (on PutResponse))"), ("states", 100)]).compress
--@end

--@scene ref
/-- Keep at most two answers, newest last, as MCP.lean keeps its views and runs (keptRunCount 8). -/
def keep (cache : IO.Ref (Array (UInt64 × String))) (key : UInt64) (answer : String) : IO Unit :=
  cache.modify fun ks =>
    let ks := ks.push (key, answer)
    if ks.size > 2 then ks.extract (ks.size - 2) ks.size else ks

#eval show IO _ from do
  let cache ← IO.mkRef #[]
  for k in [1, 2, 3] do keep cache k s!"answer {k}"
  return (← cache.get)
--@end

--@scene explore
/-- A handler: state and one message to the next state and a reply. -/
def counter (n : Nat) : String → Nat × String
  | "inc" => (n + 1, "ok")
  | _ => (0, "reset")

/-- TLC's configuration, as exploreHandler's arguments: the messages offered in each state, the
CONSTRAINT (expand only n < 5), the INVARIANT, the replies counted, the start and the bound. -/
def run (inv : Nat → Bool) (bound : Nat) :=
  let r := LeanFM.Session.exploreHandler counter (fun _ => ["inc", "reset"]) (· < 5) inv (· == "reset") 0 bound
  (r.states, r.steps, r.failures, r.firstFailure, r.fired, r.complete)

#eval run (· ≤ 5) 100   -- every state within the constraint expanded: complete
#eval run (· < 5) 100   -- the invariant fails, and the first state that breaks it is named
#eval run (· ≤ 5) 3     -- the bound is full first: incomplete, never "no failures" by accident
--@end

end LeanProgramming
