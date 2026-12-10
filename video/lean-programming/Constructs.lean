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

--@scene fin
-- `Fin n` is a type that depends on a value: the numbers below `n`. Its second field is a proof.
#print Fin

def seats : List (Fin 3) := List.finRange 3
#eval seats
-- 3 is not below 3: the proof `decide` was asked for is false, so this term has no type
#check_failure (⟨3, by decide⟩ : Fin 3)
--@end

--@scene index
-- A vector of exactly three: index 2 needs no check at run time, the type already proved it.
set_option trace.compiler.ir.result true in
def third (v : Vector Nat 3) : Nat := v[2]

-- An array of any size: index 2 must be checked, and a default given.
set_option trace.compiler.ir.result true in
def thirdOr0 (a : Array Nat) : Nat := a[2]?.getD 0

#eval third #v[10, 20, 30]
#eval thirdOr0 #[10, 20]
--@end

--@scene port
/-- A structure whose second field is a proof: a `Port` cannot hold 99999. -/
structure Port where
  val : Nat
  ok : val ≤ 65535

/-- The one check, at the edge, where the number arrives: it yields the proof the structure needs. -/
def Port.ofNat? (n : Nat) : Option Port :=
  if h : n ≤ 65535 then some ⟨n, h⟩ else none

#eval (Port.ofNat? 8080).map (·.val)
#eval (Port.ofNat? 99999).map (·.val)

-- At run time the proof is gone: a Port is passed as its number alone.
set_option trace.compiler.ir.result true in
def Port.next (p : Port) : Nat := p.val + 1
--@end

--@scene depends
/-- A type computed from a value. -/
def Field : Bool → Type
  | true => Nat
  | false => String

/-- A function whose return type depends on its argument. -/
def defaultOf : (b : Bool) → Field b
  | true => (0 : Nat)
  | false => ("none" : String)

#eval defaultOf true
#eval defaultOf false
#check defaultOf true
#check defaultOf false
--@end

--@scene meet
/-- Application code: a function that runs. -/
def clampPort (n : Nat) : Nat := min n 65535

#eval clampPort 8080
#eval clampPort 99999

/-- Proof code: a theorem about that same function, for every n. Its type is a proposition. -/
theorem clampPort_le (n : Nat) : clampPort n ≤ 65535 := Nat.min_le_right n 65535

#check clampPort_le
#check clampPort_le 99999
--@end

--@scene decide
-- one case, computed: decide runs the function and compares
example : clampPort 70000 ≤ 65535 := by decide
-- a test, one run, checked as Lean compiles
#guard clampPort 70000 == 65535
-- every case needs a proof: the theorem above, used here as a value
example : ∀ n, clampPort n ≤ 65535 := clampPort_le
--@end

end LeanProgramming
