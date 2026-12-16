import spec.Voting

/-! make search-proof: search Paxos's voting on growing instances, as TLC would, and check the
candidate invariants with Houdini at 3 acceptors (selfhost.logic.search-to-proof). The proof in
spec/Voting.lean covers every instance; the Makefile times its check beside these. -/

open LeanFM.Inductive PaxosKV.Voting

def describe (B : Nat) : Dropped (St 3) → String
  | .unreached n s => s!"  dropped {n}: false in reached state {key B s}"
  | .cti n s act t r =>
    s!"  dropped {n}: CTI {key B s} --{act}--> {key B t} ({if r then "reached by search" else "not reached by search"})"

def runHoudini (title : String) (B V : Nat) (cands : List (String × (St 3 → Bool))) : IO Unit := do
  let S := search 3 B V
  let r := explore S []
  let dom := domain 3 B V
  let t0 ← IO.monoMsNow
  let (kept, dropped) := houdini S r.reached dom cands
  let ms := (← IO.monoMsNow) - t0
  IO.println s!"{title}: 3 acceptors, {B} ballots, {V} values; {r.states} reached, {dom.size} in the domain, {ms} ms"
  IO.println s!"  kept: {", ".intercalate kept}"
  for d in dropped do IO.println (describe B d)

def row (n B V limit : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let line ← match n with
    | 3 => pure (let r := explore (search 3 B V) [("Agreement", ((candidates (n := 3) B V).find? (·.1 == "Agreement")).get!.2)] limit
                 (r.states, r.transitions, r.depth, r.limited, r.violation.isSome))
    | 4 => pure (let r := explore (search 4 B V) [("Agreement", ((candidates (n := 4) B V).find? (·.1 == "Agreement")).get!.2)] limit
                 (r.states, r.transitions, r.depth, r.limited, r.violation.isSome))
    | _ => pure (let r := explore (search 5 B V) [("Agreement", ((candidates (n := 5) B V).find? (·.1 == "Agreement")).get!.2)] limit
                 (r.states, r.transitions, r.depth, r.limited, r.violation.isSome))
  let ms := (← IO.monoMsNow) - t0
  let (states, transitions, depth, limited, broken) := line
  IO.println s!"  {n} acceptors, {B} ballots, {V} values: {states}{if limited then "+ (stopped at the limit)" else ""} states, {transitions} transitions, depth {depth}, {ms} ms{if broken then ", Agreement BROKEN" else ""}"

def main (args : List String) : IO UInt32 := do
  let limit := (args.head? >>= String.toNat?).getD 2000000
  IO.println "Search, as TLC does it: every reachable state listed, Agreement checked in each (a state is acceptor maxBal:votes by ballot, - for none)"
  for (n, B, V) in [(3, 2, 2), (3, 3, 2), (3, 3, 3), (3, 4, 2), (4, 3, 2), (5, 3, 2)] do
    row n B V limit
  IO.println ""
  runHoudini "Houdini" 2 2 (candidates 2 2)
  runHoudini "Houdini without VotesSafe" 2 2 ((candidates 2 2).filter (·.1 != "VotesSafe"))
  return 0
