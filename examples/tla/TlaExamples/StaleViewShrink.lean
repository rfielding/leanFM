import TlaExamples.Model

/-! Transliterated from specifications/StaleViewShrink of github.com/tlaplus/Examples (MIT licence):
StaleShrink.tla with Nodes = {1, 2, 3, 4} and R = 1, L = 2, under the four configs' D and Rule.
A set of nodes is a bit mask, node n at bit n - 1. -/

namespace TlaExamples.StaleViewShrink
open LeanFM.Inductive

structure St where
  now : Nat
  holds : Nat
  intent : List Nat
  announced : Nat
  /-- Oldest first: (holders, announcers). -/
  snapshots : List (Nat × Nat)

structure Params where
  nodes : Nat
  R : Nat
  L : Nat
  D : Nat
  patient : Bool

def mem (m n : Nat) : Bool := (m >>> (n - 1)) % 2 = 1
def bit (n : Nat) : Nat := 1 <<< (n - 1)
def card (m : Nat) : Nat := if m = 0 then 0 else m % 2 + card (m / 2)
/-- Set difference. -/
def diff (a b : Nat) : Nat := a - (a &&& b)
def full (k : Nat) : Nat := (1 <<< k) - 1

def Params.span (p : Params) : Nat := p.D + 2 * p.L + 1
def Params.horizon (p : Params) : Nat :=
  p.span + p.D + 2 + (if p.patient then p.nodes * (p.D + 2 * p.L + 2) else 0)

def announcers (s : St) : Nat :=
  (List.range s.intent.length).foldl (fun m i => if s.intent[i]! ≠ 0 then m ||| bit (i + 1) else m) 0

/-- `View(a)`. -/
def view (p : Params) (s : St) (a : Nat) : Nat × Nat :=
  if s.now ≥ a then s.snapshots[s.snapshots.length - a]! else (full p.nodes, 0)

/-- `Decide(n, view)`: 0 "go", 1 "wait", 2 "withdraw". -/
def decide (p : Params) (n : Nat) (v : Nat × Nat) : Nat :=
  let (hs, its) := v
  let lower := its &&& (bit n - 1)
  let higher := diff (diff its (bit n - 1)) (bit n)
  if !p.patient then
    if card (diff (diff hs (bit n)) lower) ≥ p.R then 0 else 2
  else
    let eff := card (diff (diff hs (bit n)) (diff its (bit n)))
    if eff ≥ p.R then 0 else if higher ≠ 0 && lower = 0 then 1 else 2

def spec (p : Params) : Search St where
  init := [⟨0, full p.nodes, List.replicate p.nodes 0, 0, []⟩]
  actions :=
    let nodes := (List.range p.nodes).map (· + 1)
    [("Announce", fun s => nodes.filterMap fun n =>
        if s.now < p.span && mem s.holds n && !mem s.announced n then
          some { s with intent := s.intent.set (n - 1) (s.now + p.D), announced := s.announced ||| bit n }
        else none),
     ("Recheck", fun s => nodes.flatMap fun n =>
        if mem s.holds n && s.intent[n - 1]! = s.now && s.intent[n - 1]! ≠ 0 then
          (List.range p.L).map fun k =>
            let d := decide p n (view p s (k + 1))
            { s with holds := if d = 0 then diff s.holds (bit n) else s.holds,
                     intent := s.intent.set (n - 1) (if d = 1 then s.now + 1 else 0) }
        else []),
     ("AdvanceTime", fun s =>
        if s.now < p.horizon && nodes.all (fun n => !mem s.holds n || s.intent[n - 1]! ≠ s.now || s.intent[n - 1]! = 0) then
          let sn := s.snapshots ++ [(s.holds, announcers s)]
          [{ s with now := s.now + 1, snapshots := if sn.length > p.L then sn.drop 1 else sn }]
        else []),
     ("Done", fun s => if s.now = p.horizon then [s] else [])]
  key := fun s => s!"{s.now},{s.holds},{s.intent},{s.announced},{s.snapshots}"

def typeOK (p : Params) (s : St) : Bool :=
  s.now ≤ p.horizon && s.holds < bit (p.nodes + 1) && s.intent.all (· ≤ p.horizon + p.D) &&
  s.announced < bit (p.nodes + 1) && s.snapshots.length ≤ p.L

def safety (p : Params) (s : St) : Bool := card s.holds ≥ p.R

def progress (p : Params) (s : St) : Bool :=
  !(s.now = p.horizon && s.announced ≠ 0 && p.nodes > p.R) || s.holds ≠ full p.nodes

def model (config : String) (p : Params) (manifest : Option Nat) : Model :=
  Model.ofSearch "StaleViewShrink" "StaleShrink.tla" config (spec p)
    [("TypeOK", typeOK p), ("Safety", safety p), ("Progress", progress p)] (manifest := manifest)

def models : List Model :=
  [model "StaleShrink.cfg" ⟨4, 1, 2, 2, true⟩ (some 16848),
   { model "StaleShrinkV3Cascade.cfg" ⟨4, 1, 2, 4, false⟩ none with result := "Safety" },
   { model "StaleShrinkV6TooShort.cfg" ⟨4, 1, 2, 1, true⟩ none with result := "Safety" },
   model "StaleShrinkV6Wait2x.cfg" ⟨4, 1, 2, 4, true⟩ (some 43348)]

end TlaExamples.StaleViewShrink
