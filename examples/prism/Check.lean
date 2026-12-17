import PrismExamples.All

/-! `prism-check [slow]` builds every fast model (or, with slow, every slow one) and compares it with what
its file records PRISM finding: the state and transition counts exactly, each property's value within a
relative error of 1e-6 (an infinite value must be infinite). It also checks that every family of the suite
appears, with models or with a reason. -/

open PrismExamples LeanFM.Probabilistic

/-- The fast check builds a model of at most this many states and this many transitions. -/
def fastStates : Nat := 100000
def fastTransitions : Nat := 1000000

def PrismExamples.Model.label (m : Model) : String :=
  s!"{m.family}/{m.file}{if m.params.isEmpty then "" else s!" {m.params}"}"

/-- The most states a model is built with here: a model PRISM counts more of is listed but not run. -/
def buildLimit : Nat := 5000000

def PrismExamples.Model.whyNotRun (m : Model) : Option String :=
  m.notRun <|> (match m.prismStates with
    | some n => if n > buildLimit then some s!"{n} states (PRISM), over the {buildLimit}-state build limit here" else none
    | none => none)

def PrismExamples.Model.isSlow (m : Model) : Bool :=
  m.slow || m.whyNotRun.isSome || measuredSlow.contains m.label || m.prismStates.getD 0 > fastStates || m.prismTransitions.getD 0 > fastTransitions

def fmt (x : Float) : String := if x.isInf then "inf" else toString x

/-- The verdict on one model: its lines, and whether it failed. -/
def judge (m : Model) (r : Result) : List String × Bool := Id.run do
  let mut out := []
  let mut bad := false
  let count := fun (what : String) (mine : Nat) (theirs : Option Nat) =>
    match theirs with
    | some n => if n == mine then (s!"{mine} {what}", true) else (s!"{mine} {what}, PRISM {n}", false)
    | none => (s!"{mine} {what} (no count recorded)", true)
  let (s1, ok1) := count "states" r.states m.prismStates
  let (s2, ok2) := count "transitions" r.transitions m.prismTransitions
  let (s3, ok3) := if m.kind == .mdp then count "choices" r.choices m.prismChoices else ("", true)
  if !(ok1 && ok2 && ok3) || r.limited || !r.problems.isEmpty then bad := true
  out := out ++ [s!"  {", ".intercalate ([s1, s2, s3].filter (!·.isEmpty))}{if r.limited then ", LIMITED" else ""}"]
  for p in r.problems.toList.take 5 do out := out ++ [s!"  problem: {p}"]
  for a in r.answers do
    match a.reference with
    | some ref =>
      let ok := close a.value ref && !a.limited
      if !ok then bad := true
      out := out ++ [s!"  {a.name}: {fmt a.value} {if ok then "matches" else "MISMATCH:"} {fmt ref} ({a.source}){if a.limited then ", iteration LIMITED" else ""}"]
    | none => out := out ++ [s!"  {a.name}: {fmt a.value} (no reference value)"]
  return (out, bad)

def check (slow : Bool) : IO UInt32 := do
  let chosen := models.filter (·.isSlow == slow)
  let mut failed := 0
  let mut notRun := 0
  for m in chosen do
    if let some why := m.whyNotRun then
      notRun := notRun + 1
      IO.println s!"{m.label}: not run: {why}"
      continue
    let t0 ← IO.monoMsNow
    let r := m.run ()
    let (lines, bad) := judge m r
    let ms := (← IO.monoMsNow) - t0
    if bad then failed := failed + 1
    IO.println s!"{m.label}: {if bad then "MISMATCH" else "match"} ({ms} ms){if m.note.isEmpty then "" else s!" [{m.note}]"}"
    for l in lines do IO.println l
  -- every family appears
  let covered := fun (f : String) => models.any (·.family == f) || skipped.any (·.family == f)
  let missing := families.filter (!covered ·)
  for f in missing do IO.println s!"MISSING: {f} has neither a model nor a reason"
  let which := if slow then "slow" else "fast"
  IO.println s!"{chosen.length - notRun - failed} of {chosen.length - notRun} {which} models match PRISM{if notRun > 0 then s!", {notRun} listed but not run" else ""} ({models.length - chosen.length} more in the {if slow then "fast" else "slow"} check); {skipped.length} of {families.length} families listed with a reason; {failed} failing"
  return if failed == 0 && missing.isEmpty then 0 else 1

def main : List String → IO UInt32
  | ["slow"] => check true
  | _ => check false
