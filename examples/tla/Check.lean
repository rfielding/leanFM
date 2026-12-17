import TlaExamples.All

/-! `lake env lean --run Check.lean [slow]` runs every fast model (or, with slow, every slow one) with explore and compares it with what its file records
TLC finding, and checks every directory of the examples is transliterated or listed with its reason
(selfhost.logic.tla-examples). -/

open TlaExamples

def key (m : Model) : String := m.dir ++ "/" ++ m.config

/-- Every model against what its file records TLC finding; every directory of the examples covered. -/
def check (slow : Bool) : IO UInt32 := do
  let mut bad := 0
  let mut matched := 0
  let chosen := models.filter (·.isSlow == slow)
  for m in chosen do
    let t0 ← IO.monoMsNow
    let v := m.judge
    let ms := (← IO.monoMsNow) - t0
    if v.startsWith "MISMATCH" then bad := bad + 1
    if v.startsWith "match" then matched := matched + 1
    IO.println s!"{key m}: {v} ({ms} ms){if m.note.isEmpty then "" else s!" [{m.note}]"}"
  for s in skipped do
    IO.println s!"{s.dir}: not transliterated: {s.reason}"
  let covered := models.map (·.dir) ++ skipped.map (·.dir)
  for d in dirs do
    unless covered.contains d do
      IO.println s!"{d}: MISSING: neither transliterated nor listed with a reason"
      bad := bad + 1
  let which := if slow then "slow" else "fast"
  IO.println s!"{matched} of {chosen.length} {which} models match TLC ({models.length - chosen.length} more in the {if slow then "fast" else "slow"} check); {skipped.length} of {dirs.length} directories listed with a reason; {bad} failing"
  return if bad == 0 then 0 else 1

def main : List String → IO UInt32
  | ["slow"] => check true
  | _ => check false
