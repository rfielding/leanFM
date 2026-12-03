import LeanFM.CtlRatio
import LeanFM.SessionCtl.SpecCheck
import LeanFM.Session.Text

/-! `make ctl-ratio`: time the checker on random formulas and run the ratio test (clause
selfhost.session.ctl-ratio). Native, so the times are the compiled checker's. Writes
book/generated/ctl-ratio.json, ctl-ratio.tex and the two charts in both themes; exits non-zero,
naming the slopes, when they break the clause's conditions. -/

open Lean LeanFM.Logic LeanFM.CtlRatio LeanFM.Session

def sizes : List Nat := [100, 300, 1000, 3000, 10000, 30000]
def perSize : Nat := 5
def states : Nat := 2000

/-- `--build`: the model's own construction timed against |M| (selfhost.session.ctl-ratio): random
tasks of `buildSizes` states (900 to 100,000, so |M| spans two orders of magnitude), each parsed once and built `perBuild` times, after a warm-up. -/
def buildSizes : List Nat := [900, 3000, 10000, 30000, 100000]
def perBuild : Nat := 3

def buildRun (out : String) : IO UInt32 := do
  let mut checksum := 0
  if let some t := task 1000 99 then
    checksum := checksum + ((buildModel t (modelBounds 1000)).map Model.measure).getD 0
  let mut pts : Array Point := #[]
  for n in buildSizes do
    let some t := task n (UInt64.ofNat n) | IO.eprintln s!"ctl-ratio: the random task of {n} states could not be read"; return 1
    let mut total : Float := 0
    let mut size := 0
    for _ in [0:perBuild] do
      let t0 ← IO.monoNanosNow
      let m := buildModel t (modelBounds n)
      size := (m.map Model.measure).getD 0
      checksum := checksum + size
      let t1 ← IO.monoNanosNow
      total := total + (t1 - t0).toFloat / 1e6
    -- fail at the first assumption: a model that was not built measures nothing
    if size == 0 then
      IO.eprintln s!"ctl-ratio: the model of {n} states was not built; nothing was timed"
      return 1
    let p : Point := { asked := n, size, ms := total / perBuild.toFloat }
    IO.println s!"|M| = {p.size} ({n} states): average {fmt p.ms 3} ms over {perBuild} builds"
    pts := pts.push p
  let rs := ratios pts.toList
  for o in rs do IO.println s!"  {o.name}: spread {fmt o.spread 4}, slope {fmt o.slope}, {reading o.slope}"
  IO.println s!"order found: {found rs} (checksum {checksum})"
  let name := "ctl-ratio-build"
  let j := Json.mkObj [("perSize", toJson perBuild), ("found", Json.str (found rs)),
    ("points", Json.arr (pts.map fun p => Json.mkObj [("asked", toJson p.asked), ("size", toJson p.size), ("ms", Json.str (fmt p.ms 4))])),
    ("orders", Json.arr (rs.toArray.map fun o => Json.mkObj [("order", Json.str o.name), ("slope", Json.str (fmt o.slope 3)),
      ("spread", Json.str (fmt o.spread 5)), ("reading", Json.str (reading o.slope)), ("ratios", toJson (o.ratios.map (fmt · 6)))]))]
  IO.FS.writeFile (out ++ name ++ ".json") (j.pretty ++ "\n")
  let rows := pts.toList.map fun p => s!"{p.size} & {fmt p.ms 3} \\\\"
  let slopes := rs.map fun o => s!"${o.name.replace "lg" "\\lg"}$ & {fmt o.spread 3} & {fmt o.slope} & {reading o.slope} \\\\"
  IO.FS.writeFile (out ++ name ++ ".tex") (
    s!"\\noindent Random tasks of {buildSizes.head!} to {buildSizes.getLast!} states; |M| from {pts[0]!.size} to {pts.back!.size} nodes plus steps, {perBuild} builds at each. Order found: ${(found rs).replace "lg" "\\lg"}$.\n" ++
    "\\begin{center}\\begin{tabular}{rr}\n$|M|$ & average build (ms) \\\\ \\hline\n" ++ "\n".intercalate rows ++
    "\n\\end{tabular}\\qquad\\begin{tabular}{lrrl}\norder $g$ & spread & slope & the ratio \\\\ \\hline\n" ++ "\n".intercalate slopes ++
    "\n\\end{tabular}\\end{center}\n")
  for (chart, d) in [(name ++ "-scatter", scatter pts.toList "|M|, nodes plus steps"), (name ++ "-test", ratioChart pts.toList rs "|M|")] do
    IO.FS.writeFile s!"{out}{chart}-light.svg" (d.svg .light)
    IO.FS.writeFile s!"{out}{chart}-dark.svg" (d.svg .dark)
  let bad := failures rs
  for b in bad do IO.eprintln s!"ctl-ratio: {b}"
  return if bad.isEmpty then 0 else 1

/-- `--choices`: reading, checking and exploring a protocol of k sequential two-way choices, timed
against k (selfhost.session.long-protocols): Text.parse, its issues and Global.stateGraph. -/
def choiceSizes : List Nat := [100, 300, 1000, 3000, 10000]
def perChoices : Nat := 3

def choicesText (k : Nat) : String :=
  "protocol P (A, B) {" ++ String.join ((List.range k).map fun i =>
    s!" choice \{ X{i} from A to B; } or \{ Y{i} from A to B; }") ++ " }"

def choicesRun (out : String) : IO UInt32 := do
  let mut pts : Array Point := #[]
  let mut checksum := 0
  -- warm-up, untimed
  let _ := LeanFM.Session.Text.parse (choicesText 100) none none 10000 { maxSteps := 400 }
  for k in choiceSizes do
    let text := choicesText k
    let lim : LeanFM.Session.Text.Limits := { maxSteps := 4 * k, maxBytes := 100 * k }
    let mut total : Float := 0
    for _ in [0:perChoices] do
      let t0 ← IO.monoNanosNow
      let states := match LeanFM.Session.Text.parse text none none (100 * k) lim with
        | .ok r => if (r.global.issues ["A", "B"]).isEmpty then
            (match r.global.stateGraph (2 * k + 10) with | .ok g => g.states.length | .error _ => 0) else 0
        | .error _ => 0
      let t1 ← IO.monoNanosNow
      checksum := checksum + states
      total := total + (t1 - t0).toFloat / 1e6
      -- fail at the first assumption: a protocol that was not read and explored measures nothing
      if states != k + 1 then
        IO.eprintln s!"ctl-ratio: {k} sequential choices gave {states} states, not {k + 1}; nothing was timed"
        return 1
    let p : Point := { asked := k, size := k, ms := total / perChoices.toFloat }
    IO.println s!"k = {k} choices: average {fmt p.ms 3} ms over {perChoices} reads"
    pts := pts.push p
  let rs := ratios pts.toList
  for o in rs do IO.println s!"  {o.name}: spread {fmt o.spread 4}, slope {fmt o.slope}, {reading o.slope}"
  IO.println s!"order found: {found rs} (checksum {checksum})"
  let name := "ctl-ratio-choices"
  let j := Json.mkObj [("perSize", toJson perChoices), ("found", Json.str (found rs)),
    ("points", Json.arr (pts.map fun p => Json.mkObj [("asked", toJson p.asked), ("size", toJson p.size), ("ms", Json.str (fmt p.ms 4))])),
    ("orders", Json.arr (rs.toArray.map fun o => Json.mkObj [("order", Json.str o.name), ("slope", Json.str (fmt o.slope 3)),
      ("spread", Json.str (fmt o.spread 5)), ("reading", Json.str (reading o.slope)), ("ratios", toJson (o.ratios.map (fmt · 6)))]))]
  IO.FS.writeFile (out ++ name ++ ".json") (j.pretty ++ "\n")
  let rows := pts.toList.map fun p => s!"{p.size} & {fmt p.ms 3} \\\\"
  let slopes := rs.map fun o => s!"${o.name.replace "lg" "\\lg"}$ & {fmt o.spread 3} & {fmt o.slope} & {reading o.slope} \\\\"
  IO.FS.writeFile (out ++ name ++ ".tex") (
    s!"\\noindent Protocols of {choiceSizes.head!} to {choiceSizes.getLast!} sequential two-way choices, read, checked and explored {perChoices} times at each. Order found: ${(found rs).replace "lg" "\\lg"}$.\n" ++
    "\\begin{center}\\begin{tabular}{rr}\n$k$ & average (ms) \\\\ \\hline\n" ++ "\n".intercalate rows ++
    "\n\\end{tabular}\\qquad\\begin{tabular}{lrrl}\norder $g$ & spread & slope & the ratio \\\\ \\hline\n" ++ "\n".intercalate slopes ++
    "\n\\end{tabular}\\end{center}\n")
  for (chart, d) in [(name ++ "-scatter", scatter pts.toList "k, sequential choices"), (name ++ "-test", ratioChart pts.toList rs "k")] do
    IO.FS.writeFile s!"{out}{chart}-light.svg" (d.svg .light)
    IO.FS.writeFile s!"{out}{chart}-dark.svg" (d.svg .dark)
  let bad := failures rs
  for b in bad do IO.eprintln s!"ctl-ratio: {b}"
  return if bad.isEmpty then 0 else 1

/-- `leanfm-ctl-ratio [--modes] [DIR/]`: the outputs go to DIR (book/generated/ unless given), so a
video's capture measures afresh without touching the book's committed run. With --modes the formulas
also use the coalition and knowledge operators over a model whose steps have senders and receivers,
and the outputs are named ctl-ratio-modes. -/
def main (args0 : List String) : IO UInt32 := do
  if args0.contains "--choices" then
    let rest := args0.filter (· != "--choices")
    return ← choicesRun (match rest with | d :: _ => if d.endsWith "/" then d else d ++ "/" | [] => "book/generated/")
  if args0.contains "--build" then
    let rest := args0.filter (· != "--build")
    return ← buildRun (match rest with | d :: _ => if d.endsWith "/" then d else d ++ "/" | [] => "book/generated/")
  let modes := args0.contains "--modes"
  let args := args0.filter (· != "--modes")
  let name := if modes then "ctl-ratio-modes" else "ctl-ratio"
  let some m := model states (withRoles := modes) | IO.eprintln "ctl-ratio: the random model could not be built"; return 1
  -- fail at the first assumption: the timings mean nothing over a model smaller than its states
  if m.size < states then
    IO.eprintln s!"ctl-ratio: the random model has {m.size} nodes, fewer than its {states} states; nothing was timed"
    return 1
  let mut checksum := 0
  -- warm-up: one formula of each size, untimed
  for s in sizes do
    checksum := checksum + ((Model.sat m (formula s 99 modes)).filter id).size
  let mut pts : Array Point := #[]
  for s in sizes do
    let mut total : Float := 0
    let mut measured := 0
    for k in [0:perSize] do
      let f := formula s (UInt64.ofNat (1000 * s + k)) modes
      measured := measured + dagSize f
      let t0 ← IO.monoNanosNow
      let r := Model.sat m f
      checksum := checksum + (r.filter id).size
      let t1 ← IO.monoNanosNow
      total := total + (t1 - t0).toFloat / 1e6
    let p : Point := { asked := s, size := measured / perSize, ms := total / perSize.toFloat }
    IO.println s!"|f| = {p.size} (asked {s}): average {fmt p.ms 3} ms over {perSize} formulas"
    pts := pts.push p
  let rs := ratios pts.toList
  for o in rs do IO.println s!"  {o.name}: spread {fmt o.spread 4}, slope {fmt o.slope}, {reading o.slope}"
  IO.println s!"order found: {found rs} (model of {m.size} nodes; checksum {checksum})"
  let out : String := match args with
    | d :: _ => if d.endsWith "/" then d else d ++ "/"
    | [] => "book/generated/"
  let j := Json.mkObj [("model", toJson m.size), ("perSize", toJson perSize), ("found", Json.str (found rs)),
    ("points", Json.arr (pts.map fun p => Json.mkObj [("asked", toJson p.asked), ("size", toJson p.size), ("ms", Json.str (fmt p.ms 4))])),
    ("orders", Json.arr (rs.toArray.map fun o => Json.mkObj [("order", Json.str o.name), ("slope", Json.str (fmt o.slope 3)),
      ("spread", Json.str (fmt o.spread 5)), ("reading", Json.str (reading o.slope)), ("ratios", toJson (o.ratios.map (fmt · 6)))]))]
  IO.FS.writeFile (out ++ name ++ ".json") (j.pretty ++ "\n")
  let rows := pts.toList.map fun p => s!"{p.size} & {fmt p.ms 3} \\\\"
  let slopes := rs.map fun o => s!"${o.name.replace "lg" "\\lg"}$ & {fmt o.spread 3} & {fmt o.slope} & {reading o.slope} \\\\"
  IO.FS.writeFile (out ++ name ++ ".tex") (
    s!"\\noindent Model: {m.size} nodes. Sizes: {pts[0]!.size} to {pts.back!.size} distinct subformulas, {perSize} formulas at each. Order found: ${(found rs).replace "lg" "\\lg"}$.\n" ++
    "\\begin{center}\\begin{tabular}{rr}\n$|f|$ & average finish (ms) \\\\ \\hline\n" ++ "\n".intercalate rows ++
    "\n\\end{tabular}\\qquad\\begin{tabular}{lrrl}\norder $g$ & spread & slope & the ratio \\\\ \\hline\n" ++ "\n".intercalate slopes ++
    "\n\\end{tabular}\\end{center}\n")
  for (chart, d) in [(name ++ "-scatter", scatter pts.toList), (name ++ "-test", ratioChart pts.toList rs)] do
    IO.FS.writeFile s!"{out}{chart}-light.svg" (d.svg .light)
    IO.FS.writeFile s!"{out}{chart}-dark.svg" (d.svg .dark)
  let bad := failures rs
  for b in bad do IO.eprintln s!"ctl-ratio: {b}"
  return if bad.isEmpty then 0 else 1
