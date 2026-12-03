import Lean.Data.Json
/-! Charts as SVG (code organization: drawing is its own package): pie, stacked, gantt (one bar a row,
or lanes when bars name a row), xy, scatter, histogram and usl (points over a fitted curve), from a chart spec, in the light or dark
theme. Pure: reduce_run's charts and a simulated run's timeline (clause selfhost.session.load) are
both drawn here. -/

namespace LeanFM.Drawing.Chart

open Lean


def esc (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;"

/-- A number to two decimals, without trailing zeros: 28.57, 50, 0.5. -/
def fmt (x : Float) : String :=
  let r := Float.round (x * 100) / 100
  let s := toString r
  if s.contains '.' then
    let t := (s.toList.reverse.dropWhile (· == '0')).reverse
    String.ofList (if t.getLast? == some '.' then t.dropLast else t)
  else s

def pi : Float := 3.141592653589793

def palette : List String := ["#4e79a7", "#f28e2b", "#59a14f", "#e15759", "#76b7b2", "#edc948", "#b07aa1", "#9c755f"]

def getF (j : Json) (k : String) : Float :=
  match (j.getObjValD k).getObjValD "value" with
  | .num n => n.toFloat
  | _ => 0

/-- The idle stretches of intervals: the gaps longer than `over` between their merged union. -/
def idleGaps (ivs : List (Float × Float)) (over : Float) : List (Float × Float) := Id.run do
  let sorted := (ivs.toArray.qsort fun a b => a.1 < b.1).toList
  let mut out : List (Float × Float) := []
  let mut reach : Option Float := none
  for (a, b) in sorted do
    match reach with
    | some r =>
      if a - r > over then out := out ++ [(r, a)]
      reach := some (max r b)
    | none => reach := some b
  return out

/-- A time's x when the gaps are drawn `gapPx` wide and the rest of the span shares the width left. -/
def warpX (t0 t1 left width gapPx : Float) (gaps : List (Float × Float)) (t : Float) : Float :=
  let idle := gaps.foldl (fun a (g0, g1) => a + (g1 - g0)) 0
  let busy := t1 - t0 - idle
  let scale := if busy > 0 then (width - gapPx * gaps.length.toFloat) / busy else 0
  let (px, last) := gaps.foldl (fun (acc : Float × Float) (g0, g1) =>
    let (x, from_) := acc
    if t ≤ g0 then acc
    else if t < g1 then (x + (g0 - from_) * scale + gapPx * (t - g0) / (g1 - g0), t)
    else (x + (g0 - from_) * scale + gapPx, g1)) (0, t0)
  let px := if gaps.any (fun (g0, g1) => g0 < t && t < g1) then px else px + (t - last) * scale
  left + px

/-- An SVG of a chart spec, in the light or dark theme. -/
def svg (spec : Json) (dark : Bool) : String := Id.run do
  let fg := if dark then "#e8e8e8" else "#1a1a1a"
  let bg := if dark then "#111418" else "#ffffff"
  let axis := if dark then "#888" else "#666"
  let kind := (spec.getObjValAs? String "kind").toOption.getD ""
  let title := esc ((spec.getObjValAs? String "title").toOption.getD "")
  let data := ((spec.getObjValD "data").getArr?).toOption.getD #[]
  -- a gantt chart grows a row per bar, so every label stays readable
  -- a lane gantt (bars naming a row) draws every bar of a row on one line
  let laneRows := if kind == "gantt" && data.any (fun b => (b.getObjVal? "row").isOk) then
      (data.toList.filterMap fun b => (b.getObjValAs? String "row").toOption).eraseDups else []
  let w := 640.0; let h := if !laneRows.isEmpty then 100 + 30 * laneRows.length.toFloat
    else if kind == "gantt" then max 360 (90 + 18 * data.size.toFloat) else 360.0
  let mut out := s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"640\" height=\"{fmt h}\" viewBox=\"0 0 640 {fmt h}\" role=\"img\" aria-label=\"{title}\"><rect width=\"640\" height=\"{fmt h}\" fill=\"{bg}\"/><text x=\"20\" y=\"24\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"16\">{title}</text>"
  if kind == "pie" then
    let vals := data.map (getF · "value")
    let total := vals.foldl (· + ·) 0
    let cx := 180.0; let cy := 195.0; let r := 130.0
    let mut a := -pi / 2
    for i in [0:data.size] do
      let v := vals[i]!
      let col := palette[i % palette.length]!
      let lab := esc ((data[i]!.getObjValAs? String "label").toOption.getD "")
      let pct := if total > 0 then v / total * 100 else 0
      if total > 0 && v > 0 then
        let b := a + 2 * pi * v / total
        if v == total then
          out := out ++ s!"<circle cx=\"{fmt cx}\" cy=\"{fmt cy}\" r=\"{fmt r}\" fill=\"{col}\"/>"
        else
          let large := if b - a > pi then 1 else 0
          out := out ++ s!"<path d=\"M{fmt cx},{fmt cy} L{fmt (cx + r * Float.cos a)},{fmt (cy + r * Float.sin a)} A{fmt r},{fmt r} 0 {large} 1 {fmt (cx + r * Float.cos b)},{fmt (cy + r * Float.sin b)} Z\" fill=\"{col}\" stroke=\"{bg}\"/>"
        a := b
      let ly := 70.0 + 24.0 * i.toFloat
      out := out ++ s!"<rect x=\"350\" y=\"{fmt (ly - 12)}\" width=\"14\" height=\"14\" fill=\"{col}\"/><text x=\"372\" y=\"{fmt ly}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"13\">{lab}: {fmt v} ({fmt pct}%)</text>"
  else if kind == "stacked" then
    let series := ((spec.getObjValD "series").getArr?).toOption.getD #[]
    let ptsOf := fun (sr : Json) => (((sr.getObjValD "data").getArr?).toOption.getD #[]).map fun p => (getF p "x", getF p "y")
    let xs := ((series[0]?.map ptsOf).getD #[]).map (·.1)
    -- the running totals, one array per series: band i lies between totals i-1 and i
    let totals : Array (Array Float) := series.foldl (fun acc sr =>
      let ys := (ptsOf sr).map (·.2)
      let below := acc.back?.getD (xs.map fun _ => 0)
      acc.push ((Array.range xs.size).map fun i => below[i]! + ys[i]!)) #[]
    let x0 := xs.foldl min (xs[0]?.getD 0); let x1 := xs.foldl max (xs[0]?.getD 1)
    let y1 := ((totals.back?.getD #[]).foldl max 0)
    let sx := fun (x : Float) => 60 + (if x1 > x0 then (x - x0) / (x1 - x0) else 0.5) * (w - 230)
    let sy := fun (y : Float) => h - 40 - (if y1 > 0 then y / y1 else 0.5) * (h - 90)
    out := out ++ s!"<line x1=\"60\" y1=\"{fmt (h - 40)}\" x2=\"{fmt (w - 170)}\" y2=\"{fmt (h - 40)}\" stroke=\"{axis}\"/><line x1=\"60\" y1=\"50\" x2=\"60\" y2=\"{fmt (h - 40)}\" stroke=\"{axis}\"/>"
    out := out ++ s!"<text x=\"60\" y=\"{fmt (h - 20)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\">{fmt x0}</text><text x=\"{fmt (w - 170)}\" y=\"{fmt (h - 20)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{fmt x1}</text><text x=\"55\" y=\"55\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{fmt y1}</text><text x=\"55\" y=\"{fmt (h - 40)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">0</text>"
    let xu := esc ((spec.getObjValAs? String "xunit").toOption.getD "")
    let yu := esc ((spec.getObjValAs? String "yunit").toOption.getD "")
    out := out ++ s!"<text x=\"{fmt ((w - 110) / 2)}\" y=\"{fmt (h - 8)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"middle\">{xu}</text><text x=\"64\" y=\"44\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\">{yu}</text>"
    for i in [0:totals.size] do
      let top := (Array.range xs.size).toList.map fun k => s!"{fmt (sx xs[k]!)},{fmt (sy totals[i]![k]!)}"
      let below := if i == 0 then xs.toList.reverse.map (fun x => s!"{fmt (sx x)},{fmt (sy 0)}")
        else (Array.range xs.size).toList.reverse.map fun k => s!"{fmt (sx xs[k]!)},{fmt (sy totals[i - 1]![k]!)}"
      let col := palette[i % palette.length]!
      let name := esc ((series[i]!.getObjValAs? String "name").toOption.getD "")
      out := out ++ s!"<polygon points=\"{" ".intercalate (top ++ below)}\" fill=\"{col}\" fill-opacity=\"0.85\" stroke=\"{bg}\"/>"
      let ly := 70.0 + 22.0 * (totals.size - 1 - i).toFloat
      out := out ++ s!"<rect x=\"{fmt (w - 150)}\" y=\"{fmt (ly - 12)}\" width=\"14\" height=\"14\" fill=\"{col}\"/><text x=\"{fmt (w - 130)}\" y=\"{fmt ly}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"13\">{name}</text>"
  else if !laneRows.isEmpty then
    let readys := data.map fun b => if (b.getObjVal? "ready").isOk then getF b "ready" else getF b "start"
    let ends := data.map (getF · "end")
    let t0 := readys.foldl min (readys[0]?.getD 0); let t1 := ends.foldl max (ends[0]?.getD 1)
    let left := 110.0
    -- idle stretches longer than gapsOver drawn shortened, each with a break mark (selfhost.session.load)
    let over := (spec.getObjValD "gapsOver").getNum?.toOption.map (·.toFloat)
    let gaps := match over with
      | some o => idleGaps ((readys.zip ends).toList) o
      | none => []
    let sx := fun (t : Float) => if gaps.isEmpty then left + (if t1 > t0 then (t - t0) / (t1 - t0) else 0) * (w - left - 30)
      else warpX t0 t1 left (w - left - 30) 12 gaps t
    let groups := (data.toList.map fun b => (b.getObjValAs? String "group").toOption.getD "").eraseDups
    let yOf := fun (r : String) => 50 + 30 * ((laneRows.findIdx? (· == r)).getD 0).toFloat
    for r in laneRows do
      out := out ++ s!"<text x=\"{fmt (left - 8)}\" y=\"{fmt (yOf r + 15)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{esc r}</text><line x1=\"{fmt left}\" y1=\"{fmt (yOf r + 22)}\" x2=\"{fmt (w - 30)}\" y2=\"{fmt (yOf r + 22)}\" stroke=\"{axis}\" stroke-opacity=\"0.4\"/>"
    out := out ++ s!"<line x1=\"{fmt left}\" y1=\"{fmt (h - 40)}\" x2=\"{fmt (w - 30)}\" y2=\"{fmt (h - 40)}\" stroke=\"{axis}\"/>"
    out := out ++ s!"<text x=\"{fmt left}\" y=\"{fmt (h - 22)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\">{fmt t0}</text><text x=\"{fmt (w - 30)}\" y=\"{fmt (h - 22)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{fmt t1}</text>"
    for (g0, g1) in gaps do
      -- a break on the axis where an idle stretch was shortened
      let x := (sx g0 + sx g1) / 2
      out := out ++ s!"<path class=\"gapbreak\" d=\"M{fmt (x - 4)},{fmt (h - 34)} L{fmt (x + 1)},{fmt (h - 46)} M{fmt (x - 1)},{fmt (h - 34)} L{fmt (x + 4)},{fmt (h - 46)}\" stroke=\"{fg}\" stroke-width=\"1.5\" fill=\"none\"/>"
    let u := esc ((spec.getObjValAs? String "unit").toOption.getD "")
    out := out ++ s!"<text x=\"{fmt ((left + w - 30) / 2)}\" y=\"{fmt (h - 8)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"middle\">{u}</text>"
    for i in [0:data.size] do
      let b := data[i]!
      let y := yOf ((b.getObjValAs? String "row").toOption.getD "")
      let g := (b.getObjValAs? String "group").toOption.getD ""
      let col := palette[((groups.findIdx? (· == g)).getD 0) % palette.length]!
      let x := sx (getF b "start")
      let rx := sx readys[i]!
      if rx < x then
        out := out ++ s!"<line x1=\"{fmt rx}\" y1=\"{fmt (y + 11)}\" x2=\"{fmt x}\" y2=\"{fmt (y + 11)}\" stroke=\"{col}\" stroke-width=\"1\"/>"
      let lab := esc ((b.getObjValAs? String "label").toOption.getD "")
      out := out ++ s!"<rect x=\"{fmt x}\" y=\"{fmt (y + 4)}\" width=\"{fmt (max 2 (sx ends[i]! - x))}\" height=\"14\" fill=\"{col}\"><title>{esc g} {lab}</title></rect>"
  else if kind == "gantt" then
    let starts := data.map (getF · "start"); let ends := data.map (getF · "end")
    let t0 := starts.foldl min (starts[0]?.getD 0); let t1 := ends.foldl max (ends[0]?.getD 1)
    let n := data.size
    let rowH := if n == 0 then 20 else min 22 ((h - 90) / n.toFloat)
    let left := 190.0
    let sx := fun (t : Float) => left + (if t1 > t0 then (t - t0) / (t1 - t0) else 0) * (w - left - 30)
    let groups := (data.toList.map fun b => (b.getObjValAs? String "group").toOption.getD "").eraseDups
    out := out ++ s!"<line x1=\"{fmt left}\" y1=\"{fmt (h - 40)}\" x2=\"{fmt (w - 30)}\" y2=\"{fmt (h - 40)}\" stroke=\"{axis}\"/>"
    out := out ++ s!"<text x=\"{fmt left}\" y=\"{fmt (h - 22)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\">{fmt t0}</text><text x=\"{fmt (w - 30)}\" y=\"{fmt (h - 22)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{fmt t1}</text>"
    let u := esc ((spec.getObjValAs? String "unit").toOption.getD "")
    out := out ++ s!"<text x=\"{fmt ((left + w - 30) / 2)}\" y=\"{fmt (h - 8)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"middle\">{u}</text>"
    let mut prev := ""
    for i in [0:n] do
      let b := data[i]!
      let g := (b.getObjValAs? String "group").toOption.getD ""
      let lab := esc ((b.getObjValAs? String "label").toOption.getD "")
      let gi := (groups.findIdx? (· == g)).getD 0
      let col := palette[gi % palette.length]!
      let y := 45 + rowH * i.toFloat
      let x := sx starts[i]!
      let bw := max 2 (sx ends[i]! - x)
      let name := if g != prev then s!"{esc g}: {lab}" else lab
      prev := g
      out := out ++ s!"<text x=\"{fmt (left - 6)}\" y=\"{fmt (y + rowH * 0.7)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"{fmt (min 12 (rowH * 0.75))}\" text-anchor=\"end\">{name}</text><rect x=\"{fmt x}\" y=\"{fmt (y + 2)}\" width=\"{fmt bw}\" height=\"{fmt (max 1 (rowH - 4))}\" fill=\"{col}\"/>"
  else
    -- xy, scatter and histogram share axes
    let pts : Array (Float × Float × Float) := if kind == "xy" || kind == "scatter" || kind == "usl" then data.map fun p => (getF p "x", getF p "x", getF p "y")
      else data.map fun p => (getF p "from", getF p "to", ((p.getObjValD "count").getNat?.toOption.getD 0).toFloat)
    -- a usl chart's fitted curve shares the axes with its measured points
    let curve : Array (Float × Float × Float) := if kind == "usl" then
        ((spec.getObjValD "curve").getArr?.toOption.getD #[]).map fun p => (getF p "x", getF p "x", getF p "y")
      else #[]
    let pts := pts ++ curve
    let col (f : Float × Float × Float → Float) (pick : Float → Float → Float) (dflt : Float) : Float :=
      match pts.toList.map f with
      | [] => dflt
      | v :: vs => vs.foldl pick v
    let x0 := col (·.1) min 0
    let x1 := col (·.2.1) max 1
    -- a chart asking for it starts its y axis at zero, so small differences are not magnified
    let y0 := if kind == "histogram" || spec.getObjValD "yFromZero" == Json.bool true then 0 else col (·.2.2) min 0
    let y1 := col (·.2.2) max 1
    let sx := fun (x : Float) => 60 + (if x1 > x0 then (x - x0) / (x1 - x0) else 0.5) * (w - 90)
    let sy := fun (y : Float) => h - 40 - (if y1 > y0 then (y - y0) / (y1 - y0) else 0.5) * (h - 90)
    out := out ++ s!"<line x1=\"60\" y1=\"{fmt (h - 40)}\" x2=\"{fmt (w - 30)}\" y2=\"{fmt (h - 40)}\" stroke=\"{axis}\"/><line x1=\"60\" y1=\"50\" x2=\"60\" y2=\"{fmt (h - 40)}\" stroke=\"{axis}\"/>"
    out := out ++ s!"<text x=\"60\" y=\"{fmt (h - 20)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\">{fmt x0}</text><text x=\"{fmt (w - 30)}\" y=\"{fmt (h - 20)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{fmt x1}</text>"
    out := out ++ s!"<text x=\"55\" y=\"{fmt (h - 40)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{fmt y0}</text><text x=\"55\" y=\"55\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"end\">{fmt y1}</text>"
    let xu := esc ((spec.getObjValAs? String (if kind == "histogram" then "unit" else "xunit")).toOption.getD "")
    let yu := if kind == "histogram" then "count" else esc ((spec.getObjValAs? String "yunit").toOption.getD "")
    out := out ++ s!"<text x=\"{fmt ((w + 30) / 2)}\" y=\"{fmt (h - 8)}\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"middle\">{xu}</text><text x=\"64\" y=\"44\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\">{yu}</text>"
    if kind == "usl" then
      let line := " ".intercalate (curve.toList.map fun (x, _, y) => s!"{fmt (sx x)},{fmt (sy y)}")
      out := out ++ s!"<polyline points=\"{line}\" fill=\"none\" stroke=\"{palette[1]!}\" stroke-width=\"2\"/>"
      for (x, _, y) in pts.extract 0 data.size do
        out := out ++ s!"<circle cx=\"{fmt (sx x)}\" cy=\"{fmt (sy y)}\" r=\"4\" fill=\"{palette[0]!}\" fill-opacity=\"0.8\"/>"
      match (spec.getObjValD "peak").getNat? with
      | .ok k =>
        let px := sx k.toFloat
        out := out ++ s!"<line x1=\"{fmt px}\" y1=\"50\" x2=\"{fmt px}\" y2=\"{fmt (h - 40)}\" stroke=\"{axis}\" stroke-dasharray=\"4 4\"/><text x=\"{fmt (px + 4)}\" y=\"64\" fill=\"{fg}\" font-family=\"sans-serif\" font-size=\"12\">peak {k}{if spec.getObjValD "peakBeyondData" == Json.bool true then " (beyond the data)" else ""}</text>"
      | .error _ => pure ()
    else if kind == "scatter" then
      for (x, _, y) in pts do
        out := out ++ s!"<circle cx=\"{fmt (sx x)}\" cy=\"{fmt (sy y)}\" r=\"4\" fill=\"{palette[0]!}\" fill-opacity=\"0.8\"/>"
    else if kind == "xy" then
      let line := " ".intercalate (pts.toList.map fun (x, _, y) => s!"{fmt (sx x)},{fmt (sy y)}")
      out := out ++ s!"<polyline points=\"{line}\" fill=\"none\" stroke=\"{palette[0]!}\" stroke-width=\"2\"/>"
    else
      for (a, b, c) in pts do
        out := out ++ s!"<rect x=\"{fmt (sx a)}\" y=\"{fmt (sy c)}\" width=\"{fmt (max 1 (sx b - sx a - 1))}\" height=\"{fmt (sy 0 - sy c)}\" fill=\"{palette[0]!}\"/>"
  return out ++ "</svg>"

end LeanFM.Drawing.Chart
