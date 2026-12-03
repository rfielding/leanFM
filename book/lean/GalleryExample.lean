import LeanFMBook.BookListing
import LeanFM.Reduce
import LeanFM.SessionTools
import LeanFM.SessionTools.ProtocolView
import Lean.Data.Json

/-! Generates the book's gallery (clause selfhost.book.gallery): every kind of picture LeanFM draws,
from LeanFM's own specification (LeanFM/LLMGenerated/LeanFM.leanfm) and a recorded run of LeanFM's
own MCP conversation (book/examples/leanfm-mcp-run.jsonl), each with its source and the MCP call
that draws it. Everything drawn is what the tools answer. Run from the LeanFM root:
`lake env lean --run GalleryExample.lean`. -/

namespace GalleryExample
open Lean LeanFM

def out (name text : String) : IO Unit := IO.FS.writeFile s!"book/generated/{name}" text

def tool (name : String) (r : Except String Json) : IO Json :=
  match r with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"{name}: {e}"

def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

def listing (body : String) : String :=
  LeanFMBook.BookListing.listingWith ",basicstyle=\\ttfamily\\footnotesize,breaklines=true" body.trimAscii.toString

/-- The MCP call that draws a picture, as a client sends it. -/
def call (toolName : String) (args : Json) : String :=
  listing s!"tools/call {toolName}\n{args.compress}"

def esc (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;"

def num (j : Json) : Float := match j with
  | .num n => n.toFloat
  | _ => 0

/-- session_explore's state machine, drawn from the layout it answers: each state a box where the
server placed it, each transition along the route the server gave. -/
def machineSvg (layout : Json) (dark : Bool) : String := Id.run do
  let (ink, fill, bg) := if dark then ("#e8e8eb", "#22242a", "#121214") else ("#141416", "#f7f7f9", "#ffffff")
  let w := num (layout.getObjValD "width"); let h := num (layout.getObjValD "height")
  let nodes := ((layout.getObjValD "nodes").getArr?).toOption.getD #[]
  let edges := ((layout.getObjValD "edges").getArr?).toOption.getD #[]
  let mut s := s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{w}\" height=\"{h}\" viewBox=\"0 0 {w} {h}\">" ++
    s!"<defs><marker id=\"a\" viewBox=\"0 0 10 10\" refX=\"10\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path d=\"M0,0 L10,5 L0,10 z\" fill=\"{ink}\"/></marker></defs>" ++
    s!"<rect width=\"{w}\" height=\"{h}\" fill=\"{bg}\"/>"
  for e in edges do
    let pts := ((e.getObjValD "points").getArr?).toOption.getD #[]
    let ps := pts.toList.map fun p => match p with
      | .arr #[x, y] => s!"{num x},{num y}"
      | _ => ""
    s := s ++ s!"<polyline points=\"{" ".intercalate ps}\" fill=\"none\" stroke=\"{ink}\" stroke-width=\"1.2\" marker-end=\"url(#a)\"/>"
  for n in nodes do
    let (x, y, bw, bh) := (num (n.getObjValD "x"), num (n.getObjValD "y"), num (n.getObjValD "w"), num (n.getObjValD "h"))
    let ends := n.getObjValD "ends" == Json.bool true
    -- a box's x and y are its centre, as the view reads them
    s := s ++ s!"<rect x=\"{x - bw / 2}\" y=\"{y - bh / 2}\" width=\"{bw}\" height=\"{bh}\" rx=\"6\" fill=\"{fill}\" stroke=\"{ink}\" stroke-width=\"{if ends then 2.6 else 1.2}\"/>" ++
      s!"<text x=\"{x}\" y=\"{y + 4}\" fill=\"{ink}\" font-family=\"sans-serif\" font-size=\"11\" text-anchor=\"middle\">{esc (str n "label")}</text>"
  return s ++ "</svg>"

def main : IO Unit := do
  let file := "LeanFM/LLMGenerated/LeanFM.leanfm"
  let text ← IO.FS.readFile file
  let start := ((text.splitOn "protocol ServerStart").getD 1 "").splitOn "\n}"
  let serverStart := "protocol ServerStart" ++ start.headD "" ++ "\n}"
  out "gallery-protocol.tex" (listing ("-- from " ++ file ++ "\n" ++ serverStart))
  -- one file, two pictures: the interaction diagram and each role's state machine
  out "gallery-diagram-call.tex" (call "session_diagram" (Json.mkObj [("lean", Json.str "protocol ServerStart ..."), ("theme", Json.str "light")]))
  out "gallery-machine-call.tex" (call "session_explore" (Json.mkObj [("lean", Json.str "protocol ServerStart ..."), ("states", Json.str "Server")]))
  out "gallery-mdp-call.tex" (call "session_mdp" (Json.mkObj [("lean", Json.str "protocol ServerStart ..."), ("theme", Json.str "light")]))
  for theme in ["light", "dark"] do
    let lean := Json.mkObj [("lean", Json.str serverStart), ("theme", Json.str theme)]
    let d ← tool "session_diagram" (SessionTools.diagram lean)
    out s!"gallery-diagram-{theme}.svg" (str d "svg")
    let m ← tool "session_explore" (SessionTools.explore (Json.mkObj [("lean", Json.str serverStart), ("states", Json.str "Server")]))
    out s!"gallery-machine-{theme}.svg" (machineSvg (m.getObjValD "layout") (theme == "dark"))
    let p ← tool "session_mdp" (SessionTools.mdp lean)
    out s!"gallery-mdp-{theme}.svg" (str p "svg")
  -- every chart reduce_run draws, over LeanFM's own recorded MCP conversation
  let program ← IO.FS.readFile "book/examples/gallery.reduce"
  let lines := (← IO.FS.readFile "book/examples/leanfm-mcp-run.jsonl").splitOn "\n" |>.filter (!·.trimAscii.isEmpty)
  let events ← lines.mapM fun l => IO.ofExcept (Json.parse l)
  out "gallery-program.tex" (listing ("; from book/examples/gallery.reduce\n" ++ program))
  out "gallery-reduce-call.tex" (call "reduce_run" (Json.mkObj [("program", Json.str "(define t0 ...) ..."),
    ("events", Json.str s!"[{events.length} event lines of book/examples/leanfm-mcp-run.jsonl]"), ("theme", Json.str "light")]))
  let mut kinds : List String := []
  for theme in ["light", "dark"] do
    let a ← tool "reduce_run" (LeanFM.Reduce.check (Json.mkObj [("program", Json.str program),
      ("events", Json.arr events.toArray), ("theme", Json.str theme)]))
    for o in ((a.getObjValD "outputs").getArr?.toOption.getD #[]) do
      let kind := ((o.getObjValD "value").getObjValAs? String "kind").toOption.getD ""
      if let .ok svg := o.getObjValAs? String "svg" then
        out s!"gallery-{kind}-{theme}.svg" svg
        if theme == "light" then kinds := kinds ++ [kind]
  if kinds != ["pie", "xy", "histogram", "scatter", "stacked", "gantt"] then
    throw <| IO.userError s!"the gallery program drew {kinds}, not every chart kind"
  -- throughput by load (selfhost.mcp.logic.usl): LeanFM's own server, recorded by make load-run
  let uslProgram ← IO.FS.readFile "book/examples/usl.reduce"
  let loadLog ← IO.FS.readFile "book/examples/leanfm-load-run.jsonl"
  let loadLines := (loadLog.splitOn "\n").filter (!·.trimAscii.isEmpty)
  out "gallery-usl-program.tex" (listing ("; from book/examples/usl.reduce\n" ++ uslProgram))
  out "gallery-usl-call.tex" (call "reduce_run" (Json.mkObj [("program", Json.str "(define answers ...) ..."),
    ("log", Json.str s!"[{loadLines.length} event lines of book/examples/leanfm-load-run.jsonl]"), ("theme", Json.str "light")]))
  for theme in ["light", "dark"] do
    let a ← tool "reduce_run" (LeanFM.Reduce.check (Json.mkObj [("program", Json.str uslProgram),
      ("log", Json.str loadLog), ("theme", Json.str theme)]))
    let outs := (a.getObjValD "outputs").getArr?.toOption.getD #[]
    let chart := outs.toList.find? fun o => (o.getObjValD "value").getObjValD "kind" == Json.str "usl"
    let some c := chart | throw <| IO.userError "the usl program drew no usl chart"
    out s!"gallery-usl-{theme}.svg" (str c "svg")
    if theme == "light" then
      let v := c.getObjValD "value"
      let dec (k : String) (digits : Nat) : String :=
        let f := num ((v.getObjValD k).getObjValD "value")
        let n := ((f * (10 : Float) ^ digits.toFloat).round).toUInt64.toNat
        let ds := (toString n).toList
        let ds := List.replicate (digits + 1 - min ds.length (digits + 1)) '0' ++ ds
        let (whole, frac) := ds.splitAt (ds.length - digits)
        let frac := (frac.reverse.dropWhile (· == '0')).reverse
        String.ofList whole ++ (if frac.isEmpty then "" else "." ++ String.ofList frac)
      let peak := match (v.getObjValD "peak").getNat? with | .ok k => toString k | .error _ => "none"
      let loads := ((v.getObjValD "data").getArr?.toOption.getD #[]).map fun p => num ((p.getObjValD "x").getObjValD "value")
      let top := loads.foldl max 0
      out "gallery-usl-fit.tex" s!"% Written by book/lean/GalleryExample.lean from reduce_run over book/examples/leanfm-load-run.jsonl; do not edit.\n\\(\\lambda = {dec "lambda" 1}\\) calls per second, \\(\\sigma = {dec "sigma" 5}\\), \\(\\kappa = {dec "kappa" 5}\\), peak at {peak} calls at once; the most calls the server had open at once was {top.toUInt64}\n"
  -- a simulated run's timeline (selfhost.session.load): LeanFM's own conversation, a row per role
  let tlArgs (theme : String) : Json := Json.mkObj [("lean", Json.str text), ("protocolName", Json.str "LeanFMMcp"),
    ("source", Json.str "simulated"), ("rate", toJson (7 : Nat)), ("outline", Json.bool false), ("theme", Json.str theme),
    ("service", Json.mkObj [("ReadFile", Json.str "41 ms"), ("ReadRoot", Json.str "95 ms"), ("ReadPage", Json.str "95 ms"), ("ReadLog", Json.str "41 ms")])]
  out "gallery-timeline-call.tex" (call "protocol_view" ((tlArgs "light").setObjVal! "lean" (Json.str "protocol LeanFMMcp ...")))
  for theme in ["light", "dark"] do
    let v ← tool "protocol_view" (SessionTools.protocolView (tlArgs theme))
    let svg := str ((((v.getObjValD "drawing").getObjValD "run").getObjValD "load").getObjValD "timeline") "svg"
    if !svg.startsWith "<svg" then throw <| IO.userError "protocol_view drew no timeline"
    out s!"gallery-timeline-{theme}.svg" svg
    let curve := str ((((v.getObjValD "drawing").getObjValD "run").getObjValD "load").getObjValD "curve") "svg"
    if !curve.startsWith "<svg" then throw <| IO.userError "protocol_view drew no load curve"
    out s!"gallery-curve-{theme}.svg" curve
  IO.println s!"wrote book/generated/gallery-*: diagram, state machine, decision diagram, {kinds.length} charts, a scalability fit, a run's timeline and its load curve"

end GalleryExample

def main : IO Unit := GalleryExample.main
