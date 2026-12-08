import LeanFM.SessionTools.ProtocolView
import LeanFM.Session.HandlerCtlTests

/-! The handler machine's properties drawn for the protocol view
(selfhost.mcp.protocol-view.handler-properties, decision protocol-view-handler-properties). -/

namespace LeanFM.Session.MachinePropertiesTests
open Lean LeanFM LeanFM.SessionTools LeanFM.Session LeanFM.Session.HandlerCtlTests

def report : Json := machinesJson [MachineView.of "C.on" "the counter" "nothing" g (fun _ => "") [propAlways, propInev, propNoReset]]
def drawn : Json := machineDrawing ((((report.getObjValD "machines").getArr?).toOption.getD #[])[0]!) Json.null DiagramTheme.dark 400
def props : Array Json := ((drawn.getObjValD "properties").getArr?).toOption.getD #[]
def svgOf (i : Nat) : String := ((props[i]!).getObjValAs? String "svg").toOption.getD ""
def readingOf (i : Nat) : String := ((props[i]!).getObjValAs? String "reading").toOption.getD ""

-- one marked drawing per property, each mark written in words
#guard props.size == 3
#guard (svgOf 0).contains "start · holds" && (svgOf 0).contains "Inc · holds" && (svgOf 0).contains "Reset · holds"
#guard (svgOf 1).contains "start · fails" && (svgOf 1).contains "Inc · 1 of 4" && (svgOf 1).contains "Reset · fails"
#guard (svgOf 2).contains "Reset · not reached" && (svgOf 2).contains "Inc · holds"
#guard readingOf 0 == "3 can always come again: holds at 3 of 3 nodes" && readingOf 1 == "3 inevitably comes: holds at 0 of 3 nodes"
-- the marks are lines as well as colour: a heavy border where it holds, dashes where it fails
#guard (svgOf 0).contains "stroke-width=\"3\"" && (svgOf 1).contains "stroke-dasharray=\"5 4\""
-- every drawing, the plain one included, has the same layout: the start box at the same place
def startRect (svg : String) : String := ((svg.splitOn "<rect x=\"").getD 2 "").takeWhile (· != '"') |>.toString
#guard startRect (svgOf 0) == startRect (svgOf 1) && startRect (svgOf 1) == startRect ((drawn.getObjValAs? String "svg").toOption.getD "")
-- negative: a machine with no properties draws none and is laid out by its names alone
def bare : Json := machineDrawing ((MachineView.of "C.on" "the counter" "nothing" g (fun _ => "") []).toJson) Json.null DiagramTheme.dark 400
#guard ((bare.getObjValD "properties").getArr?).toOption.map (·.size) == some 0

end LeanFM.Session.MachinePropertiesTests
