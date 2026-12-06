import LeanFM.SessionTools
import LeanFM.SessionTools.ProtocolView

/-! Tests for selfhost.mcp.protocol-view.crash (decision protocol-view-crash): the protocol view draws
the crash model, with each role allowed to crash marked where it may crash, the roles drawn down with
their sends not sent and the messages to them lost, and a crash the assumption rules out muted. -/
namespace LeanFM.Session.CrashViewTests
open Lean LeanFM LeanFM.SessionTools

def has (s part : String) : Bool := (s.splitOn part).length > 1
def count (s part : String) : Nat := (s.splitOn part).length - 1
def supervised := include_str "../../examples/sessions/Supervised.leanfm"
def draw (text : String) (extra : List (String × Json) := []) : Except String Json :=
  explore (Json.mkObj ([("lean", Json.str text), ("node", toJson (0 : Nat))] ++ extra))
def svgOf (r : Except String Json) : String := match r with
  | .ok j => (j.getObjValAs? String "svg").toOption.getD "" | .error e => e
def crashOf (r : Except String Json) : Json := match r with | .ok j => j.getObjValD "crash" | .error _ => Json.null
def err (r : Except String Json) : String := match r with | .ok _ => "" | .error e => e
def strs (j : Json) (k : String) : List String := (j.getObjValAs? (List String) k).toOption.getD []

-- with no allowing, the requirement list's allows entry is drawn: both supervisors may crash
#guard (crashOf (draw supervised)).getObjValD "from" == Json.str "the requirement list's allows entries"
#guard strs (crashOf (draw supervised)) "allowing" == ["(crashed SupA)", "(crashed SupB)"]
#guard count (svgOf (draw supervised)) ">may crash<" == 2
-- the sets of roles that may be down: both together is excluded by the assumption
#guard match (crashOf (draw supervised)).getObjValD "downSets" with
  | .arr xs => xs.toList.map (fun x => ((x.getObjValAs? (List String) "down").toOption.getD [], x.getObjValD "allowed")) ==
      [([], Json.bool true), (["SupB"], Json.bool true), (["SupA"], Json.bool true), (["SupA", "SupB"], Json.bool false)]
  | _ => false
-- a crash mark (two strokes) at each supervisor's end of every step it takes part in: 4 in each of
-- the Web and Db loops (SupA only), 6 in each watch loop (both ends of the three messages, one per
-- local step), so 20 marks; none on Web or Db, which may not crash here
#guard count (svgOf (draw supervised)) "class=\"crash\"" == 40
-- the legend names the drops, the assumption and the roles drawn down
#guard has (svgOf (draw supervised)) "SupA may crash and SupB may crash"
#guard has (svgOf (draw supervised)) "drawn with no role down"

-- SupA down: its lifeline in the crash colour, its sends not sent, messages to it lost, and SupB's
-- crash excluded, since the assumption keeps one supervisor up
def aDown := draw supervised [("down", Json.arr #["SupA"])]
#guard has (svgOf aDown) "class=\"lifeline down\""
#guard has (svgOf aDown) "AAlive (not sent)" && has (svgOf aDown) "class=\"msg notsent\""
-- a message not sent is muted and dashed, its head muted too, so it does not read as one that happens
#guard has (svgOf aDown) "url(#headMuted)" && !has (svgOf (draw supervised)) "url(#headMuted)"
#guard has (svgOf aDown) "lost StopA" && has (svgOf aDown) "class=\"msg lost\""
#guard has (svgOf aDown) "lost WebAlive" && has (svgOf aDown) "StopWeb (not sent)"
#guard strs (crashOf aDown) "excluded" == ["SupB"] && has (svgOf aDown) "crash excluded"
#guard has (svgOf aDown) "drawn with SupA down"
-- SupA's local steps are drawn muted, never a crash mark on a role already down
#guard has (svgOf aDown) "class=\"act notsent\""
#guard !has (svgOf aDown) ">may crash<" || count (svgOf aDown) ">may crash<" == 0

-- an allowing given replaces the list's: only Web may crash, so only Web is marked
def webOnly := draw supervised [("allowing", Json.arr #["(crashed Web)"])]
#guard count (svgOf webOnly) ">may crash<" == 1 && (crashOf webOnly).getObjValD "from" == Json.str "allowing"
#guard has (svgOf (draw supervised [("allowing", Json.arr #["(crashed Web)"]), ("down", Json.arr #["Web"])])) "WebAlive (not sent)"
-- allowing [] draws the protocol without crashes
#guard crashOf (draw supervised [("allowing", Json.arr #[])]) == Json.null
#guard !has (svgOf (draw supervised [("allowing", Json.arr #[])])) "crash"

-- negative: a down set the assumption excludes is refused, naming the assumption
#guard has (err (draw supervised [("down", Json.arr #["SupA", "SupB"])])) "the assumption (on every path, never (SupA is down and SupB is down)) excludes it"
-- negative: down naming a role not allowed to crash, or given with no drops, is refused
#guard has (err (draw supervised [("down", Json.arr #["Web"])])) "Web is not allowed to crash; write allowing (crashed Web)"
#guard has (err (draw supervised [("allowing", Json.arr #[]), ("down", Json.arr #["SupA"])])) "no role is allowed to crash"
-- negative: an undeclared role and an assumption that is not over down atoms are refused
#guard has (err (draw supervised [("allowing", Json.arr #["(crashed Cache)"])])) "Cache is not a role of Supervised"
#guard has (err (draw supervised [("allowing", Json.arr #["(crashed SupA)"]), ("assuming", "(possibly (down SupA))")])) "an always or a never"
#guard has (err (draw supervised [("allowing", Json.arr #["(crashed SupA)"]), ("assuming", "(never (down SupB))")])) "(down SupB) names a role the entry does not let crash"

-- negative: no crash mark after a role's last step: B answers once, then A and C go on
def finishes := "protocol F (A, B, C) {\n  Ask from A to B;\n  Ans from B to A;\n  Go from A to C;\n  Done from C to A;\n}\n"
def fB := svgOf (draw finishes [("allowing", Json.arr #["(crashed B)"])])
-- two marks (Ask and Ans), each two strokes, and none beside Go or Done
#guard count fB "class=\"crash\"" == 4
-- negative: more than six roles allowed to crash is refused
def seven := "protocol S (A, B, C, D, E, F, G) {\n  M1 from A to B;\n  M2 from C to D;\n  M3 from E to F;\n  M4 from G to A;\n}\n"
#guard has (err (draw seven [("allowing", Json.arr (#["A", "B", "C", "D", "E", "F", "G"].map fun r => Json.str s!"(crashed {r})"))])) "at most 6 are drawn"
-- without drops the drawing is the plain protocol's, unchanged
#guard svgOf (draw finishes) == svgOf (draw finishes [("allowing", Json.arr #[])])

-- the text's requirement marks (selfhost.mcp.protocol-view.requirement-marks): each checked row on the
-- line its sentence starts, a satisfies entry naming the list's assumptions for its protocol
def row (id kind name standing : String) : Json :=
  Json.mkObj [("id", Json.str id), ("kind", Json.str kind), ("name", Json.str name), ("standing", Json.str standing),
    ("verdict", Json.str standing), ("reading", Json.str s!"{id} reads")]
def marksOf (text : String) (rows : Array Json) : List Json :=
  ((requirementMarks text rows).getObjValD "marks").getArr?.toOption.getD #[] |>.toList
def supRows := #[row "One supervisor is always up" "allows" "Supervised" "assumed", row "SupB restarts SupA" "formula" "Supervised" "proved"]
#guard (marksOf supervised supRows).map (fun m => (m.getObjValD "line", m.getObjValD "standing", m.getObjValD "under")) ==
  [(toJson (62 : Nat), Json.str "assumed", Json.arr #[]), (toJson (64 : Nat), Json.str "proved", Json.arr #[Json.str "One supervisor is always up"])]
#guard has ((requirementMarks supervised supRows).getObjValD "reading").compress "1 checked under an assumption of the list"
-- negative: an entry of another protocol is not under this one's assumption
#guard (marksOf (supervised.replace "\"SupB restarts SupA\" => Supervised" "\"SupB restarts SupA\" => Other")
    #[row "One supervisor is always up" "allows" "Supervised" "assumed", row "SupB restarts SupA" "formula" "Other" "proved"]).map (·.getObjValD "under")
  == [Json.arr #[], Json.arr #[]]
-- negative: a row whose sentence starts no line (another file's, or an implicit row) gets no mark,
-- and a sentence quoted elsewhere on a line is not its line
#guard marksOf supervised #[row "Not in this file" "formula" "Supervised" "proved"] == []
#guard marksOf "x \"Ask\" => P satisfies stop;\n" #[row "Ask" "formula" "P" "proved"] == []

end LeanFM.Session.CrashViewTests
