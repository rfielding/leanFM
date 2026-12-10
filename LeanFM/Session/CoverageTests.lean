import LeanFM.Session.Coverage

/-! Tests of LeanFM.Session.Coverage (decision requirements-handled). -/

namespace LeanFM.Session.CoverageTests

open LeanFM.Session

-- a whole token: Load is not named by LoadDone
#guard !Coverage.named "(leadsTo (on LoadDone) (on X))" "Load"
#guard Coverage.named "(leadsTo (on Load) (on X))" "Load"
-- spacing does not matter
#guard Coverage.named "(leadsTo (on  Load )\n  (on X))" "Load" && Coverage.named "( on Load)" "Load"

def abc : String := "protocol P (S, T) {
  A from S to T;
  choice {
    B from T to S;
  } or {
    C from T to S;
  }
}

protocol Q (S, T) {
  D from S to T;
}

requirements {
  AThenC \"A can lead to C\" => P satisfies (leadsTo (on A) (on C));
  Q \"Q is followed\" => Q;
}"

-- P's B is possible and named by none; Q, named only as a whole, is left out
#guard (match Coverage.ofText abc with | .ok rows => rows | .error _ => []) == [{ name := "P", labels := ["A", "B", "C"], named := ["A", "C"], unnamed := ["B"] }]

-- LeanFM's own protocol: Close is possible and no requirement names it yet; TooLarge is named (TooLargeFails)
def own : List Coverage.Row :=
  match Coverage.ofText (include_str "../LLMGenerated/LeanFM.leanfm") with
  | .ok rows => rows
  | .error _ => []
#guard (own.find? (·.name == "LeanFMMcp")).any (fun r => r.unnamed.contains "Close" && r.named.contains "TooLarge")
#guard (own.find? (·.name == "McpCall")).any (·.unnamed.isEmpty)
-- the MCP grammar LeanFMMcp follows names Initialize, Checked and Bye, so none of them is a gap
#guard (own.find? (·.name == "LeanFMMcp")).any fun r => r.named.contains "Initialize" && r.named.contains "Bye" && !r.unnamed.contains "Checked"
-- an allowing entry names its labels as a formula entry does
#guard match Coverage.ofText "protocol P (A, B) { q: Ask from A to B; Answer from B to A cause q; }\nrequirements {\n  \"r\" => P satisfies (possibly (on Answer)) allowing (crashed B);\n}\n" with
  | .ok rows => rows.any fun r => r.name == "P" && r.named.contains "Answer"
  | .error _ => false

end LeanFM.Session.CoverageTests
