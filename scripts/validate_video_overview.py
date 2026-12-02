#!/usr/bin/env python3
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
data = json.loads((root / "video/overview.json").read_text())
ctl = (root / "LeanFM/CTL.lean").read_text()
requirements = (root / "LeanFM/LLMGenerated/Requirements.lean").read_text()
narration = json.loads((root / "video/narration.json").read_text())

expected = ["EF p", "AF p", "EG p", "AG p"]
assert [item["symbol"] for item in data["formulas"]] == expected
assert [item["quantified"][0] for item in data["formulas"]] == ["∃", "∀", "∃", "∀"]
assert all("π" in item["quantified"] and "i" in item["quantified"] for item in data["formulas"])
assert data["dualities"] == ["AG p ⇔ ¬ EF ¬p", "AF p ⇔ ¬ EG ¬p"]
assert [scene["id"] for scene in narration] == [
    "thesis", "alphabet", "grammar", "transition_system", "ctl_coordinates",
    "requirements", "duality", "diffie_hellman", "modal_reading", "conclusion"
]
# the four words the video names are definitions over the checker's six constructors, and the
# dualities it states are their definitions: AG p is not EF not p, EG p is not AF not p (so AF p is
# not EG not p); CTLTests checks them beside the exhaustive comparison with the earlier checker
# (selfhost.mcp.logic.checker)
for word in ["def ef ", "def af ", "def eg ", "def ag "]:
    assert word in ctl, word
assert "def ag {S : Type} (p : CTL S) : CTL S := .neg (ef (.neg p))" in ctl
assert "def eg {S : Type} (p : CTL S) : CTL S := .neg (af (.neg p))" in ctl
tests = (root / "LeanFM/CTLTests.lean").read_text()
assert "CTL.holds weakBranches .start (CTL.neg (CTL.ef (CTL.neg weakP)))" in tests
assert "CTL.holds weakBranches .start (CTL.neg (CTL.eg (CTL.neg weakQ)))" in tests
assert "example : disagreements = 0" in tests
assert 'id := "book.overview_video"' in requirements
assert data["id"] == "book.overview_video"
print("ok: video overview provenance and CTL vocabulary match the checked sources")
