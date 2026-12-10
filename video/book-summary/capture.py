"""Capture the answers the book summary shows beside the book's own figures, for real.

The book prints LeanFM's answers as they were when it was built; this capture asks LeanFM the same
questions again, served over stdio as a project's MCP configuration serves it, and keeps the answers
in data/capture.json:
- TicTacToe's first draft disproved (it may never end), and the fixed protocol's five requirements;
- Images: every request answered, and its faithful rules;
- PlaceOrder of examples/orders: the projection check, the properties LeanFM suggests, what the Shop
  can force (ATL), what the Shop knows, and a payment's answer once the Bank may crash;
- the requirements check over examples/orders, as make requirements-check runs it.
The protocol texts are the book's own listings (book/generated) and the example files they come from,
so a question here is the book's question. Usage: capture.py
"""
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, EXE, save, mcp, fail  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
REQCHECK = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-requirements-check")


def listing(name):
    """The body of one of the book's generated listings."""
    t = open(os.path.join(ROOT, "book", "generated", name + ".tex"), encoding="utf-8").read()
    m = re.search(r"\\begin\{lstlisting\}(?:\[[^\]]*\])?\n(.*?)\\end\{lstlisting\}", t, re.S)
    if not m:
        fail(f"book/generated/{name}.tex holds no listing")
    return m.group(1)


def read(rel):
    return open(os.path.join(ROOT, rel), encoding="utf-8").read()


def main():
    for need in (EXE, REQCHECK):
        if not os.access(need, os.X_OK):
            fail(f"{need} is not built; run make build and lake build leanfm-requirements-check")
    os.makedirs(DATA, exist_ok=True)
    draft, fixed, images = listing("ctl-tictactoe-draft"), listing("ctl-tictactoe"), listing("ctl-images")
    orders = read("examples/orders/Requirements.leanfm")
    ttt = [("Every game ends with a result", "(inevitably (on Result))"),
           ("O moves only after the game starts", "(precedes (on Joined) (on MoveO))"),
           ("O moves only when told it is its turn", "(precedes (on OTurn) (on MoveO))"),
           ("Every move by X is answered", "(stronglyImplies (on MoveX) (inevitably (or (on OTurn) (on Result))))"),
           ("A game can always still end", "(always (possibly stop))")]
    po = {"lean": orders, "protocolName": "PlaceOrder"}
    calls = [("ttt_draft", "session_ctl", {"lean": draft, "formula": "(inevitably (on Result))"})]
    calls += [(f"ttt_{k}", "session_ctl", {"lean": fixed, "formula": f}) for k, (_, f) in enumerate(ttt)]
    calls += [("images_answered", "session_ctl", {"lean": images,
               "formula": "(stronglyImplies (on GetImage) (inevitably (or (on Image) (on NotFound))))"}),
              ("images_rules", "session_ctl", {"lean": images, "faithful": "rules"}),
              ("po_check", "session_check", po),
              ("po_suggest", "session_ctl", po),
              ("po_can_never", "session_ctl", dict(po, formula="(can (Shop) (never (on Charge)))")),
              ("po_can_receipt", "session_ctl", dict(po, formula="(can (Shop) (eventually (on Receipt)))")),
              ("po_can_both", "session_ctl", dict(po, formula="(can (Shop Bank) (eventually (on Receipt)))")),
              ("po_knows", "session_ctl", dict(po, formula="(always (implies (on Charged) (knowsThat Shop (on Charged))))")),
              ("po_crash", "session_ctl", dict(po, formula="(always (implies (on Pay) (inevitably (or (on Receipt) (on PaymentDeclined)))))",
                                                allowing=["(crashed Bank)"]))]
    out = mcp(calls, "book-summary")
    ans = {}
    for key, _, _ in calls:
        b = out[key]["body"]
        ans[key] = {k: b[k] for k in ("verdict", "reading", "evidence", "notation", "report", "assumptions",
                                      "typestates", "lookahead", "rules", "suggestions", "properties", "issues",
                                      "projections", "strategy") if k in b}
    ans["ttt_says"] = [s for s, _ in ttt]
    req = subprocess.run([REQCHECK, "--files", "examples/orders/Requirements.leanfm", "examples/orders/Implementation.leanfm"],
                         cwd=ROOT, capture_output=True, text=True, timeout=900)
    if "entries in" not in req.stdout + req.stderr:
        fail(f"the requirements check gave no summary: {(req.stdout + req.stderr)[-300:]}")
    ans["reqcheck"] = {"command": "make requirements-check (its --files run over examples/orders)",
                       "lines": [l for l in (req.stderr + req.stdout).splitlines() if l.strip()]}
    save(os.path.join(DATA, "capture.json"), ans)
    print(f"capture: {len(calls)} answers and the requirements check saved in {DATA}/capture.json")


if __name__ == "__main__":
    main()
