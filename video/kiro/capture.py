"""Capture the Kiro video's material, for real (clause selfhost.video.kiro).

Serves LeanFM over stdio as a project's own MCP configuration does and saves each tool's real answer to
data/capture.json and each drawing, in the dark theme, to data/*.png: kiro_check on the planted shop
example; kiro_diagram of its criteria on the protocol, of criterion 2.1's counterexample and of its
trace; kiro_check on the stock example as a game with the Shop as the system; kiro_diagram of the
Shop's fix for 1.1 struck through and of the game's trace with its cores badged; kiro_check on
LeanFM's own Kiro spec over McpCall, plain and as a game with the Server as the system; project_init
for Kiro, its script run in a temporary root (keeping the steering and MCP configuration it wrote) and
the new project's make check; and the ratio test, measured during the capture. Usage: capture.py
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import need_built, mcp, drawings, fresh_project, ratio  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
SHOP = {"dir": "examples/kiro-shop/.kiro/specs", "file": "examples/sessions/PlaceOrder.leanfm"}
STOCK = {"dir": "examples/kiro-game/.kiro/specs", "file": "examples/sessions/PlaceOrder.leanfm"}
OWN = {"file": "LeanFM/LLMGenerated/LeanFM.leanfm", "protocolName": "McpCall"}

CALLS = [
    ("shop", "kiro_check", SHOP),
    ("criteria", "kiro_diagram", dict(SHOP, theme="dark")),
    ("cx", "kiro_diagram", dict(SHOP, criterion="2.1", theme="dark")),
    ("trace", "kiro_diagram", dict(SHOP, view="trace", theme="dark")),
    ("game", "kiro_check", dict(STOCK, system=["Shop"])),
    ("fix", "kiro_diagram", dict(STOCK, system=["Shop"], criterion="1.1", theme="dark")),
    ("gtrace", "kiro_diagram", dict(STOCK, system=["Shop"], view="trace", theme="dark")),
    ("own", "kiro_check", OWN),
    ("owngame", "kiro_check", dict(OWN, system=["Server"])),
    ("init", "project_init", {"name": "Fresh", "agents": ["kiro"]}),
]


def main():
    need_built()
    os.makedirs(DATA, exist_ok=True)
    out = mcp(CALLS, "video-kiro")
    drawings(DATA, out, ("criteria", "cx", "trace", "fix", "gtrace"))
    fresh_project(out["init"], keep=(".kiro/steering/leanfm.md", ".kiro/settings/mcp.json"))
    out["ratio"] = ratio(DATA)
    json.dump(out, open(os.path.join(DATA, "capture.json"), "w"), indent=1)
    print(f"captured {len(CALLS)} tool answers, a fresh project's make check and the ratio test into {DATA}")


if __name__ == "__main__":
    main()
