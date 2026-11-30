"""Capture the OpenSpec video's material, for real (clause selfhost.video.openspec).

Serves LeanFM over stdio exactly as a project's own MCP configuration does (leanfm-mcp --stdio), so no
make serve is needed, and saves each tool's real answer to data/*.json and each drawing, in the dark
theme, to data/*.png: openspec_check on the shop example (structure alone), on the orders example with
its protocol (scenarios decided), with the Shop as the system (the game), and on LeanFM's own openspec/;
openspec_diagram of a counterexample, of an open change's trace and of the Shop's fix struck through. It
then runs project_init's script in a temporary root and the new project's make check, and runs the
ratio test (leanfm-ctl-ratio) into data/, so the linear-scaling evidence is measured on this machine
during the capture. Usage: capture.py
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import need_built, mcp, drawings, fresh_project, ratio  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
ORDERS = {"dir": "examples/openspec-orders/openspec", "file": "examples/sessions/PlaceOrder.leanfm"}

CALLS = [
    ("shop", "openspec_check", {"dir": "examples/openspec-shop/openspec"}),
    ("orders", "openspec_check", ORDERS),
    ("cx", "openspec_diagram", dict(ORDERS, criterion="4.1", theme="dark")),
    ("change", "openspec_diagram", dict(ORDERS, change="add-refunds", view="trace", theme="dark")),
    ("game", "openspec_check", dict(ORDERS, system=["Shop"])),
    ("fix", "openspec_diagram", dict(ORDERS, criterion="1.1", system=["Shop"], theme="dark")),
    ("own", "openspec_check", {"file": "LeanFM/LLMGenerated/LeanFM.leanfm", "protocolName": "McpCall"}),
    ("init", "project_init", {"name": "Fresh", "agents": ["claude"]}),
]


def main():
    need_built()
    os.makedirs(DATA, exist_ok=True)
    out = mcp(CALLS, "video-openspec")
    drawings(DATA, out, ("cx", "change", "fix"))
    fresh_project(out["init"])
    out["ratio"] = ratio(DATA)
    json.dump(out, open(os.path.join(DATA, "capture.json"), "w"), indent=1)
    print(f"captured {len(CALLS)} tool answers, a fresh project's make check and the ratio test into {DATA}")


if __name__ == "__main__":
    main()
