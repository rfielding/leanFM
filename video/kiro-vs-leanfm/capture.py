"""Capture the side-by-side episode's material, for real (clause selfhost.video.kiro-vs-leanfm).

The checkout started: leanfm-server run on a spare port, its own startup line, its health answer and the
number of tools it lists over /mcp. The agent pointed at it: the project's .mcp.json. A new project:
project_init for Kiro, its script run in a temporary root and its make check. The same feature both ways:
Kiro's requirements.md for the shop, and the PlaceOrder protocol. Then kiro_check of the shop (every
criterion's EARS text, formula, verdict and path) and kiro_diagram of every criterion on the protocol (1.2 holds), of 2.1 (it
fails) and 3.1 (an IF guarantee that fails), in the dark theme. Writes data/capture.json and data/*.png.
"""
import json
import os
import socket
import subprocess
import sys
import time
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, save, need_built, mcp, drawings, fresh_project, fail  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
SHOP = {"dir": "examples/kiro-shop/.kiro/specs", "file": "examples/sessions/PlaceOrder.leanfm"}

CALLS = [
    ("shop", "kiro_check", SHOP),
    ("holds", "kiro_diagram", dict(SHOP, theme="dark")),
    ("fails", "kiro_diagram", dict(SHOP, criterion="2.1", theme="dark")),
    ("guarantee", "kiro_diagram", dict(SHOP, criterion="3.1", theme="dark")),
    ("init", "project_init", {"name": "Fresh", "agents": ["kiro"]}),
]


def started():
    """leanfm-server started as make serve starts it, on a spare port: its startup line, /health, and
    how many tools tools/list names."""
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
    exe = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-server")
    proc = subprocess.Popen([exe], cwd=ROOT, env={**os.environ, "LEANFM_PORT": str(port)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    try:
        listening = ""
        t0 = time.time()
        while time.time() - t0 < 60:
            line = proc.stdout.readline()
            if line.startswith("LeanFM server listening"):
                listening = line.strip().replace(str(port), "8080")
                break
        if not listening:
            fail("leanfm-server did not say it was listening")
        health = urllib.request.urlopen(f"http://127.0.0.1:{port}/health", timeout=30).read().decode().strip()
        req = urllib.request.Request(f"http://127.0.0.1:{port}/mcp", json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}).encode(),
                                     {"Content-Type": "application/json"})
        tools = json.load(urllib.request.urlopen(req, timeout=30))["result"]["tools"]
        return {"listening": listening, "health": health, "tools": len(tools)}
    finally:
        proc.kill(); proc.wait()


def main():
    need_built()
    os.makedirs(DATA, exist_ok=True)
    out = mcp(CALLS, "video-kiro-vs-leanfm")
    drawings(DATA, out, ("holds", "fails", "guarantee"))
    fresh_project(out["init"], keep=(".kiro/steering/leanfm.md", ".kiro/settings/mcp.json"))
    out["server"] = started()
    out["mcpjson"] = open(os.path.join(ROOT, ".mcp.json")).read()
    out["kiro"] = open(os.path.join(ROOT, "examples/kiro-shop/.kiro/specs/checkout/requirements.md")).read()
    out["protocol"] = open(os.path.join(ROOT, "examples/sessions/PlaceOrder.leanfm")).read()
    save(os.path.join(DATA, "capture.json"), out)
    print(f"captured {len(CALLS)} tool answers, the server's start, .mcp.json and a fresh project's make check into {DATA}")


if __name__ == "__main__":
    main()
