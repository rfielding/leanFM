"""Capture the Arguing in Diagrams episode, for real (clause selfhost.video.arguing).

leanfm-server is started on a spare port and its protocol view is opened in headless Chrome as a host
shows it full screen: the ride protocol whole, then moved through with the keyboard (right, down, right,
down to the Driver's choice, right into its first branch), each state saved as a screenshot; then the
same view with a simulated run under service times, its run panel and deadlines; and the diagram
tool's real answers: the list of diagrams so far and one diagram looked up. Writes data/capture.json
and data/*.png. Usage: capture.py
"""
import json
import os
import socket
import subprocess
import sys
import time
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, save, fail  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")


def mcp(port, name, args):
    req = urllib.request.Request(f"http://127.0.0.1:{port}/mcp", json.dumps(
        {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": args}}).encode(),
        {"Content-Type": "application/json"})
    r = json.load(urllib.request.urlopen(req, timeout=120))["result"]
    return {"text": "".join(c.get("text", "") for c in r.get("content", [])), "body": r.get("structuredContent") or {}}


def main():
    from playwright.sync_api import sync_playwright
    os.makedirs(DATA, exist_ok=True)
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
    srv = subprocess.Popen([os.path.join(ROOT, ".lake", "build", "bin", "leanfm-server")], cwd=ROOT,
                           env={**os.environ, "LEANFM_PORT": str(port)}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = {}
    try:
        t0 = time.monotonic()
        while not srv.stdout.readline().startswith("LeanFM server listening"):
            if srv.poll() is not None or time.monotonic() - t0 > 60:
                fail("leanfm-server did not start listening")
        base = f"http://127.0.0.1:{port}/view?view=protocol&example=ride"
        with sync_playwright() as p:
            b = p.chromium.launch(executable_path="/usr/bin/google-chrome")
            pg = b.new_page(viewport={"width": 1600, "height": 900})

            def view():
                return pg.frame_locator("iframe")

            def settle(label):
                # a drawing is shown when its number is: wait for that, never a fixed time
                view().locator(".dnum").first.wait_for(timeout=60000)
                view().locator("#draw img").first.wait_for(timeout=60000)
                pg.wait_for_function("() => true")
                return view().locator(".dnum").first.inner_text()

            def shot(name):
                pg.screenshot(path=os.path.join(DATA, f"{name}.png"))

            pg.goto(base)
            out["whole"] = settle("whole"); shot("whole")
            view().locator("#text").click(position={"x": 10, "y": 10})
            for key in ["ArrowLeft", "ArrowLeft", "ArrowLeft", "ArrowLeft"]:
                pg.keyboard.press(key)
            for key, name in [("ArrowRight", None), ("ArrowDown", None), ("ArrowRight", None), ("ArrowDown", "choice"), ("ArrowRight", "branch")]:
                before = view().locator(".dnum").first.inner_text()
                pg.keyboard.press(key)
                view().locator(".dnum", has_not_text=before).first.wait_for(timeout=60000)
                if name:
                    out[name] = settle(name); out[name + "Crumbs"] = view().locator("#crumbs").inner_text(); shot(name)
            pg.goto(base + "&source=simulated&service=Request:400ms,Wait:300ms,Fare:200ms")
            settle("run")
            view().locator("#run").first.wait_for(timeout=120000)
            head = view().locator("#run .loadhead").first
            head.wait_for(timeout=120000)
            head.evaluate("h => { const pane = h.closest('.pane'); pane.scrollTop = h.offsetTop - 8; }")
            pg.wait_for_function("() => new Promise(r => requestAnimationFrame(() => r(true)))")
            shot("run")
            b.close()
        out["list"] = mcp(port, "diagram", {})
        choice = int(out["choice"].split()[-1])
        out["lookup"] = mcp(port, "diagram", {"n": choice})
        out["lookup"]["body"].get("drawing", {}).pop("svg", None)
    finally:
        srv.kill(); srv.wait()
    for k in ["whole", "choice", "branch"]:
        if not out.get(k, "").startswith("Diagram "):
            fail(f"the view showed no diagram number for {k}")
    if "drawn so far" not in out["list"]["text"]:
        fail("the diagram tool did not list the diagrams so far")
    if "the text is unchanged" not in out["lookup"]["text"]:
        fail(f"looking up {out['choice']} did not find its text unchanged")
    save(os.path.join(DATA, "capture.json"), out)
    print(f"captured the protocol view in 4 states and the diagram tool's answers into {DATA}")


if __name__ == "__main__":
    main()
