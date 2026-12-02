"""Capture the Arguing in Diagrams episode, for real (clause selfhost.video.arguing).

leanfm-server is started on a spare port and its protocol view of LeanFM's own protocol
(LeanFM/LLMGenerated/LeanFM.leanfm) is opened in headless Chrome as a host shows it full screen: the
protocol whole; a click on the line of the view's choice in Browse; right into its first branch and
down to the second, where the view loads a protocol; each saved as a screenshot; then a simulated run
with service times measured from LeanFM's own log at RATE sessions per second, its load lines,
timeline and deadlines; and the diagram tool's real answers: the list of diagrams so far and one
diagram looked up. Writes data/capture.json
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
PROTOCOL = os.path.join(ROOT, "LeanFM", "LLMGenerated", "LeanFM.leanfm")
# the run: service times measured from LeanFM's own log, at a rate near the capacity they allow
RATE = 7
# the line of Browse's choice, found in the text as it is, never written by hand
CLOSE_LINE = next(i + 1 for i, l in enumerate(open(PROTOCOL).read().splitlines()) if l.strip() == "Close from View to Host;")
BROWSE_CHOICE_LINE = next(i + 1 for i, l in enumerate(open(PROTOCOL).read().splitlines()) if l.strip() == "loop Browse {") + 1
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
        base = f"http://127.0.0.1:{port}/view?view=protocol&project=LeanFM&file=LeanFM/LLMGenerated/LeanFM.leanfm"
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
            def step(do, name=None):
                before = view().locator(".dnum").first.inner_text()
                do()
                view().locator(".dnum", has_not_text=before).first.wait_for(timeout=60000)
                if name:
                    out[name] = settle(name); out[name + "Crumbs"] = view().locator("#crumbs").inner_text(); shot(name)
            # a click on a line selects the smallest part holding it: the view's choice in Browse
            line = view().locator(".ln").nth(BROWSE_CHOICE_LINE - 1)
            step(lambda: line.click(), "choice")
            # down to the choice's next branch: the view loads a protocol
            step(lambda: pg.keyboard.press("ArrowRight"))
            step(lambda: pg.keyboard.press("ArrowDown"), "branch")
            # a click on a message no requirement names: the view asks what must follow it
            close = view().locator(".ln").nth(CLOSE_LINE - 1)
            step(lambda: close.click(), "unhandled")
            out["question"] = view().locator(".question").first.inner_text()
            pg.goto(base + f"&source=simulated&measured=1&rate={RATE}")
            out["rate"] = RATE
            settle("run")
            view().locator("#run").first.wait_for(timeout=120000)
            head = view().locator("#run .loadhead").first
            head.wait_for(timeout=120000)
            head.evaluate("h => { const pane = h.closest('.pane'); pane.scrollTop = h.offsetTop - 8; }")
            pg.wait_for_function("() => new Promise(r => requestAnimationFrame(() => r(true)))")
            out["capacity"] = view().locator("#run .runhead", has_text="capacity: ").first.inner_text()
            shot("run")
            b.close()
        out["list"] = mcp(port, "diagram", {})
        choice = int(out["choice"].split()[-1])
        out["lookup"] = mcp(port, "diagram", {"n": choice})
        out["lookup"]["body"].get("drawing", {}).pop("svg", None)
    finally:
        srv.kill(); srv.wait()
    if not out.get("question", "").startswith("The protocol allows Close"):
        fail(f"selecting Close showed no question: {out.get('question')!r}")
    for k in ["whole", "choice", "branch", "unhandled"]:
        if not out.get(k, "").startswith("Diagram "):
            fail(f"the view showed no diagram number for {k}")
    if " limited by " not in out.get("capacity", ""):
        fail(f"the run named no role limiting its capacity: {out.get('capacity')!r}")
    if "drawn so far" not in out["list"]["text"]:
        fail("the diagram tool did not list the diagrams so far")
    # found, saying whether the text changed since it was drawn (the registry is the project's own)
    if not out["lookup"]["text"].startswith("diagram found:"):
        fail(f"looking up {out['choice']} did not find it: {out['lookup']['text'][:200]}")
    save(os.path.join(DATA, "capture.json"), out)
    print(f"captured the protocol view in 5 states and the diagram tool's answers into {DATA}")


if __name__ == "__main__":
    main()
