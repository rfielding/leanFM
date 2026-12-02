"""Capture a spec video of one protocol file, for real (clause selfhost.video.spec).

leanfm-server is started on a spare port; protocol_view gives the outline, its unhandled questions
and the main protocol's blocks (breadth first, at most six); the protocol view is opened in headless
Chrome and the whole, each block and a simulated run of a hundred sessions are saved as screenshots
once their diagram numbers show; project_view's requirements give the file's entries and verdicts.
Everything goes under the project's own root, in .cache/spec-video/<name>/data.
Usage: capture.py FILE [PROJECT] [SERVICE]   (SERVICE: Label:20ms,Other:1.5s)
"""
import json
import os
import socket
import subprocess
import sys
import time
import urllib.parse
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, save, fail  # noqa: E402

BLOCKS = {"choice", "rec", "par", "join", "sessions", "group"}
MOST = 6


def out_dir(file, project):
    """The video's directory, under the project's own root."""
    root = ROOT if project == "LeanFM" else os.path.join(ROOT, "projects", project)
    if not os.path.isdir(root):
        fail(f"no project {project}")
    name = os.path.splitext(os.path.basename(file))[0]
    return os.path.join(root, ".cache", "spec-video", name)


def main():
    from playwright.sync_api import sync_playwright
    file = sys.argv[1]
    project = sys.argv[2] if len(sys.argv) > 2 else "LeanFM"
    service = sys.argv[3] if len(sys.argv) > 3 else ""
    out = out_dir(file, project)
    data = os.path.join(out, "data")
    os.makedirs(data, exist_ok=True)
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
    srv = subprocess.Popen([os.path.join(ROOT, ".lake", "build", "bin", "leanfm-server")], cwd=ROOT,
                           env={**os.environ, "LEANFM_PORT": str(port)}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def mcp(name, args):
        req = urllib.request.Request(f"http://127.0.0.1:{port}/mcp", json.dumps(
            {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": args}}).encode(),
            {"Content-Type": "application/json", "Accept": "application/json"})
        r = json.load(urllib.request.urlopen(req, timeout=300))["result"]
        if r.get("isError"):
            fail(f"{name} refused: " + "".join(c.get("text", "") for c in r.get("content", []))[:300])
        return r.get("structuredContent") or {}

    cap = {"file": file, "project": project, "service": service}
    try:
        t0 = time.monotonic()
        while not srv.stdout.readline().startswith("LeanFM server listening"):
            if srv.poll() is not None or time.monotonic() - t0 > 60:
                fail("leanfm-server did not start listening")
        view = mcp("protocol_view", {"project": project, "file": file})
        tree = view.get("tree", [])
        root = next((n for n in tree if n.get("parent") is None and n.get("kind") == "protocol"), None)
        if root is None:
            fail(f"{file} has no main protocol in its outline")
        cap["name"] = root["label"]
        cap["unhandled"] = view.get("unhandled") or {}
        kids = {}
        for n in tree:
            kids.setdefault(n.get("parent"), []).append(n)
        blocks, queue = [], list(kids.get(root["id"], []))
        while queue and len(blocks) < MOST:
            n = queue.pop(0)
            if n.get("kind") in BLOCKS:
                blocks.append(n)
            queue += kids.get(n["id"], [])
        # the file's requirements and their verdicts, as LeanFM decides them
        reqs, offset = [], 0
        while True:
            page = mcp("project_view", {"project": project, "stage": "requirements", "section": "requirements", "offset": offset}).get("page", {})
            for it in page.get("items", []):
                if it.get("file") == file and it.get("kind") in ("formula", "protocol", "sorry"):
                    reqs.append({k: it.get(k) for k in ["id", "short", "kind", "met", "failing", "sorry", "reading"]})
            if not page.get("next"):
                break
            offset = page["next"]
        cap["requirements"] = reqs
        base = f"http://127.0.0.1:{port}/view?" + urllib.parse.urlencode({"view": "protocol", "project": project, "file": file})
        with sync_playwright() as p:
            b = p.chromium.launch(executable_path="/usr/bin/google-chrome")
            pg = b.new_page(viewport={"width": 1600, "height": 900})
            frame = lambda: pg.frame_locator("iframe")

            def shot(url, name):
                pg.goto(url)
                frame().locator(".dnum").first.wait_for(timeout=120000)
                frame().locator("#draw img").first.wait_for(timeout=120000)
                pg.screenshot(path=os.path.join(data, f"{name}.png"))
                return {"diagram": frame().locator(".dnum").first.inner_text(),
                        "reading": frame().locator("#reading").first.inner_text(),
                        "crumbs": " > ".join(x.strip() for x in frame().locator("#crumbs").inner_text().split("›") if x.strip())}

            cap["whole"] = shot(base, "whole")
            cap["blocks"] = []
            for k, n in enumerate(blocks):
                s = shot(base + f"&node={n['id']}", f"block{k}")
                cap["blocks"].append({**s, "label": n["label"], "kind": n["kind"], "first": n.get("first"), "last": n.get("last")})
            pg.goto(base + "&source=simulated&sessions=100" + (f"&service={urllib.parse.quote(service, safe=':,')}" if service else ""))
            head = frame().locator("#run .loadhead").first
            head.wait_for(timeout=180000)
            cap["capacity"] = frame().locator("#run .runhead", has_text="capacity: ").first.inner_text()
            cap["load"] = head.inner_text()
            money = frame().locator("#run .loadrow", has_text="money per session")
            cap["money"] = money.first.inner_text() if money.count() else ""
            # the load curve when there is one, else the timeline
            img = frame().locator("img.timeline").first
            img.wait_for(timeout=60000)
            img.evaluate("i => { const pane = i.closest('.pane'); pane.scrollTop = Math.max(0, i.offsetTop - 160); }")
            pg.wait_for_function("() => new Promise(r => requestAnimationFrame(() => r(true)))")
            pg.screenshot(path=os.path.join(data, "run.png"))
            b.close()
    finally:
        srv.kill(); srv.wait()
    if not cap["whole"]["diagram"].startswith("Diagram "):
        fail("the view showed no diagram number for the whole protocol")
    save(os.path.join(data, "capture.json"), cap)
    print(f"captured {cap['name']}: the whole, {len(cap['blocks'])} blocks, {len(cap['requirements'])} requirements, "
          f"{len(cap['unhandled'].get('questions', []))} questions and a run, into {data}")


if __name__ == "__main__":
    main()
