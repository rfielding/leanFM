#!/usr/bin/env python3
"""The book's screenshot of the protocol view (chapter Arguing in Diagrams).

Starts leanfm-server on a spare port, opens the view of examples/sessions/PlaceOrder.leanfm in headless
Chrome, selects the choice the Bank makes, and writes book/generated/view-protocol.png. Fails when the
view shows no numbered drawing of that choice. Usage: book_view_shot.py  (make book-view-shot)
"""
import os
import socket
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILE = "examples/sessions/PlaceOrder.leanfm"
OUT = os.path.join(ROOT, "book", "generated", "view-protocol.png")


def main():
    from playwright.sync_api import sync_playwright
    lines = open(os.path.join(ROOT, FILE)).read().splitlines()
    charge = next(i for i, l in enumerate(lines) if "Charge from Shop to Bank" in l)
    choice = next(i for i in range(charge, len(lines)) if lines[i].strip().startswith("choice"))
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    srv = subprocess.Popen([os.path.join(ROOT, ".lake", "build", "bin", "leanfm-server")], cwd=ROOT,
                           env={**os.environ, "LEANFM_PORT": str(port)}, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
    try:
        t0 = time.monotonic()
        while not srv.stdout.readline().startswith("LeanFM server listening"):
            if srv.poll() is not None or time.monotonic() - t0 > 60:
                sys.exit("FAILED: leanfm-server did not start listening")
        with sync_playwright() as p:
            b = p.chromium.launch(executable_path="/usr/bin/google-chrome")
            pg = b.new_page(viewport={"width": 1180, "height": 560}, device_scale_factor=2)
            pg.goto(f"http://127.0.0.1:{port}/view?view=protocol&project=LeanFM&file={FILE}")
            view = pg.frame_locator("iframe")
            view.locator("#draw img").first.wait_for(timeout=60000)
            before = view.locator(".dnum").first.inner_text()
            view.locator(".ln").nth(choice).click()
            view.locator(".dnum", has_not_text=before).first.wait_for(timeout=60000)
            view.locator("#draw img").first.wait_for(timeout=60000)
            pg.wait_for_function("() => new Promise(r => requestAnimationFrame(() => r(true)))")
            crumbs = view.locator("#crumbs").inner_text()
            if "Bank decides" not in crumbs:
                sys.exit(f"FAILED: the view selected {crumbs!r}, not the choice the Bank makes")
            pg.screenshot(path=OUT)
            b.close()
    finally:
        srv.kill()
        srv.wait()
    print(f"ok: {os.path.relpath(OUT, ROOT)}: {crumbs.strip()}")


if __name__ == "__main__":
    main()
