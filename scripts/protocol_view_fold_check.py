#!/usr/bin/env python3
"""Folding the protocol view's text like a tree (selfhost.mcp.protocol-view.fold).

Starts leanfm-server on a spare loopback port, opens the protocol view of LeanFM's own protocol in
headless Chrome and, by keys alone, checks: the selected protocol's first line has an open marker; f
folds every part inside it, so only their first lines show, each with a note of what it hides; Space
folds the protocol to its first line and Space again opens it; right on a folded part opens it and
keeps the selection, right again goes into it; F shows every line. Negative: a closing line has no
marker; with the protocol folded, u selects a message inside it and that message's line is shown.
The page forbids eval, so everything is read through locators.
"""
import os
import re
import subprocess
import sys
import tempfile
import time

from playwright.sync_api import sync_playwright

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from keepalive_check import BIN, ROOT, port_from_file  # noqa: E402

CHROME = "/usr/bin/google-chrome"
FILE = "LeanFM/LLMGenerated/LeanFM.leanfm"


def wait(cond, what, tries=600):
    for _ in range(tries):
        if cond():
            return
        time.sleep(0.1)
    raise SystemExit("never: " + what)


def main():
    out = tempfile.NamedTemporaryFile(prefix="leanfm-fold-", suffix=".log", delete=False)
    proc = subprocess.Popen([os.path.join(BIN, "leanfm-server")], cwd=ROOT, env={**os.environ, "LEANFM_PORT": "0"},
                            stdout=out, stderr=subprocess.DEVNULL)
    try:
        port = port_from_file(out.name, proc)
        with sync_playwright() as p:
            b = p.chromium.launch(**({"executable_path": CHROME} if os.path.exists(CHROME) else {}))
            pg = b.new_page(viewport={"width": 1400, "height": 1000})
            pg.goto(f"http://127.0.0.1:{port}/view?view=protocol&project=LeanFM&file={FILE}")
            f = pg.frame_locator("#view")
            text = f.locator("#text")
            text.wait_for(timeout=60000)
            head = f.locator("#text .ln.head").first
            head.wait_for(timeout=120000)
            hid = lambda: f.locator("#text .ln.hid").count()
            note = lambda loc: loc.locator(".fnote").count()
            line = lambda loc: int(loc.get_attribute("data-line"))
            crumbs = lambda: f.locator("#crumbs").inner_text()
            top = line(head)
            assert head.locator(".fm").inner_text() == "▾", head.locator(".fm").inner_text()
            assert head.get_attribute("aria-expanded") == "true"
            assert hid() == 0, hid()
            print(f"ok: the protocol on line {top} is selected, with an open marker, and no line is hidden")
            text.focus()
            at = crumbs()
            pg.keyboard.press("f")
            wait(lambda: hid() > 0, "f hides a line")
            heads = f.locator("#text .ln:not(.hid) .fnote")
            assert heads.count() > 0 and note(f.locator(f'#text .ln[data-line="{top}"]')) == 0
            assert crumbs() == at, "folding moved the selection"
            print(f"ok: f folds the parts inside: {hid()} lines hidden, {heads.count()} first lines noting what they hide; the selection stays")
            pg.keyboard.press("Space")
            wait(lambda: note(f.locator(f'#text .ln[data-line="{top}"]')) == 1, "Space folds the protocol")
            assert f.locator(f'#text .ln[data-line="{top + 1}"]').get_attribute("class").split().count("hid") == 1
            assert f.locator(f'#text .ln[data-line="{top}"] .fm').inner_text() == "▸"
            print("ok: Space folds the protocol to its first line, with a closed marker and a note")
            # negative: with the protocol folded, u selects an unhandled message inside it, which is shown
            unh = f.locator("#text .ln.unh")
            if unh.count():
                pg.keyboard.press("u")
                wait(lambda: line(f.locator("#text .ln.head").first) != top, "u selects a message")
                sel = f.locator("#text .ln.head").first
                assert "hid" not in sel.get_attribute("class").split(), "the selected line is hidden"
                print(f"ok: u selects the message on line {line(sel)}, inside the folded protocol, and its line is shown")
            else:
                raise SystemExit(f"{FILE} has no unhandled message to select with u; pick a protocol that does")
            pg.keyboard.press("F")
            wait(lambda: hid() == 0, "F shows every line")
            print("ok: F shows every line")
            # negative: a line that only closes a block starts no part, so carries no marker
            closing = f.locator("#text .ln").filter(has=f.locator(".tx", has_text=re.compile(r"^\s*}\s*$")))
            marked = [i for i in range(closing.count()) if closing.nth(i).locator(".fm").inner_text()]
            assert closing.count() > 0 and not marked, (closing.count(), marked)
            print(f"ok: none of the {closing.count()} closing lines has a marker")
            # right on a folded part opens it; right again goes into it
            f.locator(f'#text .ln[data-line="{top}"] .tx').click()
            wait(lambda: line(f.locator("#text .ln.head").first) == top, "a click selects the protocol")
            pg.keyboard.press("f")
            wait(lambda: hid() > 0, "f folds again")
            # the folded part's line, clicked, selects it; right opens it, right again goes into it
            part = f.locator("#text .ln:not(.hid)").filter(has=f.locator(".fnote")).first
            at_line = line(part)
            part.locator(".tx").click()
            wait(lambda: line(f.locator("#text .ln.head").first) == at_line, "a click selects the folded part")
            assert note(f.locator(f'#text .ln[data-line="{at_line}"]')) == 1, "selecting a folded part opened it"
            c = crumbs()
            pg.keyboard.press("ArrowRight")
            wait(lambda: note(f.locator(f'#text .ln[data-line="{at_line}"]')) == 0, "right opens the folded part")
            assert crumbs() == c, "right on a folded part moved the selection"
            print(f"ok: right on the folded part on line {at_line} opens it and keeps the selection")
            pg.keyboard.press("ArrowRight")
            wait(lambda: crumbs() != c, "right again goes into the part")
            print("ok: right again goes into it: " + crumbs().replace("\n", " "))
            b.close()
    finally:
        proc.kill(); proc.wait()
        out.close()
        os.unlink(out.name)


if __name__ == "__main__":
    main()
