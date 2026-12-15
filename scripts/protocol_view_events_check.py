#!/usr/bin/env python3
"""A run read as a run in the protocol view (selfhost.mcp.protocol-view.event-list).

Starts leanfm-server on a spare loopback port and opens the protocol view of GoServer on its simulated
run in headless Chrome, then checks: the left pane lists the run's events in place of the text; picking
an event written in ListGamesP selects ListGamesP and draws it; n steps to the next event; an event
written in the main protocol selects the main protocol; Another run lists the next seed's run, and
the list after two quick presses is the last one asked for; key 1 shows the text again. Negative: the
text's lines and the run's list are never shown at once. The page forbids eval, so everything is read
through locators.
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
PROJECT, FILE = "GoServer", "spec/GoServer.leanfm"


def wait(cond, what, tries=900):
    for _ in range(tries):
        if cond():
            return
        time.sleep(0.1)
    raise SystemExit("never: " + what)


def main():
    out = tempfile.NamedTemporaryFile(prefix="leanfm-events-", suffix=".log", delete=False)
    proc = subprocess.Popen([os.path.join(BIN, "leanfm-server")], cwd=ROOT, env={**os.environ, "LEANFM_PORT": "0"},
                            stdout=out, stderr=subprocess.DEVNULL)
    try:
        port = port_from_file(out.name, proc)
        with sync_playwright() as p:
            b = p.chromium.launch(**({"executable_path": CHROME} if os.path.exists(CHROME) else {}))
            pg = b.new_page(viewport={"width": 1400, "height": 1000})
            pg.goto(f"http://127.0.0.1:{port}/view?view=protocol&project={PROJECT}&file={FILE}&source=simulated")
            f = pg.frame_locator("#view")
            text = f.locator("#text")
            rows = f.locator("#text > #run .evrow")
            name = lambda: f.locator("#crumbs").inner_text().strip()
            shown_lines = lambda: f.locator("#text .ln:visible").count()
            runmode = lambda: "runmode" in (text.get_attribute("class") or "").split()
            wait(lambda: rows.count() > 0, "the run's events listed in the left pane")
            assert runmode() and shown_lines() == 0, (runmode(), shown_lines())
            print(f"ok: simulated lists {rows.count()} events in place of the text, no line of the text shown")
            main_name = name()
            # an event written in ListGamesP draws ListGamesP
            lg = rows.filter(has_text=re.compile(r"\bListGames Person"))
            assert lg.count() > 0, "the run has no ListGames event"
            lg.first.click()
            wait(lambda: name() == "ListGamesP", "picking ListGames selects ListGamesP")
            wait(lambda: "ListGamesP" in f.locator("#reading").inner_text(), "ListGamesP drawn")
            assert "ev" in lg.first.get_attribute("class").split()
            assert shown_lines() == 0, "the text came back with the list"
            print("ok: picking ListGames selects ListGamesP and draws it; the row is marked")
            # n steps on; the first event, written in the main protocol, selects it again
            at = [i for i in range(rows.count()) if "ev" in rows.nth(i).get_attribute("class").split()][0]
            text.focus()
            pg.keyboard.press("n")
            wait(lambda: "ev" in rows.nth(at + 1).get_attribute("class").split(), "n marks the next event")
            print(f"ok: n marks event {at + 2}")
            rows.first.click()
            wait(lambda: name() == main_name, "the first event selects the main protocol")
            print(f"ok: the first event, written in the main protocol, selects {main_name}")
            # Another run twice: the list is the last seed's, not one answered for the seed before
            again = f.locator("#text > #run button", has_text="Another run")
            again.click()
            wait(lambda: f.locator("#text > #run button", has_text="Another run").count() == 1, "the second run listed")
            again = f.locator("#text > #run button", has_text="Another run")
            again.click()
            wait(lambda: "seed 3" in text.inner_text(), "the list for seed 3")
            time.sleep(1)
            assert "seed 3" in text.inner_text() and "seed 2" not in text.inner_text()
            assert f.locator("#text > #run").count() == 1
            print("ok: Another run twice lists seed 3's run, once")
            # possible: the text again, no list
            pg.keyboard.press("1")
            wait(lambda: not runmode() and shown_lines() > 0, "1 shows the text")
            assert f.locator("#text > #run").count() == 0
            print(f"ok: 1 shows the text again ({shown_lines()} lines), with no list")
            b.close()
    finally:
        proc.kill(); proc.wait()
        out.close()
        os.unlink(out.name)


if __name__ == "__main__":
    main()
