"""Capture the bottom-out episode's material, for real (clause selfhost.video.bottom-out).

From GoServer's specification: LeanFM's sequence diagram of PlayMoveP and the Server's state machine
(session_explore's layout), session_ctl deciding that every PlayMove is answered, openspec_check over
PlayMoveP, and the ratio test measured now. The protocol as spec/Session.lean writes it (handled by)
and `place` as spec/BoardChecks.lean writes it. Then spec/Board.lean and spec/BoardChecks.lean as they
are, joined with their imports dropped after the first, and steps.leantail appended,
elaborated by `lake env lean`: every step of eight moves on a 5 by 5 board for players 0, 1 and 2,
the handler's exploration (explore2) and the laws checked on small boards. TLC on copies of
spec/Board.tla and spec/Board.cfg; one 11 by 11 game of four of GoServer's own bots (games/main.go);
scripts/scenario_check.py over the OpenSpec scenarios. Writes data/capture.json, data/game.json and
data/*.png. Every number the episode shows comes from here; each identity the narration states (TLC's
distinct states are the positions Lean expanded, and so on) is checked here, and the capture stops at
the first that fails, naming it.
"""
import json
import math
import os
import re
import shutil
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, save, scrub, need_built, mcp, drawings, ratio, fail  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
BUILD = os.path.join(D, "build")
GS = os.path.join(ROOT, "projects", "GoServer")
SPEC = os.path.join(GS, "spec")
TLA_JAR = os.path.join(ROOT, ".toolchains", "tla", "tla2tools-1.7.4.jar")
CAP = ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0"]
P = {"project": "GoServer", "file": "spec/GoServer.leanfm", "protocolName": "PlayMoveP"}
ANSWERED = "(leadsTo (on PlayMove) (or (on MovePlayed) (on RequestRejected)))"

CALLS = [
    ("diagram", "session_diagram", dict(P, theme="dark")),
    ("machine", "session_explore", dict(P, focus="PlayMoveP", states="Server")),
    ("ctl", "session_ctl", dict(P, formula=ANSWERED)),
    ("openspec", "openspec_check", P),
]


def capped(cmd, **kw):
    """A memory-hungry command in its own capped scope where systemd-run works, plainly otherwise."""
    ok = shutil.which("systemd-run") and subprocess.run(CAP + ["true"], capture_output=True).returncode == 0
    return subprocess.run((CAP if ok else []) + cmd, capture_output=True, text=True, **kw)


def read(path):
    return open(path, encoding="utf-8").read()


def block(text, start, end_line):
    """The lines of text from the first line starting with start through the first line after it
    equal to end_line."""
    lines = text.splitlines()
    i = next((k for k, l in enumerate(lines) if l.startswith(start)), None)
    if i is None:
        fail(f"no line starting {start!r}")
    j = next((k for k in range(i, len(lines)) if lines[k].rstrip() == end_line), None)
    if j is None:
        fail(f"no line {end_line!r} after {start!r}")
    return lines[i:j + 1]


def definition(text, start):
    """A definition from its first line to the line before the next blank line."""
    lines = text.splitlines()
    i = next((k for k, l in enumerate(lines) if l.startswith(start)), None)
    if i is None:
        fail(f"no line starting {start!r}")
    j = next((k for k in range(i, len(lines)) if not lines[k].strip()), len(lines))
    return lines[i:j]


def board_text():
    """spec/Board.lean then spec/BoardChecks.lean without its imports, as the scenario check joins them."""
    checks = "\n".join(l for l in read(os.path.join(SPEC, "BoardChecks.lean")).splitlines() if not l.startswith("import "))
    return read(os.path.join(SPEC, "Board.lean")) + "\n" + checks + "\n"


def board_steps():
    """The board's two files as they are, joined, the tail appended, elaborated: the steps, the exploration, the laws."""
    src = os.path.join(BUILD, "Steps.lean")
    open(src, "w").write(board_text() + read(os.path.join(D, "steps.leantail")))
    r = capped(["lake", "env", "lean", src], cwd=ROOT, timeout=900)
    line = next((l for l in r.stdout.splitlines() if l.startswith("{")), None)
    if r.returncode != 0 or line is None:
        fail(f"spec/Board.lean and spec/BoardChecks.lean with the steps did not elaborate:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    out = json.loads(line)
    for s in out["scenarios"]:
        if not s["result"]["sameAsPlace"]:
            fail(f"scenario {s['key']}: the last step drawn is not place's own result")
    return out


def tlc():
    """TLC on copies of Board.tla and Board.cfg in the build directory: its own lines, and the counts."""
    work = os.path.join(BUILD, "tla")
    shutil.rmtree(work, ignore_errors=True); os.makedirs(work)
    for f in ("Board.tla", "Board.cfg"):
        shutil.copy(os.path.join(SPEC, f), work)
    if not os.path.exists(TLA_JAR):
        fail(f"{TLA_JAR} is missing; make tla-toolchain fetches it")
    r = capped(["java", "-XX:+UseParallelGC", "-jar", TLA_JAR, "-workers", "4", "-metadir", os.path.join(work, "states"),
                "-config", "Board.cfg", "Board.tla"], cwd=work, timeout=900)
    text = r.stdout + r.stderr
    m = re.search(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue", text)
    if r.returncode != 0 or not m or "No error has been found" not in text:
        fail(f"TLC did not finish without error:\n{text[-2000:]}")
    keep = [l for l in text.splitlines() if l.startswith(("TLC2 Version", "Model checking completed", "Finished computing initial",
                                                          "The depth")) or "distinct states found" in l]
    depth = re.search(r"depth of the complete state graph search is (\d+)", text)
    return {"lines": keep, "generated": int(m.group(1)), "distinct": int(m.group(2)), "queue": int(m.group(3)),
            "depth": int(depth.group(1)) if depth else None}


def game():
    """One 11 by 11 game of four of GoServer's own bots, played now."""
    go = os.path.join(ROOT, ".toolchains", "go", "bin", "go")
    go = go if os.access(go, os.X_OK) else shutil.which("go") or "/snap/bin/go"
    out = os.path.join(BUILD, "game.json")
    env = {**os.environ, "GOCACHE": os.path.join(BUILD, "gocache"), "GOFLAGS": "-mod=mod"}
    r = subprocess.run([go, "run", ".", out], cwd=os.path.join(D, "games"), env=env, capture_output=True, text=True, timeout=1800)
    if r.returncode != 0:
        fail(f"the bots' game did not run:\n{r.stdout}{r.stderr}")
    g = json.load(open(out))
    json.dump(g, open(os.path.join(DATA, "game.json"), "w"), separators=(",", ":"))
    f = g["frames"]
    return {"summary": r.stdout.strip(), "n": g["n"], "players": g["players"], "budgetMs": g["budgetMs"],
            "moves": len(f) - 1, "passes": sum(1 for x in f[1:] if not x["move"]),
            "captures": sum(1 for x in f if x["captured"]), "captured": sum(x["captured"] for x in f),
            "losses": f[-1]["losses"]}


def scenarios():
    """scripts/scenario_check.py over GoServer's OpenSpec scenarios, as make spec-check runs it."""
    r = capped(["python3", "scripts/scenario_check.py", GS, "spec/Session.lean", "spec/Board.lean", "spec/BoardChecks.lean"], cwd=ROOT, timeout=900)
    if r.returncode != 0:
        fail(f"the scenario check failed:\n{r.stdout}{r.stderr}")
    return [l for l in r.stdout.splitlines() if l.startswith(("ok ", "scenarios:"))]


def theorems(text):
    """Each theorem of the board's files, with the first line of the comment above it."""
    out = []
    for m in re.finditer(r"/--\s*((?:(?!-/).)*?)\s*-/\s*\ntheorem (\w+)", text, re.S):
        out.append({"name": m.group(2), "says": " ".join(m.group(1).split())})
    return out


def main():
    need_built()
    os.makedirs(DATA, exist_ok=True); os.makedirs(BUILD, exist_ok=True)
    out = mcp(CALLS, "video-bottom-out")
    drawings(DATA, out, ("diagram",))
    out["ratio"] = ratio(DATA)
    board = board_text()
    session = read(os.path.join(SPEC, "Session.lean"))
    tla = read(os.path.join(SPEC, "Board.tla"))
    out["protocol"] = block(session, "protocol PlayMoveP", "}")
    if not any("handled by GoServer.Board.onPlayMove" in l for l in out["protocol"]):
        fail("PlayMoveP in spec/Session.lean names no handler GoServer.Board.onPlayMove")
    out["place"] = definition(board, "def place")
    out["lean"] = {"start": definition(board, "def start"), "onPlayMove": definition(board, "def onPlayMove"),
                   "explore2": definition(board, "def explore2")}
    out["tla"] = {"Init": definition(tla, "Init =="), "Next": definition(tla, "Next =="),
                  "LossesBounded": definition(tla, "LossesBounded ==")}
    out["theorems"] = theorems(board)
    out["conjecture"] = definition(board, "def MoveLawsHold")
    out["board"] = board_steps()
    out["tlc"] = tlc()
    ex, t = out["board"]["explore"], out["tlc"]
    expanded = ex["steps"] // ex["offered"]
    # the identities the episode states, each checked here
    for ok, what in [(ex["failures"] == 0 and ex["complete"], "exploreHandler found an invalid position or stopped early"),
                     (ex["steps"] == expanded * ex["offered"], "the handler's steps are not offered messages times expanded positions"),
                     (t["distinct"] == expanded, f"TLC's {t['distinct']} distinct states are not Lean's {expanded} expanded positions"),
                     (t["generated"] == 1 + ex["movePlayed"], f"TLC's {t['generated']} generated states are not 1 + {ex['movePlayed']} MovePlayed"),
                     (ex["movePlayed"] + ex["requestRejected"] == ex["steps"], "MovePlayed and RequestRejected do not add up to the steps"),
                     (all(l["broken"] == 0 for l in out["board"]["laws"]), "a law is broken on a small board")]:
        if not ok:
            fail(what)
    out["expanded"] = expanded
    out["game"] = game()
    n, k = out["game"]["n"], out["game"]["players"]
    out["colourings"] = {"points": n * n, "values": k + 1, "log10": round(n * n * math.log10(k + 1), 1),
                         "digits": len(str((k + 1) ** (n * n)))}
    out["scenarioCheck"] = scenarios()
    out["openspecScenarios"] = [l.strip()[len("#### Scenario: "):] for l in read(os.path.join(GS, "openspec", "specs", "play-move-p", "spec.md")).splitlines()
                                if l.startswith("#### Scenario: ")]
    save(os.path.join(DATA, "capture.json"), out)
    print(scrub(f"captured {len(CALLS)} tool answers, the ratio test, {len(out['board']['scenarios'])} moves step by step, "
                f"TLC ({t['distinct']} distinct states), the handler's exploration ({ex['states']} reached), a {n} by {n} game of "
                f"{out['game']['moves']} moves and the scenario check into {DATA}"))


if __name__ == "__main__":
    main()
