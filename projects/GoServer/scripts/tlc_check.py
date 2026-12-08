#!/usr/bin/env python3
"""make tlc: TLC on spec/Board.tla against Lean's explore2 on spec/Board.lean.

GoServer requirement "TLC agrees with the board's exploration". Both explore the 2 by 2 board for
2 players, a state with a loss over 2 not expanded. The check passes only when TLC found no error
with an empty queue, TLC's distinct states equal the positions Lean expanded, TLC's generated
states equal Lean's MovePlayed steps plus TLC's one initial state, and Lean's exploration is
complete with no invalid position. Agreeing counts are evidence, not a proof.

Usage: tlc_check.py PROJECT_ROOT LEANFM_ROOT TLA2TOOLS_JAR
       tlc_check.py --self-test
Everything written stays under PROJECT_ROOT/.cache/tlc.
"""
import json
import pathlib
import re
import shutil
import subprocess
import sys

TLC_COUNTS = re.compile(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue")

# The #eval appended to a copy of spec/Board.lean: explore2's counts as one JSON line.
LEAN_COUNTS = '''

open GoServer.Board in
#eval let r := explore2 (· == .played)
  IO.println s!"\\{\\"reached\\": {r.states}, \\"expanded\\": {r.steps / (offered 2).length}, \\"played\\": {r.fired}, \\"failures\\": {r.failures}, \\"complete\\": {r.complete}}"
'''


def tlc_counts(out: str) -> dict:
    """What TLC's report says: generated, distinct, queue, and whether it found no error."""
    m = TLC_COUNTS.search(out)
    if not m:
        return {"error": "TLC printed no state counts"}
    return {"generated": int(m[1]), "distinct": int(m[2]), "queue": int(m[3]),
            "ok": "Model checking completed. No error has been found." in out}


def differences(tlc: dict, lean: dict) -> list:
    """Every way the two reports disagree or fail; empty when they agree."""
    if "error" in tlc:
        return [tlc["error"]]
    bad = []
    if not tlc["ok"]:
        bad.append("TLC found an error")
    if tlc["queue"] != 0:
        bad.append(f"TLC left {tlc['queue']} states on its queue")
    if lean["failures"] != 0:
        bad.append(f"Lean reached {lean['failures']} invalid positions")
    if not lean["complete"]:
        bad.append("Lean's exploration hit its bound")
    if tlc["distinct"] != lean["expanded"]:
        bad.append(f"TLC found {tlc['distinct']} distinct states, Lean expanded {lean['expanded']} positions")
    if tlc["generated"] != lean["played"] + 1:
        bad.append(f"TLC generated {tlc['generated']} states, Lean played {lean['played']} moves (plus 1 initial state is {lean['played'] + 1})")
    return bad


def self_test() -> int:
    lean = {"reached": 680, "expanded": 612, "played": 1524, "failures": 0, "complete": True}
    good = ("Model checking completed. No error has been found.\n"
            "1525 states generated, 612 distinct states found, 0 states left on queue.")
    cases = [
        ("agreeing reports pass", good, True),
        ("one distinct state too many is refused", good.replace("612 distinct", "613 distinct"), False),
        ("an error is refused", good.replace("No error has been found.", "Error: Invariant Inv is violated."), False),
        ("a non-empty queue is refused", good.replace("0 states left", "3 states left"), False),
        ("a report without counts is refused", "Error: parse failed", False),
    ]
    failed = 0
    for name, out, passes in cases:
        if (differences(tlc_counts(out), lean) == []) != passes:
            print(f"self-test failed: {name}")
            failed += 1
    print(f"tlc_check self-test: {len(cases) - failed} of {len(cases)} passed")
    return 1 if failed else 0


def main(argv: list) -> int:
    if argv[1:] == ["--self-test"]:
        return self_test()
    if len(argv) != 4:
        print(__doc__)
        return 2
    project, leanfm, jar = (pathlib.Path(a).resolve() for a in argv[1:])
    # every assumption checked here, before any work
    if not jar.is_file():
        print(f"make tlc: tla2tools.jar not found at {jar}; set TLA2TOOLS to its path")
        return 1
    java = shutil.which("java")
    if java is None:
        print("make tlc: java not found on PATH")
        return 1
    spec = project / "spec"
    for f in ("Board.tla", "Board.cfg", "Board.lean"):
        if not (spec / f).is_file():
            print(f"make tlc: spec/{f} is missing")
            return 1
    work = project / ".cache" / "tlc"
    work.mkdir(parents=True, exist_ok=True)
    for f in ("Board.tla", "Board.cfg"):
        shutil.copyfile(spec / f, work / f)
    states = work / "states"
    shutil.rmtree(states, ignore_errors=True)

    run = subprocess.run([java, "-Xmx1g", "-XX:+UseParallelGC", "-cp", str(jar), "tlc2.TLC",
                          "-workers", "auto", "-metadir", str(states), "-config", "Board.cfg", "Board.tla"],
                         cwd=work, capture_output=True, text=True, timeout=600)
    (work / "tlc.out").write_text(run.stdout + run.stderr)
    tlc = tlc_counts(run.stdout)

    counts_file = work / "BoardCounts.lean"
    counts_file.write_text((spec / "Board.lean").read_text() + LEAN_COUNTS)
    lean_run = subprocess.run(["lake", "env", "lean", str(counts_file)], cwd=leanfm,
                              capture_output=True, text=True, timeout=600)
    line = next((l for l in lean_run.stdout.splitlines() if l.startswith('{"reached"')), None)
    if lean_run.returncode != 0 or line is None:
        print("make tlc: Lean's explore2 did not report its counts:")
        print((lean_run.stdout + lean_run.stderr)[-2000:])
        return 1
    lean = json.loads(line)

    bad = differences(tlc, lean)
    if bad:
        print("make tlc: spec/Board.tla and spec/Board.lean disagree (TLC's report: .cache/tlc/tlc.out)")
        for b in bad:
            print(f"  {b}")
        return 1
    print(f"make tlc: TLC {tlc['distinct']} distinct and {tlc['generated']} generated states, no error; "
          f"Lean {lean['expanded']} positions expanded ({lean['reached']} reached) and {lean['played']} moves played, "
          f"none invalid. The counts agree: evidence that the two files compute the same moves, not a proof.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
