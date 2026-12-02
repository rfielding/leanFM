#!/usr/bin/env python3
"""Where the long tier's time goes (make check-times; clause selfhost.build.check-times).

Runs each step `make check` depends on, in the Makefile's order, one at a time, and then `make book`,
timing each with the wall clock. Prints the steps slowest first with their seconds and share of the
whole, a failed step marked (the run goes on, so one failure does not hide the other times). The
table is written to .cache/check-times.json after every step, each step's output to
.cache/check-times/STEP.log.

    python3 scripts/check_times.py
    python3 scripts/check_times.py --self-test
"""
import json
import os
import re
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, ".cache", "check-times")


def steps_of(makefile_text):
    """The prerequisites of the check: target, in order."""
    m = re.search(r"^check:([^\n]*)$", makefile_text, re.M)
    if not m:
        raise SystemExit("check-times: the Makefile has no check: target")
    out = []
    for step in m.group(1).split():
        # a variable of steps (CHECK_STEPS, which CI runs as make check-steps) stands for its words
        v = re.fullmatch(r"\$\((\w+)\)", step)
        if v:
            d = re.search(rf"^{v.group(1)}\s*:?=([^\n]*)$", makefile_text, re.M)
            out += d.group(1).split() if d else []
        else:
            out.append(step)
    return out


def table(rows):
    """Rows (step, seconds, ok), slowest first, with each one's share of the total in percent."""
    total = sum(s for _, s, _ in rows) or 1.0
    ordered = sorted(rows, key=lambda r: -r[1])
    return [(step, secs, 100.0 * secs / total, ok) for step, secs, ok in ordered], total


def show(rows):
    lines, total = table(rows)
    print(f"{'step':32} {'seconds':>8} {'share':>6}")
    for step, secs, share, ok in lines:
        print(f"{step:32} {secs:8.1f} {share:5.1f}%" + ("" if ok else "  FAILED"))
    print(f"{'total':32} {total:8.1f}")


def self_test():
    assert steps_of("all: x\ncheck: a b c\n\tdo\n") == ["a", "b", "c"]
    assert steps_of("S := b c\ncheck: a $(S)\n") == ["a", "b", "c"], "a variable of steps stands for its words"
    lines, total = table([("a", 1.0, True), ("b", 3.0, False)])
    assert [l[0] for l in lines] == ["b", "a"] and total == 4.0
    assert abs(sum(l[2] for l in lines) - 100.0) < 1e-9 and lines[0][3] is False
    print("ok: check-times self-test")


def main():
    if "--self-test" in sys.argv:
        return self_test()
    os.makedirs(OUT, exist_ok=True)
    steps = steps_of(open(os.path.join(ROOT, "Makefile")).read()) + ["book"]
    rows = []
    for step in steps:
        t0 = time.monotonic()
        with open(os.path.join(OUT, f"{step}.log"), "w") as log:
            r = subprocess.run(["make", step], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
        secs = time.monotonic() - t0
        rows.append((step, secs, r.returncode == 0))
        print(f"{step}: {secs:.1f} s" + ("" if r.returncode == 0 else " FAILED"), flush=True)
        json.dump([{"step": s, "seconds": round(t, 1), "ok": ok} for s, t, ok in rows],
                  open(os.path.join(ROOT, ".cache", "check-times.json"), "w"), indent=1)
    print()
    show(rows)
    sys.exit(0 if all(ok for _, _, ok in rows) else 1)


if __name__ == "__main__":
    main()
