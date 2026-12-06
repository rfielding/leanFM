#!/usr/bin/env python3
"""make check's part of selfhost.session.ctl-ratio: the committed ratio tests still say linear.

The timing itself runs only in `make ctl-ratio` (native, machine-dependent). This reads its committed
outputs, book/generated/ctl-ratio.json, ctl-ratio-modes.json and ctl-ratio-build.json, and holds the slopes to the clause's three conditions, so a
regression that is measured and committed cannot pass silently."""
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PATH = os.path.join(ROOT, "book", "generated", "ctl-ratio.json")
MODES = os.path.join(ROOT, "book", "generated", "ctl-ratio-modes.json")
BUILD = os.path.join(ROOT, "book", "generated", "ctl-ratio-build.json")
CHOICES = os.path.join(ROOT, "book", "generated", "ctl-ratio-choices.json")


def failures(j):
    s = {o["order"]: float(o["slope"]) for o in j.get("orders", [])}
    out = []
    for need in ("1", "lg n", "n", "n lg n", "n^2"):
        if need not in s:
            out.append(f"no slope for order {need}")
    if out:
        return out
    if s["n^2"] > -0.5:
        out.append(f"n^2's ratio does not fall (slope {s['n^2']})")
    if s["1"] < 0.5:
        out.append(f"1's ratio does not climb (slope {s['1']})")
    # the order found is the drift (signed slope) nearest 0; a sum of squares would lose the sign
    nearest = min(s, key=lambda k: abs(s[k]))
    if j.get("found") != nearest:
        out.append(f"the order found, {j.get('found')}, is not the one whose drift is nearest 0 ({nearest})")
    order = ["1", "lg n", "n", "n lg n", "n^2"]
    flips = [(a, b) for a, b in zip(order, order[1:]) if s[a] >= 0 and s[b] < 0]
    if not flips:
        out.append("no drift changes sign from climbing to falling")
    elif j.get("bracket") != list(flips[0]):
        out.append(f"the bracket {j.get('bracket')} is not where the drift changes sign, {list(flips[0])}")
    elif j.get("found") not in flips[0]:
        out.append(f"the drift changes sign between {flips[0][0]} and {flips[0][1]}, away from the order found, {j.get('found')}")
    if j.get("found") not in ("n", "n lg n"):
        out.append(f"the order found is {j.get('found')}, not n or n lg n")
    sizes = [p["size"] for p in j.get("points", [])]
    if len(sizes) < 3 or not sizes[0] or sizes[-1] / sizes[0] < 100:
        out.append(f"the sizes {sizes} do not span two orders of magnitude")
    return out


def self_test():
    good = {"found": "n", "bracket": ["n", "n lg n"], "points": [{"size": 80}, {"size": 800}, {"size": 24000}],
            "orders": [{"order": o, "slope": v} for o, v in [("1", "1"), ("lg n", "0.8"), ("n", "0"), ("n lg n", "-0.1"), ("n^2", "-1")]]}
    assert failures(good) == [], failures(good)
    bad = dict(good, found="n^2")
    assert failures(bad) and "order found" in failures(bad)[0]
    # a drift nearest 0 that is not where the sign changes is refused, so the sign is what decides
    lop = dict(good, found="lg n", orders=[{"order": o, "slope": v} for o, v in [("1", "1"), ("lg n", "-0.01"), ("n", "0.02"), ("n lg n", "-0.1"), ("n^2", "-1")]])
    assert any("bracket" in f or "sign" in f for f in failures(lop)), failures(lop)
    print("ok: ctl_ratio_check self-test")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return 0
    status = 0
    # CTL alone, then the modes beyond it (can, knowsThat) over a model with senders and receivers
    for path, what in [(PATH, "CTL"), (MODES, "CTL with can and knowsThat"), (BUILD, "building the model, in |M|"), (CHOICES, "reading, checking and exploring k sequential choices")]:
        if not os.path.exists(path):
            print(f"FAIL: {os.path.relpath(path, ROOT)} is missing; run make ctl-ratio")
            status = 1
            continue
        bad = failures(json.load(open(path)))
        for b in bad:
            print(f"FAIL: {os.path.basename(path)}:", b, "(rerun make ctl-ratio; if it still fails, the checker is no longer linear)")
        if bad:
            status = 1
        else:
            print(f"ok: the committed ratio test finds the time linear ({what})")
    return status


if __name__ == "__main__":
    sys.exit(main())
