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
    spreads = {o["order"]: float(o["spread"]) for o in j.get("orders", []) if "spread" in o}
    if len(spreads) != len(s):
        out.append("an order has no spread (the sum of squared distances of its log ratios from their mean)")
    elif j.get("found") != min(spreads, key=spreads.get):
        out.append(f"the order found, {j.get('found')}, is not the one with the smallest spread")
    if j.get("found") not in ("n", "n lg n"):
        out.append(f"the order found is {j.get('found')}, not n or n lg n")
    sizes = [p["size"] for p in j.get("points", [])]
    if len(sizes) < 3 or not sizes[0] or sizes[-1] / sizes[0] < 100:
        out.append(f"the sizes {sizes} do not span two orders of magnitude")
    return out


def self_test():
    good = {"found": "n", "points": [{"size": 80}, {"size": 800}, {"size": 24000}],
            "orders": [{"order": o, "slope": v, "spread": w} for o, v, w in [("1", "1", "9"), ("lg n", "0.8", "6"), ("n", "0", "0.01"), ("n lg n", "-0.1", "0.2"), ("n^2", "-1", "9")]]}
    assert failures(good) == [], failures(good)
    bad = dict(good, found="n^2")
    assert failures(bad) and "order found" in failures(bad)[0]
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
