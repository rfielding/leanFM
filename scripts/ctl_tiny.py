#!/usr/bin/env python3
"""A second CTL checker, written apart from LeanFM (clause selfhost.mcp.logic.checker).

Six constructors, as LeanFM.CTL has them: atoms, neg, and, ex, eu and au. Every other operator is a
definition over these (or, AX, EF, AF, AG, EG and the weak untils), so this is all a checker needs.
Paths that end at a deadlock end there: EX is false at a deadlock, and AU needs a successor to make
progress. Each until is one least fixpoint, iterated until a step changes nothing.

    python3 scripts/ctl_tiny.py --self-test      the checker on hand-made models
    python3 scripts/ctl_tiny.py --against-lean   the same random cases as LeanFM.CTL.label (scripts/lean/CtlTinyCases.lean)
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def lfp(n, step):
    z = set()
    while True:
        z2 = {s for s in range(n) if step(z, s)}
        if z2 == z:
            return z
        z = z2


def label(n, succ, atoms, f):
    """The states of 0..n-1 where formula f holds; f is a list: [atom], [neg, p], [and, p, q],
    [ex, p], [eu, p, q] or [au, p, q]."""
    op = f[0]
    if op in atoms:
        return {s for s in range(n) if atoms[op][s]}
    if op == "neg":
        return set(range(n)) - label(n, succ, atoms, f[1])
    if op == "and":
        return label(n, succ, atoms, f[1]) & label(n, succ, atoms, f[2])
    if op == "ex":
        p = label(n, succ, atoms, f[1])
        return {s for s in range(n) if any(t in p for t in succ[s])}
    p, q = label(n, succ, atoms, f[1]), label(n, succ, atoms, f[2])
    if op == "eu":
        return lfp(n, lambda z, s: s in q or (s in p and any(t in z for t in succ[s])))
    if op == "au":
        return lfp(n, lambda z, s: s in q or (s in p and bool(succ[s]) and all(t in z for t in succ[s])))
    raise ValueError(f"not one of the six constructors: {op}")


# the derived operators, as LeanFM.CTL defines them
def tt(): return ["t"]
def neg(p): return ["neg", p]
def or_(p, q): return neg(["and", neg(p), neg(q)])
def ax(p): return neg(["ex", neg(p)])
def ef(p): return ["eu", tt(), p]
def af(p): return ["au", tt(), p]
def ag(p): return neg(ef(neg(p)))
def eg(p): return neg(af(neg(p)))


def self_test():
    # 0 -> 1 -> 2 (a deadlock), 0 -> 0; p at 0 and 1, q at 2
    succ = [[0, 1], [2], []]
    atoms = {"t": [True] * 3, "p": [True, True, False], "q": [False, False, True]}
    L = lambda f: label(3, succ, atoms, f)
    assert L(ef(["q"])) == {0, 1, 2}
    assert L(af(["q"])) == {1, 2}, "0 can loop on itself forever, never reaching q"
    assert L(eg(["p"])) == {0}, "the loop at 0 keeps p; 1 must step to 2"
    assert L(ag(or_(["p"], ["q"]))) == {0, 1, 2}
    assert L(["ex", ["q"]]) == {1} and L(ax(["q"])) == {1, 2}, "AX holds at a deadlock, EX does not"
    assert L(["au", ["p"], ["q"]]) == {1, 2}
    assert L(["eu", ["p"], ["q"]]) == {0, 1, 2}
    print("ok: ctl_tiny's six constructors on a hand-made model (deadlocks, loops, the derived words)")


def against_lean(count):
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/lean/CtlTinyCases.lean", str(count)], cwd=ROOT,
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit("ctl_tiny: scripts/lean/CtlTinyCases.lean did not run:\n" + r.stderr[-2000:])
    cases = [json.loads(line) for line in r.stdout.splitlines() if line.startswith("{")]
    if len(cases) != count:
        sys.exit(f"ctl_tiny: expected {count} cases, read {len(cases)}")
    for i, c in enumerate(cases):
        atoms = {"a": c["a"], "b": c["b"]}
        mine = label(c["n"], c["succ"], atoms, c["formula"])
        if mine != set(c["label"]):
            sys.exit(f"ctl_tiny: case {i} disagrees with LeanFM.CTL.label: {json.dumps(c)} gives {sorted(mine)} here")
    print(f"ok: ctl_tiny agrees with LeanFM.CTL.label on {count} seeded random models and formulas")


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        self_test()
    elif "--against-lean" in sys.argv:
        self_test()
        against_lean(300)
    else:
        print(__doc__)
