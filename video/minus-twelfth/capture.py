"""Capture the material of "Minus one twelfth, finitely", for real (selfhost.video.minus-twelfth).

Saves data/capture.json:
- MinusTwelfth.lean's definitions and theorem statements, cut verbatim from the file, so an edit
  changes what the video shows or stops this capture;
- what Lean says now about the file (no error, no warning), the time it takes, and the axioms each
  main theorem rests on;
- Lean's own goals before and after each step of self_similar, from scripts/proof_steps.py, and
  minus-twelfth-walkthrough.html, every step of the file drawn Paperproof-style (tools/proof-steps/walkthrough.py);
- every table, curve point and 13-adic sum, computed with exact fractions, each identity the
  narration states asserted here.
The file needs Mathlib, which LeanFM does not have, so Lean runs in the Mathlib project named by
MATHLIB_PROJECT (default ~/code/lean), read at startup. Nothing is written into that project.
Usage: capture.py
"""
import json
import os
import shutil
import subprocess
import sys
import time
from fractions import Fraction as Q

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, save, fail  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
BUILD = os.path.join(D, "build")
FILE = os.path.join(D, "MinusTwelfth.lean")
CAP = ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"
# the theorems the video walks through, step by step
WALK = ["self_similar", "n_cancels", "constant_unique", "S_value", "S_integral", "thirteen_adic"]

# the environment, checked once at startup
MATHLIB = os.path.abspath(os.path.expanduser(os.environ.get("MATHLIB_PROJECT", "~/code/lean")))
if not (os.path.exists(os.path.join(MATHLIB, "lakefile.toml")) or os.path.exists(os.path.join(MATHLIB, "lakefile.lean"))):
    fail(f"MATHLIB_PROJECT={MATHLIB} has no lakefile; point it at a Lake project that requires Mathlib")
if not os.path.isdir(os.path.join(MATHLIB, ".lake", "packages", "mathlib")):
    fail(f"MATHLIB_PROJECT={MATHLIB} has no built Mathlib (.lake/packages/mathlib); run lake build there first")


def capped(cmd, **kw):
    ok = shutil.which("systemd-run") and subprocess.run(CAP + ["true"], capture_output=True).returncode == 0
    return subprocess.run((CAP if ok else []) + cmd, capture_output=True, text=True, **kw)


def block(text, start):
    """From the line starting with start to the line before the next blank line."""
    ls = text.splitlines()
    i = next((k for k, l in enumerate(ls) if l.startswith(start)), None)
    if i is None:
        fail(f"MinusTwelfth.lean has no line starting {start!r}")
    j = next((k for k in range(i, len(ls)) if not ls[k].strip()), len(ls))
    return ls[i:j]


def statement(text, start):
    """A theorem's statement: its lines up to the one ending ':= by' (that line without it)."""
    out = []
    for l in block(text, start):
        if l.rstrip().endswith(":= by"):
            out.append(l.rstrip()[:-len(" := by")])
            return out
        if ":=" in l and not l.lstrip().startswith("--"):
            out.append(l.split(" :=")[0])
            return out
        out.append(l)
    return out


def check(ok, what):
    if not ok:
        fail(f"identity fails: {what}")


def lean():
    t0 = time.monotonic()
    r = capped(["lake", "env", "lean", "--json", FILE], cwd=MATHLIB, timeout=1800)
    secs = time.monotonic() - t0
    msgs = []
    for line in r.stdout.splitlines():
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        msgs.append({"severity": m["severity"], "line": m["pos"]["line"], "text": m["data"].strip()})
    bad = [m for m in msgs if m["severity"] != "information"]
    if r.returncode != 0 or bad:
        fail(f"Lean reports problems in MinusTwelfth.lean:\n{json.dumps(bad or r.stderr[-1500:], indent=1)}")
    axioms = [m["text"] for m in msgs if "depends on axioms" in m["text"]]
    if len(axioms) != 5 or not all(a.endswith(AXIOMS) for a in axioms):
        fail(f"the axioms are not exactly {AXIOMS}: {axioms}")
    return axioms, round(secs, 1)


def steps():
    out = os.path.join(BUILD, "steps")
    shutil.rmtree(out, ignore_errors=True)
    r = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "proof_steps.py"), FILE, out,
                        f"--lake={MATHLIB}"], cwd=ROOT, capture_output=True, text=True, timeout=1800)
    if r.returncode != 0:
        fail(f"proof_steps.py failed:\n{r.stdout[-1500:]}{r.stderr[-1500:]}")
    data = json.load(open(os.path.join(out, "MinusTwelfth.lean.json")))
    decl = next((x for x in data["declarations"] if x["name"] == "MinusTwelfth.self_similar"), None)
    if not decl or len(decl["steps"]) != 2 or decl["steps"][-1]["after"]:
        fail("self_similar is not the two steps simp, then ring, closing the goal")
    goal = lambda g: g.split("⊢ ", 1)[1]
    # the walk through the source: each chosen theorem's lines and its top-level steps, with Lean's goals
    lines = open(FILE, encoding="utf-8").read().splitlines()
    walk = {}
    for name in WALK:
        x = next((x for x in data["declarations"] if x["name"] == "MinusTwelfth." + name), None)
        if not x:
            fail(f"no recorded steps for {name}")
        first = next(k for k in range(x["line"] - 1, -1, -1) if lines[k].startswith("theorem "))
        last = next((k for k in range(first, len(lines)) if not lines[k].strip()), len(lines))
        top = [st for st in x["steps"] if st["depth"] == 0]
        if top[-1]["after"]:
            fail(f"{name}'s last top-level step leaves goals")
        walk[name] = {"first": first + 1, "source": lines[first:last], "statement": x["statement"][0],
                      "steps": [{"line": st["line"], "end": st["endLine"], "tactic": st["tactic"],
                                 "before": st["before"][0] if st["before"] else "", "after": st["after"]} for st in top]}
    return {"walk": walk, "statement": goal(decl["statement"][0]),
            "steps": [{"tactic": s["tactic"], "after": [goal(g) for g in s["after"]]} for s in decl["steps"]],
            "declarations": len(data["declarations"]), "count": sum(len(x["steps"]) for x in data["declarations"])}


def S(n):
    return Q(n * (n + 1), 2)


def B(n):
    return Q(1 - (2 * n + 1) * (-1) ** n, 4)


def tables():
    # the definitions are sums of their terms
    terms_S = [k for k in range(1, 7)]
    terms_B = [(-1) ** (k + 1) * k for k in range(1, 7)]
    check(S(0) == 0 and B(0) == 0, "Sum_S 0 = Sum_B 0 = 0")
    for n in range(6):
        check(S(n + 1) == S(n) + terms_S[n], f"Sum_S({n + 1}) = Sum_S({n}) + {terms_S[n]}")
        check(B(n + 1) == B(n) + terms_B[n], f"Sum_B({n + 1}) = Sum_B({n}) + {terms_B[n]}")
    sums = [{"n": n, "S": str(S(n)), "B": str(B(n))} for n in range(7)]
    # the step at 2n
    step = []
    for n in range(1, 7):
        check(S(2 * n) - B(2 * n) == 4 * S(n), f"Sum_S(2·{n}) - Sum_B(2·{n}) = 4·Sum_S({n})")
        step.append({"n": n, "S2n": str(S(2 * n)), "B2n": str(B(2 * n)), "lhs": str(S(2 * n) - B(2 * n)), "rhs": str(4 * S(n))})
    # with b = 1/4 the sum plus the tail is -1/12 at every n; for any b it is -b/3
    b = Q(1, 4)
    tail = lambda n, b: (4 * S(n) - (S(2 * n) + (b - B(2 * n)))) / 3 - S(n)
    for bb in (Q(0), Q(1), Q(-7, 5), b):
        for n in range(7):
            check(S(n) + tail(n, bb) == -bb / 3, f"Sum_S({n}) + tail = -b/3 for b = {bb}")
    cancel = [{"n": n, "S": str(S(n)), "tail": str(tail(n, b)), "total": str(S(n) + tail(n, b))} for n in range(7)]
    check(all(Q(r["total"]) == Q(-1, 12) for r in cancel), "sum + tail = -1/12")
    # Sum_B is 1/4 plus (-1)^n times -(2n+1)/4
    split = []
    for n in range(7):
        alt = (-1) ** n * Q(-(2 * n + 1), 4)
        check(B(n) == Q(1, 4) + alt, f"Sum_B({n}) = 1/4 + {alt}")
        split.append({"n": n, "B": str(B(n)), "alt": str(alt)})
    # the integral over [-1, 0] of t(t+1)/2 is 1/6 - 1/4
    t2, t1 = Q(1, 3), Q(-1, 2)   # ∫₋₁⁰ t² dt and ∫₋₁⁰ t dt, by the power rule (b^(i+1) - a^(i+1))/(i+1)
    check(t2 == (0 - Q(-1) ** 3) / 3 and t1 == (0 - Q(-1) ** 2) / 2, "power rule over [-1, 0]")
    integral = Q(1, 2) * t2 + Q(1, 2) * t1
    check(integral == Q(-1, 12), "the integral is -1/12")
    curve = [[float(Q(k, 20) - 1), float((Q(k, 20) - 1) * Q(k, 20) / 2)] for k in range(21)]
    # 1 + 13 + 13² + …: partial sums (13^k - 1)/12, each 13^k/12 away from -1/12
    adic = []
    for k in range(1, 7):
        part = sum(Q(13) ** j for j in range(k))
        check(part == Q(13 ** k - 1, 12), f"1 + ... + 13^{k - 1} = (13^{k} - 1)/12")
        check(part - Q(-1, 12) == Q(13 ** k, 12), f"partial sum + 1/12 = 13^{k}/12")
        adic.append({"k": k, "sum": int(part), "gap": f"13^{k}/12"})
    check(sum(12 * 13 ** j for j in range(6)) == 13 ** 6 - 1, "twelve 12s in base 13 are 13^6 - 1")
    return {"sums": sums, "step": step, "cancel": cancel, "split": split,
            "integral": {"t2": str(t2), "t1": str(t1), "value": str(integral)}, "curve": curve, "adic": adic}


def main():
    os.makedirs(DATA, exist_ok=True)
    os.makedirs(BUILD, exist_ok=True)
    text = open(FILE, encoding="utf-8").read()
    cut = {k: block(text, k) for k in ("def Sum_S", "def Sum_B")}
    cut.update({k: statement(text, k) for k in ("theorem self_similar", "theorem n_cancels", "theorem constant_unique",
                                                "theorem S_value", "theorem S_poly_unique", "theorem S_integral",
                                                "theorem thirteen_adic", "theorem minus_one_all_twelves")})
    axioms, secs = lean()
    print(f"capture: Lean checked MinusTwelfth.lean in {secs} s with no error or warning")
    st = steps()
    print(f"capture: {st['declarations']} declarations, {st['count']} steps")
    # the Paperproof-style walkthrough of every step, from the same recorded steps
    sys.path.insert(0, os.path.join(ROOT, "tools", "proof-steps"))
    import walkthrough
    walkthrough.build(os.path.join(BUILD, "steps", "MinusTwelfth.lean.json"), os.path.join(D, "walkthrough-notes.json"),
                      os.path.join(D, "minus-twelfth-walkthrough.html"), "MinusTwelfth.lean, tactic by tactic")
    tab = tables()
    save(os.path.join(DATA, "capture.json"), {"lean": cut, "axioms": axioms, "secs": secs,
                                              "lines": len(text.splitlines()), "steps": st, **tab})
    print("capture: every identity holds; wrote data/capture.json")


main()
