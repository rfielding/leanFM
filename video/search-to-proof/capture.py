"""Capture the material of "Lean over TLA+: search becomes proof", for real (selfhost.video.search-to-proof).

Saves data/capture.json:
- Voting.tla's operators and spec/Voting.lean's definitions, cut verbatim from the files, so an edit
  changes what the video shows or stops this capture;
- TLC run now on copies of Voting.tla, one instance at a time, and voting-search (LeanFM.Inductive's
  explore and houdini) run now, with their counts and times;
- what Lean says now about the assistant's first draft (drafts/Voting.lean), about the split step
  (drafts/Obligations.lean), and about spec/Voting.lean itself, timed;
- the axioms agreement rests on, printed by Lean now.
Each identity the narration states is checked here, and the capture stops at the first that fails.
Usage: capture.py
"""
import json
import os
import re
import shutil
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, save, scrub, fail  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
BUILD = os.path.join(D, "build")
PAXOS = os.path.join(ROOT, "projects", "PaxosKV")
TLA_DIR = os.path.join(PAXOS, "spec", "tla")
TLA_JAR = os.path.join(ROOT, ".toolchains", "tla", "tla2tools-1.7.4.jar")
SEARCH = os.path.join(PAXOS, ".lake", "build", "bin", "voting-search")
CAP = ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=10G", "-p", "MemorySwapMax=0"]
# both searches finish on the first five; TLC alone on the last two, where Lean's search stops at its limit
BOTH = [(3, 2, 2), (3, 3, 2), (3, 3, 3), (3, 4, 2), (4, 3, 2)]
TLC_ONLY = [(5, 3, 2), (3, 5, 2)]
KEPT = ["OneValuePerBallot", "VotesSafe", "VoteAtOrBelowMaxBal", "Agreement"]


def read(path):
    return open(path, encoding="utf-8").read()


def capped(cmd, **kw):
    ok = shutil.which("systemd-run") and subprocess.run(CAP + ["true"], capture_output=True).returncode == 0
    return subprocess.run((CAP if ok else []) + cmd, capture_output=True, text=True, **kw)


def block(text, start):
    """From the line starting with start to the line before the next blank line."""
    ls = text.splitlines()
    i = next((k for k, l in enumerate(ls) if l.startswith(start)), None)
    if i is None:
        fail(f"no line starting {start!r}")
    j = next((k for k in range(i, len(ls)) if not ls[k].strip()), len(ls))
    return ls[i:j]


def lean_json(path, cwd):
    """Lean's messages for one file, as (severity, line, text), and the seconds it took."""
    t0 = time.monotonic()
    r = subprocess.run(["lake", "env", "lean", "--json", path], cwd=cwd, capture_output=True, text=True, timeout=900)
    secs = time.monotonic() - t0
    msgs = []
    for line in r.stdout.splitlines():
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        msgs.append({"severity": m["severity"], "line": m["pos"]["line"], "text": m["data"]})
    return msgs, secs


def tlc(n, b, v):
    work = os.path.join(BUILD, "tla", f"{n}-{b}-{v}")
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    shutil.copy(os.path.join(TLA_DIR, "Voting.tla"), work)
    open(os.path.join(work, "Voting.cfg"), "w").write(
        f"CONSTANTS N = {n}\n  B = {b}\n  V = {v}\nINIT Init\nNEXT Next\nINVARIANT Agreement\n")
    t0 = time.monotonic()
    # -deadlock: a state with no step is not an error here, as it is not for Lean's search
    r = capped(["java", "-XX:+UseParallelGC", "-Xmx6g", "-jar", TLA_JAR, "-deadlock", "-workers", "4",
                "-metadir", os.path.join(work, "states"), "-config", "Voting.cfg", "Voting.tla"], cwd=work, timeout=900)
    ms = int((time.monotonic() - t0) * 1000)
    text = r.stdout + r.stderr
    m = re.search(r"(\d+) states generated, (\d+) distinct states found, 0 states left on queue", text)
    if r.returncode != 0 or not m or "No error has been found" not in text:
        fail(f"TLC on {n},{b},{v} did not finish without error:\n{text[-1500:]}")
    return {"n": n, "b": b, "v": v, "generated": int(m.group(1)), "distinct": int(m.group(2)), "ms": ms,
            "line": m.group(0)}


def search():
    r = capped([SEARCH, "300000"], timeout=900)
    if r.returncode != 0:
        fail(f"voting-search failed:\n{r.stdout[-1500:]}{r.stderr[-1500:]}")
    rows = {}
    for l in r.stdout.splitlines():
        m = re.match(r"\s+(\d+) acceptors, (\d+) ballots, (\d+) values: (\d+)(\+)?.* states, (\d+) transitions, depth (\d+), (\d+) ms(.*)", l)
        if m:
            rows[(int(m.group(1)), int(m.group(2)), int(m.group(3)))] = {
                "states": int(m.group(4)), "limited": bool(m.group(5)), "transitions": int(m.group(6)),
                "depth": int(m.group(7)), "ms": int(m.group(8)), "broken": "BROKEN" in m.group(9)}
    houdini, cur = [], None
    for l in r.stdout.splitlines():
        if l.startswith("Houdini"):
            cur = {"head": l, "kept": [], "dropped": []}
            houdini.append(cur)
        elif cur and l.startswith("  kept: "):
            cur["kept"] = l[len("  kept: "):].split(", ")
        elif cur and l.startswith("  dropped "):
            cur["dropped"].append(l.strip())
    return rows, houdini, r.stdout.splitlines()


def main():
    for need in (SEARCH, TLA_JAR):
        if not os.path.exists(need):
            fail(f"{need} is missing; run make video-search-to-proof, which builds and fetches it")
    os.makedirs(DATA, exist_ok=True)
    os.makedirs(BUILD, exist_ok=True)
    tla = read(os.path.join(TLA_DIR, "Voting.tla"))
    voting = read(os.path.join(PAXOS, "spec", "Voting.lean"))
    inductive = read(os.path.join(ROOT, "LeanFM", "Inductive.lean"))

    rows, houdini, printed = search()
    runs = []
    for inst in BOTH + TLC_ONLY:
        t = tlc(*inst)
        t["lean"] = rows.get(inst)
        runs.append(t)
        if inst in BOTH:
            l = t["lean"]
            if not l or l["limited"]:
                fail(f"Lean's search did not finish {inst}")
            if t["distinct"] != l["states"]:
                fail(f"{inst}: TLC found {t['distinct']} distinct states, Lean {l['states']}")
            if t["generated"] != l["transitions"] + 1:
                fail(f"{inst}: TLC generated {t['generated']}, Lean's transitions plus one is {l['transitions'] + 1}")
            if l["broken"]:
                fail(f"{inst}: Lean's search found Agreement broken")
    if any(r["lean"] and r["lean"]["broken"] for r in runs):
        fail("Agreement broken in a search")

    full, without = houdini
    if full["kept"] != KEPT:
        fail(f"Houdini kept {full['kept']}, not {KEPT}")
    if "VotesSafe" in without["kept"] or "Agreement" in without["kept"]:
        fail(f"without VotesSafe, Houdini kept {without['kept']}")
    cti = next((d for d in without["dropped"] if d.startswith("dropped Agreement: CTI")), None)
    if not cti or "(not reached by search)" not in cti:
        fail("without VotesSafe, Agreement was not dropped by a CTI search never reached")

    draft, _ = lean_json(os.path.join(D, "drafts", "Voting.lean"), PAXOS)
    draft_errors = [m for m in draft if m["severity"] == "error"]
    if not draft_errors:
        fail("the first draft has no error now")
    obligations, _ = lean_json(os.path.join(D, "drafts", "Obligations.lean"), PAXOS)
    goals = [m for m in obligations if m["severity"] == "error" and "unsolved goals" in m["text"]]
    cases = [l for m in goals for l in m["text"].splitlines() if l.startswith("case ")]
    if len(cases) != 4:
        fail(f"the split step has {len(cases)} goals, not 4")

    build = subprocess.run(["lake", "build", "-q", "spec.Voting", "spec.VotingAxioms"], cwd=PAXOS, capture_output=True, text=True)
    if build.returncode != 0:
        fail(f"spec.Voting does not build:\n{build.stdout[-1500:]}")
    final, proof_secs = lean_json(os.path.join(PAXOS, "spec", "Voting.lean"), PAXOS)
    if any(m["severity"] in ("error", "warning") for m in final):
        fail("spec/Voting.lean is not clean")
    ax_file = os.path.join(BUILD, "Axioms.lean")
    open(ax_file, "w").write("import spec.Voting\n#print axioms PaxosKV.Voting.agreement\n#print axioms LeanFM.Inductive.invariant\n")
    axioms, _ = lean_json(ax_file, PAXOS)
    axiom_lines = [m["text"] for m in axioms if m["severity"] == "information"]
    if len(axiom_lines) != 2 or "sorryAx" in "".join(axiom_lines):
        fail(f"unexpected axioms: {axiom_lines}")

    out = {
        "tla": {k: block(tla, k) for k in ("Init ==", "Promise(a, b) ==", "Vote(a, b, v) ==", "Next ==", "ChosenAt(b, v) ==")}
        | {"Good": block(tla, "\\* a voted v at c")},
        "lean": {k: block(voting, k) for k in ("structure St", "def promise", "def canPromise", "def vote", "def canVote",
                                              "inductive Next", "structure Inv", "theorem agreement", "theorem search_reachable",
                                              "def good", "def safeAt")},
        "invariant": block(inductive, "theorem invariant"),
        "runs": runs,
        "houdini": houdini,
        "printed": printed,
        "draft": {"errors": [{"line": m["line"], "text": m["text"].splitlines()[0]} for m in draft_errors],
                  "lines": len(read(os.path.join(D, "drafts", "Voting.lean")).splitlines())},
        "obligations": {"cases": cases, "goals": goals[0]["text"].splitlines() if goals else []},
        "final": {"lines": len(voting.splitlines()), "errors": 0, "proof_ms": int(proof_secs * 1000)},
        "axioms": axiom_lines,
    }
    save(os.path.join(DATA, "capture.json"), out)
    print(scrub(f"captured {len(runs)} TLC runs, {len(rows)} Lean searches, Houdini, {len(draft_errors)} draft errors, "
                f"the proof checked in {out['final']['proof_ms']} ms, into {DATA}"))


if __name__ == "__main__":
    main()
