#!/usr/bin/env python3
"""The proof view's checks (clause selfhost.mcp.proof-view, decision proof-view).

1. make proof-steps on tools/proof-steps/fixtures/Steps.lean, with the checkout's own toolchain:
   the declarations, the kinds of their steps and their goal counts as Lean recorded them.
2. LeanFM/ProofView.html: its script passes node --check and builds its page without HTML strings.
3. leanfm-server on a port the system picks: /view/proof with the views' policy, and proof_view
   answering the fixture, refusing paths outside the root, saying stale and missing, and keeping
   to its limits. The server never elaborates: every answer here comes from the cache written in 1.

    python3 scripts/proof_view_check.py
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake", "build", "bin")
FIXTURE = "tools/proof-steps/fixtures/Steps.lean"
CACHE = os.path.join(ROOT, ".cache", "proof-steps", FIXTURE + ".json")
SCRATCH = ".cache/tests/proofview"


def ok(text):
    print("ok: " + text, flush=True)


def extraction():
    subprocess.run(["make", "--no-print-directory", "proof-steps", f"FILE={FIXTURE}"], cwd=ROOT, check=True)
    data = json.load(open(CACHE, encoding="utf-8"))
    assert data["messages"] == [], data["messages"]
    assert data["sourceHash"].startswith("fnv1a64:") and len(data["sourceHash"]) == 24
    decls = {d["name"]: d for d in data["declarations"]}
    assert list(decls) == ["and_swap", "add_zero_twice", "small_bound"], list(decls)
    heads = {n: [s["head"] for s in d["steps"]] for n, d in decls.items()}
    assert heads == {"and_swap": ["cases", "constructor", "·", "exact", "·", "exact"],
                     "add_zero_twice": ["have", "simp", "rw", "exact"],
                     "small_bound": ["intro", "have", "omega", "omega"]}, heads
    swap = decls["and_swap"]["steps"]
    assert [(len(s["before"]), len(s["after"])) for s in swap] == [(1, 0), (1, 2), (2, 1), (1, 0), (1, 0), (1, 0)]
    assert decls["and_swap"]["statement"][0].endswith("⊢ q ∧ p")
    add = decls["add_zero_twice"]["steps"]
    assert [s["depth"] for s in add] == [0, 1, 0, 0] and add[2]["tactic"] == "rw [h]"
    assert "h : n + 0 = n" in add[0]["after"][0]
    assert all(s["tactic"].strip() not in ("]", "") for d in decls.values() for s in d["steps"])
    assert all(s["kind"].startswith(("Lean.Parser.Tactic.", "Lean.cdot")) for d in decls.values() for s in d["steps"])
    assert os.path.exists(CACHE[:-len(".json")] + ".html")
    ok("make proof-steps records the fixture's 14 written steps with Lean's goals, no ] step, no message")


def page_checks():
    html = open(os.path.join(ROOT, "LeanFM", "ProofView.html"), encoding="utf-8").read()
    script = html.split('<script>', 1)[1].split("</script>", 1)[0]
    with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False) as f:
        f.write(script)
    try:
        subprocess.run(["node", "--check", f.name], check=True)
    finally:
        os.unlink(f.name)
    for needle in ["innerHTML", "outerHTML", "insertAdjacentHTML", "document.write", "eval(", "new Function",
                   "http://", "https://", "fetch("]:
        assert needle not in html, needle
    assert '<script type="application/json" id="proof-data"></script>' in html
    ok("ProofView.html passes node --check and sets no HTML from strings")


def start_server():
    log = open(os.path.join(ROOT, SCRATCH, "server.log"), "wb")
    proc = subprocess.Popen([os.path.join(BIN, "leanfm-server")], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                            env={**os.environ, "LEANFM_PORT": "0"})
    end = time.time() + 60
    while time.time() < end:
        for line in open(log.name, encoding="utf-8", errors="replace"):
            if '"label":"Listening"' in line:
                return proc, json.loads(line[line.index("{"):])["payload"]["port"]
        if proc.poll() is not None:
            raise SystemExit("leanfm-server exited: " + open(log.name).read()[-400:])
        time.sleep(0.2)
    proc.kill()
    raise SystemExit("leanfm-server did not listen")


def server_checks():
    scratch = os.path.join(ROOT, SCRATCH)
    proc, port = start_server()
    base = f"http://127.0.0.1:{port}"

    def call(args, rid=[0]):
        rid[0] += 1
        body = json.dumps({"jsonrpc": "2.0", "id": rid[0], "method": "tools/call",
                           "params": {"name": "proof_view", "arguments": args}}).encode()
        req = urllib.request.Request(base + "/mcp", body, {"Content-Type": "application/json", "Accept": "application/json"})
        return json.loads(urllib.request.urlopen(req, timeout=60).read())["result"]

    try:
        r = urllib.request.urlopen(base + "/view/proof", timeout=30)
        assert "default-src 'none'" in r.headers["Content-Security-Policy"] and "proof-data" in r.read().decode()
        ok("/view/proof is served with the views' policy")
        req = urllib.request.Request(base + "/mcp", json.dumps({"jsonrpc": "2.0", "id": 0, "method": "tools/list"}).encode(),
                                     {"Content-Type": "application/json"})
        tools = json.loads(urllib.request.urlopen(req, timeout=30).read())["result"]["tools"]
        pv = next(t for t in tools if t["name"] == "proof_view")
        assert pv["_meta"]["ui"]["resourceUri"].startswith("ui://leanfm/proof-view/") and pv["annotations"]["readOnlyHint"]
        ok("tools/list carries proof_view, read-only, with the proof view")

        a = call({"file": FIXTURE})
        sc = a["structuredContent"]
        assert not a["isError"] and sc["status"] == "current", sc
        assert [d["name"] for d in sc["declarations"]] == ["and_swap", "add_zero_twice", "small_bound"]
        assert sum(len(d["steps"]) for d in sc["declarations"]) == 14
        one = call({"file": FIXTURE, "declaration": "small_bound"})["structuredContent"]
        assert [d["name"] for d in one["declarations"]] == ["small_bound"]
        ok("proof_view answers the fixture's steps, current, whole or one declaration")

        for bad in ["../" + FIXTURE, "tools/../" + FIXTURE, os.path.join(ROOT, FIXTURE), "README.md", "tools/proof-steps/no-such.lean"]:
            r = call({"file": bad})
            assert r["isError"], (bad, r["structuredContent"])
        os.makedirs(scratch, exist_ok=True)
        link = os.path.join(scratch, "Escape.lean")
        outside = tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False)
        outside.write("theorem t : True := by trivial\n"); outside.close()
        if os.path.lexists(link):
            os.unlink(link)
        os.symlink(outside.name, link)
        r = call({"file": SCRATCH + "/Escape.lean"})
        assert r["isError"] and "root" in r["structuredContent"]["reason"], r
        os.unlink(link); os.unlink(outside.name)
        assert call({"file": FIXTURE, "declaration": "nope"})["isError"]
        ok("proof_view refuses ../, an absolute path, a file that is not .lean, a symlink out of the root and an unknown declaration")

        copy = os.path.join(scratch, "Stale.lean")
        shutil.copy(os.path.join(ROOT, FIXTURE), copy)
        cache = os.path.join(ROOT, ".cache", "proof-steps", SCRATCH, "Stale.lean.json")
        if os.path.exists(cache):
            os.unlink(cache)
        m = call({"file": SCRATCH + "/Stale.lean"})["structuredContent"]
        assert m["status"] == "missing" and m["run"].startswith("make proof-steps FILE="), m
        subprocess.run(["make", "--no-print-directory", "proof-steps", f"FILE={SCRATCH}/Stale.lean"], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)
        assert call({"file": SCRATCH + "/Stale.lean"})["structuredContent"]["status"] == "current"
        with open(copy, "a") as f:
            f.write("\n-- changed\n")
        s = call({"file": SCRATCH + "/Stale.lean"})
        assert s["structuredContent"]["status"] == "stale" and "STALE" in s["content"][0]["text"], s
        ok("proof_view says missing and stale, naming make proof-steps")

        c = call({"file": FIXTURE, "limits": {"proofSteps": 3}})["structuredContent"]
        assert c["declarations"][0]["omitted"] and c["cut"] and "proofSteps" in c["cut"], c
        assert sum(len(d["steps"]) for d in c["declarations"]) <= 3
        small = call({"file": FIXTURE, "limits": {"resultChars": 5000}})["structuredContent"]
        assert any(d.get("omitted") for d in small["declarations"]) and len(json.dumps(small)) < 5000, len(json.dumps(small))
        big = call({"file": FIXTURE, "limits": {"proofCacheBytes": 100}})
        assert big["isError"] and "proofCacheBytes" in big["structuredContent"]["reason"], big
        ok("proof_view keeps to proofSteps, resultChars and proofCacheBytes")
    finally:
        proc.kill(); proc.wait()


def main():
    os.makedirs(os.path.join(ROOT, SCRATCH), exist_ok=True)
    subprocess.run(["python3", "-I", "scripts/proof_steps.py", "--self-test"], cwd=ROOT, check=True)
    page_checks()
    extraction()
    subprocess.run(["lake", "build", "-q", "leanfm-server"], cwd=ROOT, check=True)
    server_checks()


if __name__ == "__main__":
    main()
