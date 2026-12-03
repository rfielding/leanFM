#!/usr/bin/env python3
"""make load-run: LeanFM's own server under concurrent load (clause selfhost.mcp.logic.usl).

Starts the built leanfm-server on port 0, its event lines in .cache/load-run/server.log, warms it,
then for each concurrency in LOADS starts that many clients at once, each sending CALLS session_check
calls of GoServer's specification over one kept-alive connection, a batch after the one before ends.
Keeps the server's McpCall events (Call, and the Answer naming it as its cause) with only the fields
reduce_run reads, in book/examples/leanfm-load-run.jsonl, which the book's gallery fits, and what the
clients saw (each batch's calls over its wall time) in book/generated/load-run-clients.tex. Timings vary
by machine, so make book and make check read the committed file and never run this.

    python3 -I scripts/load_run.py
"""
import http.client
import json
import os
import subprocess
import sys
import threading
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from keepalive_check import port_from_file  # noqa: E402

LOADS = [1, 2, 4, 8, 12, 16, 24, 32, 48]
CALLS = 4
OUT = os.path.join(ROOT, "book", "examples", "leanfm-load-run.jsonl")
BODY = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {
    "name": "session_check", "arguments": {"project": "GoServer", "file": "spec/GoServer.leanfm"}}})
HEADERS = {"content-type": "application/json", "accept": "application/json, text/event-stream"}


def client(port, calls, failures):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=300)
    for _ in range(calls):
        conn.request("POST", "/mcp", BODY, HEADERS)
        r = conn.getresponse()
        r.read()
        if r.status != 200:
            failures.append(r.status)
    conn.close()


def batch(port, n, calls):
    failures = []
    ts = [threading.Thread(target=client, args=(port, calls, failures)) for _ in range(n)]
    start = time.time()
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    if failures:
        sys.exit(f"load-run: {len(failures)} calls at concurrency {n} were not answered 200: {failures[:5]}")
    return n * calls / (time.time() - start)


def kept(log):
    """The McpCall events of the log, each with the fields reduce_run reads, the marker first."""
    out = []
    for line in open(log):
        i = line.find('{"type":"leanFM"')
        if i < 0:
            continue
        j = json.loads(line[i:])
        if j.get("protocol") != "McpCall":
            continue
        e = {"type": "leanFM", "id": j["id"], "label": j["label"], "protocol": "McpCall", "ts": j["ts"]}
        if "cause" in j:
            e["cause"] = j["cause"]
        out.append(e)
    return out


def main():
    exe = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-server")
    if not os.path.isfile(exe):
        sys.exit("load-run: build leanfm-server first (lake build leanfm-server)")
    d = os.path.join(ROOT, ".cache", "load-run")
    os.makedirs(d, exist_ok=True)
    log = os.path.join(d, "server.log")
    with open(log, "w") as f:
        proc = subprocess.Popen([exe], cwd=ROOT, stdout=f, stderr=subprocess.STDOUT,
                                env={**os.environ, "LEANFM_PORT": "0"})
    try:
        port = port_from_file(log, proc)
        batch(port, 1, 3)  # warm: the first calls read and cache the specification
        with open(log) as f:
            warm = sum(1 for _ in f)
        seen = []
        for n in LOADS:
            seen.append((n, batch(port, n, CALLS)))
            print(f"  {n} at once: {seen[-1][1]:.1f} calls/s")
    finally:
        proc.terminate()
        proc.wait(timeout=30)
    lines = open(log).read().splitlines(True)
    with open(os.path.join(d, "measured.log"), "w") as f:
        f.writelines(lines[warm:])
    events = kept(os.path.join(d, "measured.log"))
    answers = sum(1 for e in events if "cause" in e)
    if answers != CALLS * sum(LOADS):
        sys.exit(f"load-run: the log has {answers} answers, not the {CALLS * sum(LOADS)} calls sent")
    with open(OUT, "w") as f:
        for e in events:
            f.write(json.dumps(e, separators=(",", ":")) + "\n")
    rows = ["% Written by make load-run (scripts/load_run.py, clause selfhost.mcp.logic.usl); do not edit.",
            "\\begin{center}", "\\begin{tabular}{@{}rr@{}}", "\\toprule", "clients at once & calls per second they saw \\\\", "\\midrule"]
    rows += [f"{n} & {x:.0f} \\\\" for n, x in seen]
    rows += ["\\bottomrule", "\\end{tabular}", "\\end{center}"]
    with open(os.path.join(ROOT, "book", "generated", "load-run-clients.tex"), "w") as f:
        f.write("\n".join(rows) + "\n")
    print(f"ok: wrote {os.path.relpath(OUT, ROOT)}: {answers} calls at {len(LOADS)} concurrencies, and the clients' table")


if __name__ == "__main__":
    main()
