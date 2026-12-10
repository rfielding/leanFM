#!/usr/bin/env python3
"""The simulated log follows the protocols it claims (make log-check, in make check).

Writes a small busy day with scripts/busy_log.py into a scratch file and asks the built leanfm-mcp,
over stdio, to check it with session_conform against spec/IslandUploads.leanfm, once as Upload and
once as Process. Each must conform with at least one session, so a field the simulator writes that
the protocol does not declare (or declares with another type) fails here, not first in the view.
Usage: log_check.py [--uploads N]
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PROJECT = os.path.dirname(HERE)
LEANFM = os.path.dirname(os.path.dirname(PROJECT))
BIN = os.path.join(LEANFM, ".lake", "build", "bin", "leanfm-mcp")
SPEC = os.path.join(PROJECT, "spec", "IslandUploads.leanfm")


def conform(text, log, protocol):
    reqs = [{"jsonrpc": "2.0", "id": 1, "method": "initialize",
             "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "log-check", "version": "1"}}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/call",
             "params": {"name": "session_conform", "arguments": {
                 "lean": text, "log": log, "protocolName": protocol,
                 "limits": {"argumentBytes": 4 * 1024 * 1024, "logEvents": 100000}}}}]
    r = subprocess.run([BIN, "--stdio"], cwd=LEANFM, input="\n".join(json.dumps(x) for x in reqs) + "\n",
                       capture_output=True, text=True, timeout=600)
    for line in r.stdout.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if j.get("id") == 2:
            return j.get("result", {}).get("structuredContent") or j
    sys.exit(f"log_check: session_conform as {protocol} did not answer: {r.stderr[-500:]}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--uploads", type=int, default=12)
    a = ap.parse_args()
    if not os.path.exists(BIN):
        sys.exit("log_check: build leanfm-mcp first (make build in the LeanFM root)")
    text = open(SPEC).read()
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "events.log")
        subprocess.run([sys.executable, "-I", os.path.join(HERE, "busy_log.py"), "--uploads", str(a.uploads), "--out", out],
                       check=True, capture_output=True)
        log = open(out).read()
    bad = []
    for protocol in ("Upload", "Process"):
        r = conform(text, log, protocol)
        reading = r.get("reading") or r.get("reason") or json.dumps(r)[:300]
        if r.get("verdict") != "conforms" or " 0 sessions" in str(reading):
            bad.append(f"{protocol}: {r.get('verdict')}: {reading}")
        else:
            print(f"ok: {reading}")
    if bad:
        sys.exit("log_check: the simulated log does not follow its protocols:\n" + "\n".join(bad))


if __name__ == "__main__":
    main()
