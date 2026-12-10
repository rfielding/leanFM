#!/usr/bin/env python3
"""A log file follows named protocols of a specification (clause selfhost.project.logs).

A project's make check writes a small run of its app's log and calls this, so the log is held to the
protocols themselves rather than to a copy of them in its tests. It asks the built leanfm-mcp over
stdio to check the log with session_conform once per protocol; each must conform with at least one
session.
Usage: log_conform.py --spec FILE --log FILE --protocol NAME [--protocol NAME ...]
       log_conform.py --self-test
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")


def conform(text, log, protocol):
    """session_conform's answer for one protocol."""
    reqs = [{"jsonrpc": "2.0", "id": 1, "method": "initialize",
             "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "log-conform", "version": "1"}}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/call",
             "params": {"name": "session_conform", "arguments": {
                 "lean": text, "log": log, "protocolName": protocol,
                 "limits": {"argumentBytes": 4 * 1024 * 1024, "logEvents": 100000}}}}]
    r = subprocess.run([BIN, "--stdio"], cwd=ROOT, input="\n".join(json.dumps(x) for x in reqs) + "\n",
                       capture_output=True, text=True, timeout=600)
    for line in r.stdout.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if j.get("id") == 2:
            return j.get("result", {}).get("structuredContent") or j
    sys.exit(f"log_conform: session_conform as {protocol} did not answer: {r.stderr[-500:]}")


def problems(text, log, protocols, say=print):
    """Each protocol the log does not follow, with why; the readings of those it does are said."""
    bad = []
    for protocol in protocols:
        r = conform(text, log, protocol)
        reading = r.get("reading") or r.get("reason") or json.dumps(r)[:300]
        if r.get("verdict") != "conforms" or " 0 sessions" in str(reading):
            bad.append(f"{protocol}: {r.get('verdict')}: {reading}")
        else:
            say(f"ok: {reading}")
    return bad


def self_test():
    spec = "protocol P (A, B) { r: Req from A to B; Ans from B to A cause r; }"
    ok = ('{"type":"leanFM","id":"e1","session":"s1","protocol":"P","from":"A","to":"B","label":"Req"}\n'
          '{"type":"leanFM","id":"e2","session":"s1","protocol":"P","from":"B","to":"A","label":"Ans","cause":"e1"}\n')
    stray = ok + '{"type":"leanFM","id":"e3","session":"s2","protocol":"P","from":"A","to":"B","label":"Other"}\n'
    assert problems(spec, ok, ["P"], say=lambda _: None) == [], "a conforming log passes"
    assert problems(spec, stray, ["P"], say=lambda _: None), "a label the protocol lacks fails"
    assert problems(spec, "", ["P"], say=lambda _: None), "a log with no session of the protocol fails"
    print("ok: log_conform passes a conforming log and fails a stray label or an empty log")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec")
    ap.add_argument("--log")
    ap.add_argument("--protocol", action="append", default=[])
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    if not os.path.exists(BIN):
        sys.exit("log_conform: build leanfm-mcp first (make build in the LeanFM root)")
    if a.self_test:
        return self_test()
    if not (a.spec and a.log and a.protocol):
        ap.error("--spec, --log and at least one --protocol are needed")
    bad = problems(open(a.spec).read(), open(a.log).read(), a.protocol)
    if bad:
        sys.exit("log_conform: the log does not follow its protocols:\n" + "\n".join(bad))


if __name__ == "__main__":
    main()
