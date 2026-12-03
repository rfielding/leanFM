#!/usr/bin/env python3
"""The generated skeletons carry and check versions (clause selfhost.session.skeleton-versions).

Asks the built leanfm-mcp for the Python skeleton of a protocol with two versions, imports it from a
scratch directory under .cache, and runs it: a message the client sends carries the protocol and its
version and is received; the same message claiming a version the module does not accept, or another
protocol, is refused with ProtocolError; negotiate answers as Versions.negotiate. The TypeScript
skeleton is checked to stamp and check the same way. Writes only below .cache/.

    python3 -I scripts/skeleton_versions_check.py
"""
import importlib.util
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")
TEXT = ("protocol Lookup (Client, Server) version 1 { q: Get from Client to Server; Found from Server to Client cause q; }\n"
        "protocol Lookup (Client, Server) version 2 { q: Get from Client to Server; choice { Found from Server to Client cause q; } "
        "or { Missing from Server to Client cause q; } }\n")


def skeleton(language, text=TEXT):
    reqs = [{"jsonrpc": "2.0", "id": 1, "method": "initialize",
             "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "skeleton-versions", "version": "1"}}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/call",
             "params": {"name": "session_skeleton", "arguments": {"lean": text, "language": language}}}]
    r = subprocess.run([BIN, "--stdio"], cwd=ROOT, input="\n".join(json.dumps(x) for x in reqs) + "\n",
                       capture_output=True, text=True, timeout=300)
    for line in r.stdout.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if j.get("id") == 2:
            body = j.get("result", {}).get("structuredContent", {})
            if "code" in body:
                return body["code"]
            sys.exit(f"FAIL: session_skeleton {language} gave no code: {line[:400]}")
    sys.exit(f"FAIL: session_skeleton {language} did not answer: {r.stderr[-400:]}")


def main():
    if not os.path.isfile(BIN):
        sys.exit("skeleton_versions_check: build leanfm-mcp first (lake build leanfm-mcp)")
    d = os.path.join(ROOT, ".cache", "skeleton-versions")
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "lookup.py")
    open(path, "w").write(skeleton("python"))
    spec = importlib.util.spec_from_file_location("lookup", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.PROTOCOL == "Lookup" and mod.VERSION == 2 and mod.ACCEPTS == [1, 2], (mod.PROTOCOL, mod.VERSION, mod.ACCEPTS)
    print("ok: the Python skeleton states PROTOCOL Lookup, VERSION 2 and ACCEPTS [1, 2]")
    sent = []
    client = mod.client("s1", sent.append)
    client.send_get()
    msg = sent[0]
    assert msg["protocol"] == "Lookup" and msg["version"] == 2, msg
    print("ok: a sent message carries protocol Lookup and version 2")
    server = mod.server("s1", lambda m: None)
    server.receive(dict(msg))
    print("ok: the server receives it")
    for bad, why in [(dict(msg, version=3), "version 3"), (dict(msg, protocol="Other"), "protocol Other"),
                     ({k: v for k, v in msg.items() if k != "version"}, "no version")]:
        try:
            mod.server("s1", lambda m: None).receive(bad)
        except mod.ProtocolError as e:
            print(f"ok: a message with {why} is refused: {e}")
        else:
            sys.exit(f"FAIL: a message with {why} was handed to role code")
    old = dict(msg, version=1)
    mod.server("s1", lambda m: None).receive(old)
    print("ok: a message of version 1, which version 2 accepts, is received")
    assert mod.negotiate([1, 2, 3]) == 2 and mod.negotiate([1]) == 1 and mod.negotiate([7]) is None
    print("ok: negotiate answers the highest version both accept, or None")
    # an unversioned protocol's events carry its name and no version
    plain_path = os.path.join(d, "plain.py")
    open(plain_path, "w").write(skeleton("python", "protocol Plain (A, B) { p: Ping from A to B; Pong from B to A cause p; }\n"))
    spec = importlib.util.spec_from_file_location("plain", plain_path)
    plain = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(plain)
    out = []
    plain.a("s1", out.append).send_ping()
    assert plain.VERSION == 0 and out[0]["protocol"] == "Plain" and "version" not in out[0], out[0]
    print("ok: an unversioned protocol's events carry its name and no version")
    ts = skeleton("typescript")
    for needle in ['export const PROTOCOL = "Lookup";', "export const VERSION: number = 2;", "export const ACCEPTS: number[] = [1, 2];",
                   "stamp(event);", "checkVersion(msg);", "export function negotiate(theirs: number[])"]:
        assert needle in ts, needle
    print("ok: the TypeScript skeleton states the same and stamps and checks every message")


if __name__ == "__main__":
    main()
