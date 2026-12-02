#!/usr/bin/env python3
"""Read-only checks of the current server, with no legacy password or user key.

Requirement refs: selfhost.mcp.readonly, selfhost.server.mcp-only.
"""
import json
import base64
import sys
import urllib.error
import urllib.request

import os
import socket
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SERVER = None
if len(sys.argv) > 1:
    BASE = sys.argv[1].rstrip("/")  # a running server (make http-check)
else:
    # no address: a leanfm-server of its own on a spare port, stopped at the end (make test)
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
    SERVER = subprocess.Popen([os.path.join(ROOT, ".lake", "build", "bin", "leanfm-server")], cwd=ROOT,
                              env={**os.environ, "LEANFM_PORT": str(port)}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    BASE = f"http://127.0.0.1:{port}"
    # ready when it says so: its own listening line, not a poll
    t0 = time.monotonic()
    while not SERVER.stdout.readline().startswith("LeanFM server listening"):
        if SERVER.poll() is not None or time.monotonic() - t0 > 60:
            sys.exit("http_smoke: leanfm-server did not start listening")


def request(path, payload=None):
    headers = {"Content-Type": "application/json"} if payload is not None else {}
    req = urllib.request.Request(BASE + path, data=None if payload is None else json.dumps(payload).encode(), headers=headers)
    try:
        result = urllib.request.urlopen(req, timeout=10)
    except urllib.error.HTTPError as error:
        result = error
    with result:
        return result.status, result.read().decode()


assert request("/health") == (200, "ok\n")
assert request("/")[0] == 404, "the server answered a path it does not serve"
for path, expected in [
    ("requirements-reference", "# LeanFM requirement language reference"),
    ("implementation-reference", "# LeanFM implementation language reference"),
]:
    status, body = request("/tools/leanfm-language/" + path)
    assert status == 200 and body.startswith(expected), (path, status)
status, body = request("/tools/requirements/interrogation")
assert status == 200 and body.startswith("LeanFM requirements interrogation checklist")
for method in ["initialize", "resources/list", "tools/list"]:
    status, body = request("/mcp", {"jsonrpc": "2.0", "id": 1, "method": method,
                                  "params": {"protocolVersion": "2025-06-18", "capabilities": {},
                                             "clientInfo": {"name": "http-check", "version": "1"}} if method == "initialize" else {}})
    assert status == 200 and "result" in json.loads(body), (method, status, body)
status, body = request("/mcp", {"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                              "params": {"name": "validate_generated_artifacts", "arguments": {}}})
assert status == 200 and "ok: all generated requirements" in body and "ok: generated implementation" in body
status, body = request("/mcp", {"jsonrpc": "2.0", "id": 3, "method": "resources/read",
                              "params": {"uri": "leanfm://project/book/main.pdf"}})
assert status == 200
book = base64.b64decode(json.loads(body)["result"]["contents"][0]["blob"], validate=True)
assert book.startswith(b"%PDF") and b"%%EOF" in book[-1024:]
assert request("/health") == (200, "ok\n"), "MCP book read stopped the service"
print("ok: live health, live language references and read-only MCP validation; / is not served")
if SERVER:
    SERVER.kill(); SERVER.wait()
