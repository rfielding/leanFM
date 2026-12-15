#!/usr/bin/env python3
"""Check a program's log against its protocol with LeanFM's MCP server, started over standard input and output.

    python3 examples/vibecode/conform.py examples/vibecode/lending/Lending.protocol log.json
    python3 lending.py --bug | python3 ../conform.py Lending.protocol -

Prints the verdict and each session's first problem; exits 0 when every session conforms, 1 when
one breaks the protocol, 2 when the request itself fails. The server is this checkout's
.lake/build/bin/leanfm-mcp --stdio, started for the one request; nothing is sent anywhere else.
"""

import json
import os
import sys
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
EXE = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")


def main():
    if len(sys.argv) < 3:
        print(__doc__.strip().splitlines()[2].strip(), file=sys.stderr)
        return 2
    protocol_path, log_path = sys.argv[1], sys.argv[2]
    allow_incomplete = "--incomplete" in sys.argv[3:]
    with open(protocol_path) as f:
        lean = f.read()
    events = json.load(sys.stdin if log_path == "-" else open(log_path))
    request = {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
               "params": {"name": "session_conform",
                          "arguments": {"lean": lean, "events": events,
                                        "allowIncomplete": allow_incomplete}}}
    try:
        p = subprocess.run([EXE, "--stdio", "--root", ROOT], input=json.dumps(request) + "\n",
                           capture_output=True, text=True, timeout=120)
        reply = json.loads(p.stdout.splitlines()[0])
    except (OSError, IndexError, ValueError, subprocess.TimeoutExpired) as e:
        print(f"could not run {EXE} --stdio: {e}", file=sys.stderr)
        print("build it with: lake build leanfm-mcp", file=sys.stderr)
        return 2
    result = reply.get("result") or {}
    content = result.get("structuredContent")
    if result.get("isError") or not content:
        text = " ".join(c.get("text", "") for c in result.get("content", []))
        print(text or json.dumps(reply.get("error", reply)), file=sys.stderr)
        return 2
    print(f"{content['verdict']}: {content['reading']}")
    for issue in content.get("issues", []):
        print(f"  {issue}")
    return 0 if content["verdict"] == "conforms" else 1


if __name__ == "__main__":
    sys.exit(main())
