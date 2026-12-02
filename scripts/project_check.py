#!/usr/bin/env python3
"""make check in a LeanFM project (clause selfhost.project.interface).

Run from the project root as `python3 LEANFM/scripts/project_check.py LEANFM`. Serves the project over
stdio exactly as its MCP configuration does (leanfm-mcp --stdio --root LEANFM --project .) and runs,
in order, session_check over the manifest's protocol, kiro_check over .kiro/specs and openspec_check
over openspec/ when they exist. Prints each tool's reading; exits 1 at the first refusal or finding,
naming the tool, so the error is the one that matters, not a later one it caused.
"""
import json
import os
import subprocess
import sys


def fail(msg):
    print(f"make check: {msg}")
    sys.exit(1)


def main():
    if len(sys.argv) != 2:
        fail("usage: project_check.py LEANFM (the LeanFM checkout)")
    leanfm = os.path.abspath(sys.argv[1])
    exe = os.path.join(leanfm, ".lake", "build", "bin", "leanfm-mcp")
    if not os.access(exe, os.X_OK):
        fail(f"LeanFM's server is not built at {exe}; run make -C {leanfm} build")
    if not os.path.isfile("manifest.json"):
        fail(f"{os.getcwd()} has no manifest.json; run make check from the project root")
    try:
        manifest = json.load(open("manifest.json"))
    except ValueError as e:
        fail(f"manifest.json is not JSON: {e}")
    name = manifest.get("display_name") or os.path.basename(os.getcwd())
    protocol = manifest.get("protocol")
    if not protocol or not os.path.isfile(protocol):
        fail(f"manifest.json names protocol {protocol!r}, which is not a file in {os.getcwd()}")
    calls = [("session_check", {"project": name, "file": protocol})]
    if os.path.isdir(".kiro/specs"):
        calls.append(("kiro_check", {"project": name, "file": protocol}))
    if os.path.isdir("openspec"):
        calls.append(("openspec_check", {"project": name, "file": protocol}))
    msgs = [{"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-06-18",
            "capabilities": {}, "clientInfo": {"name": "project-check", "version": "1"}}},
            {"jsonrpc": "2.0", "method": "notifications/initialized"}]
    msgs += [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": n, "arguments": a}}
             for i, (n, a) in enumerate(calls, 1)]
    p = subprocess.run([exe, "--stdio", "--root", leanfm, "--project", "."], input="".join(json.dumps(m) + "\n" for m in msgs),
                       capture_output=True, text=True, timeout=900)
    replies = {}
    for line in p.stdout.splitlines():
        if line.startswith("{"):
            r = json.loads(line)
            replies[r.get("id")] = r
    if p.returncode != 0 and not replies.get(1):
        fail(f"leanfm-mcp stopped at startup: {p.stderr.strip()[-500:]}")
    for i, (tool, _) in enumerate(calls, 1):
        r = replies.get(i, {})
        if "error" in r:
            fail(f"{tool} refused: {r['error'].get('message')}")
        res = r.get("result") or {}
        text = "".join(c.get("text", "") for c in res.get("content", []))
        verdict = (res.get("structuredContent") or {}).get("verdict")
        print(text.strip())
        if res.get("isError") or verdict not in ("ok", "consistent"):
            fail(f"{tool} found problems (verdict {verdict}); fix them before anything else")
    # the pipeline's order, when the project declares one (selfhost.build.pipeline)
    if os.path.exists("pipeline.json"):
        r = subprocess.run([sys.executable, "-I", os.path.join(leanfm, "scripts", "pipeline_order_check.py"), "--root", "."],
                           capture_output=True, text=True)
        print((r.stdout + r.stderr).strip())
        if r.returncode != 0:
            fail("the pipeline's order is broken: revisit the later stage's files")
        calls = calls + [("pipeline_order_check", None)]
    print(f"make check: {name} passes {', '.join(t for t, _ in calls)}")


if __name__ == "__main__":
    main()
