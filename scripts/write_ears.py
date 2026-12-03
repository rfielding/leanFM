#!/usr/bin/env python3
"""The workflow's EARS step, kept (clause selfhost.requirements.openspec.ears).

For LeanFM and every project under projects/ with an openspec directory, asks the built leanfm-mcp
for openspec_check's EARS and writes each main-spec area's to .kiro/specs/<area>/requirements.md, marked
as written by make ears. An open change is a proposal, not a requirement yet, so its EARS is not kept.

    python3 -I scripts/write_ears.py           # make ears: write them
    python3 -I scripts/write_ears.py --check   # make ears-check: fail naming a missing or stale file
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")


def mark(area):
    return (f"<!-- Written by make ears from openspec/specs/{area}/spec.md through openspec_check; do not edit: "
            f"change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->\n")


def projects():
    """(project name, its root, the protocol file openspec_check decides over, protocolName or None)."""
    out = [("LeanFM", ROOT, "LeanFM/LLMGenerated/LeanFM.leanfm", "McpCall")]
    pdir = os.path.join(ROOT, "projects")
    for name in sorted(os.listdir(pdir)):
        root = os.path.join(pdir, name)
        spec = os.path.join("spec", name + ".leanfm")
        if os.path.isdir(os.path.join(root, "openspec")) and os.path.isfile(os.path.join(root, spec)):
            out.append((name, root, spec, None))
    return out


def ears_of(name, file, protocol):
    args = {"project": name, "file": file}
    if protocol:
        args["protocolName"] = protocol
    reqs = [{"jsonrpc": "2.0", "id": 1, "method": "initialize",
             "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "write-ears", "version": "1"}}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "openspec_check", "arguments": args}}]
    r = subprocess.run([BIN, "--stdio"], cwd=ROOT, input="\n".join(json.dumps(x) for x in reqs) + "\n",
                       capture_output=True, text=True, timeout=600)
    answer = None
    for line in r.stdout.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if j.get("id") == 2:
            answer = j
    if answer is None or "result" not in answer:
        sys.exit(f"write_ears: openspec_check over {name} did not answer: {r.stderr[-500:]}")
    body = answer["result"].get("structuredContent", {})
    areas = {s["feature"] for s in body.get("specs", [])}
    return [(e["feature"], e["requirementsMd"]) for e in body.get("ears", []) if e["feature"] in areas]


def main(check):
    if not os.path.isfile(BIN):
        sys.exit("write_ears: build leanfm-mcp first (lake build leanfm-mcp)")
    stale, written = [], 0
    for name, root, file, protocol in projects():
        for area, md in ears_of(name, file, protocol):
            path = os.path.join(root, ".kiro", "specs", area, "requirements.md")
            text = mark(area) + md
            old = open(path).read() if os.path.isfile(path) else None
            if old == text:
                continue
            if check:
                stale.append(os.path.relpath(path, ROOT))
            else:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                open(path, "w").write(text)
                written += 1
    if check:
        if stale:
            sys.exit("ears-check: the kept EARS differs from openspec_check's; run make ears:\n  " + "\n  ".join(stale))
        print("ok: every project's kept EARS is what openspec_check writes")
    else:
        print(f"ok: wrote {written} EARS file{'' if written == 1 else 's'}")


if __name__ == "__main__":
    main("--check" in sys.argv[1:])
