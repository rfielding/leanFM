#!/usr/bin/env python3
"""Every LeanFM project answers the same make targets (clause selfhost.project.interface).

1. LeanFM's own Makefile, every projects/*/Makefile and a fresh project made by project_init (asked of
   leanfm-mcp over stdio, as an agent would) define help, deps, deps-install, deps-help, check, book,
   all and clean.
2. The fresh project, in a temporary root outside the checkout, with a planted missing program for a
   videos artifact: make videos stops before its recipe, naming the program, what it is for and its
   install commands; make all builds check, skips videos naming it and exits 0; STRICT=1 makes the
   skip fail; make deps exits non-zero naming videos; make deps-help writes .cache/deps/prompt.md
   below the root; a single quote in a _for value stops every target naming the variable; a wrong
   LEANFM stops with a message naming it; make check passes (its Kiro criterion proved).
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMMON = ["help", "deps", "deps-install", "deps-help", "check", "book", "all", "clean"]
failed = []


def expect(label, ok, detail=""):
    print(("ok: " if ok else "FAIL: ") + label + ("" if ok else f"\n{detail}"))
    if not ok:
        failed.append(label)


def targets(d):
    env = dict(os.environ, LEANFM_MAKE_LOCKED="1")
    p = subprocess.run(["make", "-C", d, "-pqn", "--no-print-directory"], capture_output=True, text=True, env=env, timeout=120)
    return set(re.findall(r"^([A-Za-z0-9_.%-]+):(?!=)", p.stdout, re.M))


def make(d, *args, env=None):
    e = dict(os.environ, **(env or {}))
    p = subprocess.run(["make", "-C", d, "--no-print-directory", *args], capture_output=True, text=True, env=e, timeout=900)
    return p.returncode, p.stdout + p.stderr


def init_script(name):
    exe = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")
    msgs = [{"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-06-18",
            "capabilities": {}, "clientInfo": {"name": "interface-check", "version": "1"}}},
            {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "project_init", "arguments": {"name": name, "agents": ["claude"]}}}]
    p = subprocess.run([exe, "--stdio", "--root", ROOT], input="".join(json.dumps(m) + "\n" for m in msgs),
                       capture_output=True, text=True, timeout=120)
    for line in p.stdout.splitlines():
        if line.startswith("{") and json.loads(line).get("id") == 1:
            return json.loads(line)["result"]["structuredContent"]["script"]
    raise SystemExit(f"FAIL: project_init gave no script: {p.stderr[-400:]}")


PLANT = """
ARTIFACTS := check videos
DEPS_videos += noffmpeg
DEP_noffmpeg_test := command -v leanfm-no-such-ffmpeg
DEP_noffmpeg_for := the videos
DEP_noffmpeg_apt := ffmpeg
DEP_noffmpeg_brew := ffmpeg
videos: need-videos
\ttouch videos-were-made
"""


def main():
    makefiles = [ROOT] + sorted(os.path.join(ROOT, "projects", p) for p in os.listdir(os.path.join(ROOT, "projects"))
                                if os.path.isfile(os.path.join(ROOT, "projects", p, "Makefile")))
    tmp = tempfile.mkdtemp(prefix="leanfm-interface-")
    try:
        root = os.path.join(tmp, "Iface")
        script = os.path.join(tmp, "init.sh")
        open(script, "w").write(init_script("Iface"))
        r = subprocess.run(["bash", script, root], capture_output=True, text=True, timeout=120)
        expect("project_init's script makes a fresh project with a Makefile", r.returncode == 0 and "wrote Makefile" in r.stdout, r.stdout + r.stderr)
        for d in makefiles + [root]:
            missing = [t for t in COMMON if t not in targets(d)]
            expect(f"{os.path.relpath(d, ROOT) if d.startswith(ROOT) else 'a fresh project'} answers every common target",
                   not missing, f"missing: {missing}")
        code, out = make(root, "check")
        expect("a fresh project's make check passes, its Kiro criterion and its OpenSpec scenario proved",
               code == 0 and "1 criteria, 1 proved; 0 findings" in out and "over Requests: 1 scenarios, 1 proved; 0 findings" in out
               and "passes session_check, kiro_check, openspec_check" in out, out)
        with open(os.path.join(root, "Makefile"), "a") as f:
            f.write(PLANT)
        code, out = make(root, "videos")
        expect("make videos stops before its recipe, naming the program, what it is for and how to install it",
               code != 0 and out.startswith("make videos stops before it starts") and "noffmpeg (the videos)" in out
               and "sudo apt-get install -y ffmpeg" in out and "brew install ffmpeg" in out and "make deps-install TARGET=videos" in out
               and not os.path.exists(os.path.join(root, "videos-were-made")), out)
        code, out = make(root, "all")
        expect("make all builds check, skips videos naming why, and exits 0",
               code == 0 and "skipped videos, since these programs are missing" in out and "built: check; skipped: videos" in out, out)
        code, out = make(root, "all", "STRICT=1")
        expect("make all STRICT=1 fails when it skips", code != 0, out)
        code, out = make(root, "deps")
        expect("make deps names the missing program and fails", code != 0 and "videos: missing" in out and "check: ok" in out, out)
        code, out = make(root, "deps-help", "TARGET=videos")
        prompt = os.path.join(root, ".cache", "deps", "prompt.md")
        expect("make deps-help writes its prompt below the project root",
               code == 0 and os.path.isfile(prompt) and "noffmpeg" in open(prompt).read() and "Ask before any command that needs sudo" in open(prompt).read(), out)
        with open(os.path.join(root, "Makefile"), "a") as f:
            f.write("DEP_noffmpeg_for := the project's videos\n")
        code, out = make(root, "check")
        expect("a single quote in a _for value stops every target, naming the variable",
               code != 0 and "DEP_noffmpeg_for contains a single quote" in out, out)
        code, out = make(root, "help", "LEANFM=/nonexistent/leanfm")
        expect("a wrong LEANFM stops with a message naming it", code != 0 and "LeanFM is not at /nonexistent/leanfm" in out, out)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print(f"{'ok' if not failed else 'FAIL'}: project interface: {len(failed)} failures")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
