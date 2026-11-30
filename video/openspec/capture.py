"""Capture the OpenSpec video's material, for real (clause selfhost.video.openspec).

Serves LeanFM over stdio exactly as a project's own MCP configuration does (leanfm-mcp --stdio), so no
make serve is needed, and saves each tool's real answer to data/*.json and each drawing, in the dark
theme, to data/*.png: openspec_check on the shop example (structure alone), on the orders example with
its protocol (scenarios decided), with the Shop as the system (the game), and on LeanFM's own openspec/;
openspec_diagram of a counterexample, of an open change's trace and of the Shop's fix struck through. It
then runs project_init's script in a temporary root and the new project's make check, and runs the
ratio test (leanfm-ctl-ratio) into data/, so the linear-scaling evidence is measured on this machine
during the capture. Usage: capture.py
"""
import glob
import json
import os
import shutil
import subprocess
import sys
import tempfile

D = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(D))
DATA = os.path.join(D, "data")
EXE = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")
RATIO = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-ctl-ratio")
ORDERS = {"dir": "examples/openspec-orders/openspec", "file": "examples/sessions/PlaceOrder.leanfm"}

CALLS = [
    ("shop", "openspec_check", {"dir": "examples/openspec-shop/openspec"}),
    ("orders", "openspec_check", ORDERS),
    ("cx", "openspec_diagram", dict(ORDERS, criterion="4.1", theme="dark")),
    ("change", "openspec_diagram", dict(ORDERS, change="add-refunds", view="trace", theme="dark")),
    ("game", "openspec_check", dict(ORDERS, system=["Shop"])),
    ("fix", "openspec_diagram", dict(ORDERS, criterion="1.1", system=["Shop"], theme="dark")),
    ("own", "openspec_check", {"file": "LeanFM/LLMGenerated/LeanFM.leanfm", "protocolName": "McpCall"}),
    ("init", "project_init", {"name": "Fresh", "agents": ["claude"]}),
]


def fail(msg):
    print(f"capture: {msg}")
    sys.exit(1)


def mcp(calls):
    msgs = [{"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-06-18",
            "capabilities": {}, "clientInfo": {"name": "video-openspec", "version": "1"}}},
            {"jsonrpc": "2.0", "method": "notifications/initialized"}]
    msgs += [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": n, "arguments": a}}
             for i, (_, n, a) in enumerate(calls, 1)]
    p = subprocess.run([EXE, "--stdio", "--root", ROOT], cwd=ROOT, input="".join(json.dumps(m) + "\n" for m in msgs),
                       capture_output=True, text=True, timeout=900)
    replies = {}
    for line in p.stdout.splitlines():
        if line.startswith("{"):
            r = json.loads(line)
            replies[r.get("id")] = r
    out = {}
    for i, (key, name, _) in enumerate(calls, 1):
        res = (replies.get(i) or {}).get("result")
        if not res or res.get("isError"):
            fail(f"{name} for {key} gave no answer: {json.dumps(replies.get(i))[:300]}")
        out[key] = {"tool": name, "text": "".join(c.get("text", "") for c in res.get("content", [])),
                    "body": res.get("structuredContent") or {}}
    return out


def png(svg_text, name):
    """An SVG drawing as a PNG, through the book's own converter (svg_to_pdf.py) and pdftoppm."""
    svg = os.path.join(DATA, f"{name}.svg")
    open(svg, "w").write(svg_text)
    subprocess.run(["python3", os.path.join(ROOT, "scripts", "svg_to_pdf.py"), svg], check=True, capture_output=True)
    subprocess.run(["pdftoppm", "-r", "144", "-png", "-singlefile", svg[:-4] + ".pdf", os.path.join(DATA, name)], check=True)


def main():
    for need in (EXE, RATIO):
        if not os.access(need, os.X_OK):
            fail(f"{need} is not built; run make build and lake build leanfm-ctl-ratio")
    os.makedirs(DATA, exist_ok=True)
    out = mcp(CALLS)
    for key in ("cx", "change", "fix"):
        png(out[key]["body"]["svg"], key)
        out[key]["body"].pop("svg", None)
        out[key]["body"].pop("diagram", None)
    # a fresh project, made by project_init's own script, and its make check
    tmp = tempfile.mkdtemp(prefix="leanfm-video-")
    try:
        script = os.path.join(tmp, "init.sh")
        open(script, "w").write(out["init"]["body"]["script"])
        root = os.path.join(tmp, "Fresh")
        made = subprocess.run(["bash", script, root], capture_output=True, text=True, timeout=120)
        check = subprocess.run(["make", "-C", root, "--no-print-directory", "check"], capture_output=True, text=True, timeout=900)
        out["init"]["made"] = made.stdout
        out["init"]["check"] = check.stdout + check.stderr
        out["init"]["checkExit"] = check.returncode
        out["init"]["body"].pop("script", None)
        if check.returncode != 0:
            fail(f"the fresh project's make check failed:\n{check.stdout}{check.stderr}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    # the ratio test, measured now, into data/
    ratio = subprocess.run([RATIO, DATA + "/"], cwd=ROOT, capture_output=True, text=True, timeout=900)
    if ratio.returncode != 0:
        fail(f"the ratio test failed:\n{ratio.stdout}{ratio.stderr}")
    out["ratio"] = {"text": ratio.stdout, "body": json.load(open(os.path.join(DATA, "ctl-ratio.json")))}
    for name in ("ctl-ratio-scatter", "ctl-ratio-test"):
        png(open(os.path.join(DATA, f"{name}-dark.svg")).read(), name)
    json.dump(out, open(os.path.join(DATA, "capture.json"), "w"), indent=1)
    for f in glob.glob(os.path.join(DATA, "*.pdf")) + glob.glob(os.path.join(DATA, "*-light.svg")):
        os.remove(f)
    print(f"captured {len(CALLS)} tool answers, a fresh project's make check and the ratio test into {DATA}")


if __name__ == "__main__":
    main()
