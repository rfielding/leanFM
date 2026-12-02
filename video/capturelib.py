"""Shared by the videos' captures (video/openspec, video/kiro): LeanFM served over stdio as a project's own
MCP configuration does (no make serve), each drawing turned into a PNG by the book's own converter, a
fresh project made by project_init's script in a temporary root and checked with its make check, and
the ratio test run into the video's own data directory, so the evidence of linear checking is measured
during the capture. Every helper stops the capture, naming what failed, instead of saving a partial
answer."""
import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")
RATIO = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-ctl-ratio")


def scrub(text):
    """A capture as saved: the checkout's absolute path as <LeanFM checkout> and the home directory as ~,
    so no committed capture carries this machine's paths (as hide_root keeps them out of the videos)."""
    return text.replace(ROOT, "<LeanFM checkout>").replace(os.path.expanduser("~"), "~")


def save(path, obj):
    """A capture written as JSON, scrubbed."""
    open(path, "w").write(scrub(json.dumps(obj, indent=1)))


def fail(msg):
    print(f"capture: {msg}")
    sys.exit(1)


def need_built():
    for need in (EXE, RATIO):
        if not os.access(need, os.X_OK):
            fail(f"{need} is not built; run make build and lake build leanfm-ctl-ratio")


def mcp(calls, client):
    """calls: (key, tool, arguments); answers by key: the text, and the structured body."""
    msgs = [{"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-06-18",
            "capabilities": {}, "clientInfo": {"name": client, "version": "1"}}},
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


def png(data, svg_text, name):
    """An SVG drawing as data/<name>.png, through scripts/svg_to_pdf.py and pdftoppm."""
    svg = os.path.join(data, f"{name}.svg")
    open(svg, "w").write(svg_text)
    subprocess.run(["python3", os.path.join(ROOT, "scripts", "svg_to_pdf.py"), svg], check=True, capture_output=True)
    subprocess.run(["pdftoppm", "-r", "144", "-png", "-singlefile", svg[:-4] + ".pdf", os.path.join(data, name)], check=True)
    os.remove(svg[:-4] + ".pdf")


def drawings(data, out, keys):
    """Each drawing answer's SVG saved as a PNG, and dropped from the saved answer."""
    for key in keys:
        png(data, out[key]["body"]["svg"], key)
        out[key]["body"].pop("svg", None)
        out[key]["body"].pop("diagram", None)


def fresh_project(init_answer, keep=()):
    """project_init's script run in a temporary root and the new project's make check; `keep` names files
    of the new project whose text to save. Stops when make check fails."""
    tmp = tempfile.mkdtemp(prefix="leanfm-video-")
    try:
        script = os.path.join(tmp, "init.sh")
        open(script, "w").write(init_answer["body"]["script"])
        root = os.path.join(tmp, "Fresh")
        made = subprocess.run(["bash", script, root], capture_output=True, text=True, timeout=120)
        check = subprocess.run(["make", "-C", root, "--no-print-directory", "check"], capture_output=True, text=True, timeout=900)
        init_answer["made"] = made.stdout
        init_answer["check"] = check.stdout + check.stderr
        init_answer["files"] = {f: open(os.path.join(root, f)).read() for f in keep if os.path.isfile(os.path.join(root, f))}
        init_answer["body"].pop("script", None)
        if check.returncode != 0:
            fail(f"the fresh project's make check failed:\n{check.stdout}{check.stderr}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def ratio(data):
    """The ratio test, measured now into data/, its charts as PNGs."""
    r = subprocess.run([RATIO, data + "/"], cwd=ROOT, capture_output=True, text=True, timeout=900)
    if r.returncode != 0:
        fail(f"the ratio test failed:\n{r.stdout}{r.stderr}")
    for name in ("ctl-ratio-scatter", "ctl-ratio-test"):
        png(data, open(os.path.join(data, f"{name}-dark.svg")).read(), name)
    for f in os.listdir(data):
        if f.startswith("ctl-ratio") and (f.endswith("-light.svg") or f.endswith(".tex")):
            os.remove(os.path.join(data, f))
    return {"text": r.stdout, "body": json.load(open(os.path.join(data, "ctl-ratio.json")))}
