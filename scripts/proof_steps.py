#!/usr/bin/env python3
"""make proof-steps FILE=<path> (clause selfhost.mcp.proof-view, decision proof-view).

Records a Lean file's proofs tactic by tactic for the proof view. It finds the Lake project root
holding FILE (the nearest directory upward with lakefile.toml or lakefile.lean), runs
tools/proof-steps/Extract.lean there with that project's own toolchain (lake env lean --run),
memory capped, and writes beside each other

    <root>/.cache/proof-steps/<FILE relative to root>.json   what proof_view reads
    <root>/.cache/proof-steps/<FILE relative to root>.html   the view with the steps embedded

so every output stays below the project's own root. OUT=<dir> writes into <dir> instead of
<root>/.cache/proof-steps, and LAKE_ROOT=<dir> elaborates a file that is in no Lake project with
that project's toolchain and packages (OUT is then required). It stops at the first assumption that fails and names it: FILE is not a
.lean file, no Lake root holds it, the extractor printed no steps. Lean's error messages are kept in
the JSON (messages) with the steps it could record.

    python3 -I scripts/proof_steps.py FILE [OUT] [--memory=8G] [--lake=DIR]
    python3 -I scripts/proof_steps.py --self-test
"""
import datetime
import json
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXTRACTOR = os.path.join(ROOT, "tools", "proof-steps", "Extract.lean")
VIEW = os.path.join(ROOT, "LeanFM", "ProofView.html")
SLOT = '<script type="application/json" id="proof-data"></script>'
POLICY = ("default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; "
          "connect-src 'none'; base-uri 'none'; form-action 'none'")


def fail(text):
    print(f"proof-steps: {text}", file=sys.stderr)
    sys.exit(1)


def lake_root(path):
    """The nearest directory above path holding lakefile.toml or lakefile.lean, else None."""
    d = os.path.dirname(path)
    while True:
        if os.path.isfile(os.path.join(d, "lakefile.toml")) or os.path.isfile(os.path.join(d, "lakefile.lean")):
            return d
        up = os.path.dirname(d)
        if up == d:
            return None
        d = up


def memory_scope(memory):
    """systemd-run's memory cap when it works here (as make test caps itself), else nothing."""
    if memory in ("", "0") or not shutil.which("systemd-run"):
        return []
    probe = subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "true"], capture_output=True)
    if probe.returncode != 0:
        return []
    return ["systemd-run", "--user", "--scope", "--quiet", "-p", f"MemoryMax={memory}", "-p", "MemorySwapMax=0"]


def page(data):
    """The proof view with the steps embedded: JSON in a data block, every < escaped so no text in a
    goal can end the block, and the view's own policy at the start of its head."""
    html = open(VIEW, encoding="utf-8").read()
    if SLOT not in html:
        fail(f"{VIEW} has no data block {SLOT}")
    blob = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    html = html.replace(SLOT, SLOT.replace("></script>", ">" + blob + "</script>"), 1)
    return html.replace("<head>", f'<head>\n<meta http-equiv="Content-Security-Policy" content="{POLICY}">', 1)


def record(file, out=None, memory="8G", timeout=1800, lake=None):
    if not file.endswith(".lean"):
        fail(f"FILE must be a .lean file, not {file}")
    if not os.path.isfile(file):
        fail(f"FILE {file} does not exist")
    real = os.path.realpath(file)
    root = lake_root(real)
    if lake:
        # LAKE_ROOT=dir: elaborate in that Lake project (a file outside every project, with its imports)
        root = os.path.realpath(lake)
        if lake_root(os.path.join(root, "x")) != root:
            fail(f"LAKE_ROOT {lake} has no lakefile.toml or lakefile.lean")
        if not out:
            fail("LAKE_ROOT names a project the file is not in, so OUT=dir must say where to write")
    if root is None:
        fail(f"no Lake project root (a directory with lakefile.toml or lakefile.lean) holds {real}")
    rel = os.path.relpath(real, root) if real.startswith(root + os.sep) else os.path.basename(real)
    cmd = memory_scope(memory) + ["lake", "env", "lean", "--run", EXTRACTOR, real]
    print(f"proof-steps: elaborating {rel} in {root} (memory {memory or 'not capped'})", flush=True)
    try:
        r = subprocess.run(cmd, cwd=root, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        fail(f"elaborating {rel} took longer than {timeout} s")
    try:
        data = json.loads(r.stdout.strip().splitlines()[-1]) if r.stdout.strip() else None
    except json.JSONDecodeError:
        data = None
    if not isinstance(data, dict) or "declarations" not in data:
        fail(f"the extractor printed no steps for {rel} (exit {r.returncode}): {r.stderr.strip()[-2000:]}")
    data["file"] = rel
    data["generated"] = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    base = out if out else os.path.join(root, ".cache", "proof-steps")
    target = os.path.join(base, rel)
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target + ".json", "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False)
    with open(target + ".html", "w", encoding="utf-8") as f:
        f.write(page(data))
    steps = sum(len(d.get("steps", [])) for d in data["declarations"])
    errors = sum(1 for m in data.get("messages", []) if m.get("severity") == "error")
    print(f"proof-steps: {len(data['declarations'])} declarations, {steps} steps, {errors} errors")
    print(f"proof-steps: wrote {target}.json and {target}.html")
    return target


def self_test():
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "a", "b"))
        open(os.path.join(d, "lakefile.toml"), "w").close()
        assert lake_root(os.path.join(d, "a", "b", "X.lean")) == d
    # a goal holding </script> cannot end the data block
    html = page({"declarations": [{"name": "x", "statement": ["⊢ a </script><b>"]}]})
    blob = html.split('id="proof-data">', 1)[1].split("</script>", 1)[0]
    assert "<" not in blob and json.loads(blob)["declarations"][0]["statement"][0] == "⊢ a </script><b>"
    assert "Content-Security-Policy" in html
    print("ok: proof_steps self-test")


def main():
    args = sys.argv[1:]
    if args == ["--self-test"]:
        return self_test()
    opt = lambda k, d: next((a.split("=", 1)[1] for a in args if a.startswith(k + "=")), d)
    memory, lake = opt("--memory", "8G"), opt("--lake", "")
    args = [a for a in args if not a.startswith("--")]
    if not args or not args[0]:
        fail("usage: make proof-steps FILE=path/to/File.lean [OUT=dir] [PROOF_MEMORY=8G]")
    record(args[0], args[1] if len(args) > 1 and args[1] else None, memory, lake=lake or None)


if __name__ == "__main__":
    main()
