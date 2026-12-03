#!/usr/bin/env python3
"""The workflow's EARS step, kept (clause selfhost.requirements.openspec.ears).

For LeanFM and every project under projects/ with an openspec directory, asks the built leanfm-mcp
for openspec_check's EARS and writes each main-spec area's to .kiro/specs/<area>/requirements.md, marked
as written by make ears. An open change is a proposal, not a requirement yet, so its EARS is not kept.

    python3 -I scripts/write_ears.py           # make ears: write them
    python3 -I scripts/write_ears.py --check   # make ears-check: fail naming a missing or stale file
    python3 -I scripts/write_ears.py --root projects/NAME [--check]   # one project alone (mk/project.mk)
    python3 -I scripts/write_ears.py --status  # make specs-status: each project's scenarios, proved, questions
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")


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


def external(root):
    """A project outside the checkout, from its manifest: (name, root, protocol file, None)."""
    m = json.load(open(os.path.join(root, "manifest.json")))
    name = m.get("display_name") or os.path.basename(os.path.abspath(root))
    return (name, os.path.abspath(root), m.get("protocol") or os.path.join("spec", name + ".leanfm"), None)


def ears_of(name, file, protocol, root=None):
    args = {"project": name, "file": file}
    if protocol:
        args["protocolName"] = protocol
    reqs = [{"jsonrpc": "2.0", "id": 1, "method": "initialize",
             "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "write-ears", "version": "1"}}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "openspec_check", "arguments": args}}]
    extra = ["--project", root] if root else []
    r = subprocess.run([BIN, "--stdio"] + extra, cwd=ROOT, input="\n".join(json.dumps(x) for x in reqs) + "\n",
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
    ears = [(e["feature"], e["requirementsMd"]) for e in body.get("ears", []) if e["feature"] in areas]
    crit = [c for sp in body.get("specs", []) for c in sp.get("criteria", [])]
    counts = (len(crit), sum(c.get("verdict") == "proved" for c in crit), sum(c.get("verdict") == "sorry" for c in crit),
              len(body.get("questions", [])), len(body.get("findings", [])))
    # the agenda's text is openspec_check's (OpenSpec.agendaMd), so make ears and project_init write the same
    return ears, body.get("agenda", ""), counts


def table(rows):
    """book/generated/openspec-projects.tex: each project's main-spec scenarios as openspec_check decides them."""
    out = ["% Written by make ears from openspec_check over each project's openspec/ (clause selfhost.requirements.openspec.ears); do not edit.",
           "\\begin{center}", "\\begin{tabular}{@{}lrrrrr@{}}", "\\toprule",
           "project & scenarios & proved & sorry & questions & findings \\\\", "\\midrule"]
    out += [f"{n} & {a} & {b} & {c} & {d} & {e} \\\\" for n, (a, b, c, d, e) in rows]
    out += ["\\bottomrule", "\\end{tabular}", "\\end{center}"]
    return "\n".join(out) + "\n"


def main(check, only=None):
    if not os.path.isfile(BIN):
        sys.exit("write_ears: build leanfm-mcp first (lake build leanfm-mcp)")
    stale, written, rows, kept = [], 0, [], []
    chosen = [p for p in projects() if only is None or os.path.realpath(p[1]) == os.path.realpath(only)]
    outside = None
    if only is not None and not chosen:
        if not os.path.isfile(os.path.join(only, "manifest.json")) or not os.path.isdir(os.path.join(only, "openspec")):
            sys.exit(f"write_ears: {only} is no LeanFM project with an openspec directory")
        chosen, outside = [external(only)], os.path.abspath(only)
    for name, root, file, protocol in chosen:
        ears, questions, counts = ears_of(name, file, protocol, outside)
        rows.append((name, counts))
        # openspec_check's text carries the mark (Ears.keptEars), so make ears and project_init write the same
        kept += [(os.path.join(root, ".kiro", "specs", area, "requirements.md"), md) for area, md in ears]
        kept.append((os.path.join(root, "reports", "open-questions.md"), questions))
    if only is None:
        # the book's table needs every project; one project alone leaves it be
        kept.append((os.path.join(ROOT, "book", "generated", "openspec-projects.tex"), table(rows)))
    for path, text in kept:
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


def status():
    """make specs-status: one line per project, from the same openspec_check calls, writing nothing."""
    if not os.path.isfile(BIN):
        sys.exit("write_ears: build leanfm-mcp first (lake build leanfm-mcp)")
    for name, root, file, protocol in projects():
        _, _, (n, proved, sorry, questions, findings) = ears_of(name, file, protocol)
        print(f"{name}: {n} scenarios, {proved} proved, {sorry} sorry, {questions} questions, {findings} findings"
              f" (open questions: {os.path.relpath(os.path.join(root, 'reports', 'open-questions.md'), ROOT)})")


if __name__ == "__main__":
    argv = sys.argv[1:]
    if "--status" in argv:
        status()
        sys.exit(0)
    main("--check" in argv, argv[argv.index("--root") + 1] if "--root" in argv else None)
