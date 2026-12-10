#!/usr/bin/env python3
"""Check a project's handler bindings (clause selfhost.session.handler-binding).

A protocol message may name the Lean function its receiving role handles it with:
`m: PlayMove from Person to Server handled by GoServer.Board.onPlayMove;`. Elaborated alone, the
protocol file records a binding whose function it cannot see. This check elaborates the files
that define the handlers first and the protocol file after them, as one Lean file under the
project's own .cache/handler-check/, so every binding resolves and is type-checked against its
message and replies; it ends with `#check_handlers`, which refuses any binding still unresolved,
and `#write_handler_machines`, which writes the machines the handlers' files define (each a
`List LeanFM.Session.MachineView`) to the project's reports/handler-machines.json for the protocol
view (clause selfhost.mcp.protocol-view.handler-machine); a project defining none has no report.

Usage, from the LeanFM root:
  python3 scripts/handler_check.py <project-dir> <protocol.lean> <handler.lean>...
Paths after the project directory are relative to it and must stay inside it.
"""
import json
import os
import re
import subprocess
import sys


def inside(root: str, rel: str, who: str = "handler check") -> str:
    path = os.path.realpath(os.path.join(root, rel))
    if os.path.commonpath([root, path]) != root:
        sys.exit(f"{who}: {rel} is outside the project {root}")
    if not os.path.isfile(path):
        sys.exit(f"{who}: {rel} does not exist in {root}")
    return path


def built_roots(root: str) -> set:
    """The modules the project's own lakefile.toml builds (its lean_lib roots): lake elaborates each
    once and keeps it, so a check imports them rather than pasting their text in again."""
    try:
        text = open(os.path.join(root, "lakefile.toml"), encoding="utf-8").read()
    except OSError:
        return set()
    out = set()
    for m in re.finditer(r"^roots\s*=\s*\[([^\]]*)\]", text, re.M):
        out |= set(re.findall(r'"([A-Za-z0-9_.]+)"', m.group(1)))
    return out


def module_of(root: str, path: str) -> str:
    return os.path.relpath(path, root)[:-len(".lean")].replace(os.sep, ".")


def assemble(root: str, protocol: str, handlers: list, imports: list):
    """The check's imports and pasted parts, and the lake command that elaborates it: a handler file
    the project's lakefile builds is imported (built first, through the project's lake), every other
    file and the protocol pasted in that order."""
    roots = built_roots(root)
    built = [h for h in handlers if h.endswith(".lean") and module_of(root, h) in roots]
    joined = [f for f in handlers + [protocol] if f not in built]
    imports = list(imports)
    parts = []
    for f in handlers + [protocol]:
        if f in built:
            line = f"import {module_of(root, f)}"
            if line not in imports:
                imports.append(line)
            continue
        imps, body = split_imports(open(f, encoding="utf-8").read(), joined, root)
        imports += [i for i in imps if i not in imports]
        parts.append(f"-- from {os.path.relpath(f, root)}\n{body}")
    if not built:
        return imports, parts, ["lake", "env", "lean"]
    mods = [module_of(root, h) for h in built]
    b = subprocess.run(["lake", "-d", root, "build", *mods], capture_output=True, text=True)
    if b.returncode != 0:
        sys.exit(f"the project's lake could not build {' '.join(mods)}:\n{(b.stdout + b.stderr)[-2000:]}")
    return imports, parts, ["lake", "-d", root, "env", "lean"]


def split_imports(text: str, joined=(), root=""):
    """A file's imports and its body; an import of a file being joined with it (`import spec.Board`
    for spec/Board.lean below the project root) is dropped, since that file's text is already in the join."""
    paths = {os.path.realpath(f) for f in joined}
    imports, body = [], []
    for line in text.splitlines():
        if line.startswith("import "):
            module = line.split()[1]
            if os.path.realpath(os.path.join(root, *module.split(".")) + ".lean") not in paths:
                imports.append(line)
        else:
            body.append(line)
    return imports, "\n".join(body)


def main() -> int:
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    root = os.path.realpath(sys.argv[1])
    protocol = inside(root, sys.argv[2])
    handlers = [inside(root, h) for h in sys.argv[3:]]
    imports, parts, lean = assemble(root, protocol, handlers, ["import LeanFM.Session", "import LeanFM.Session.HandlerMachines"])
    mods = [i.split()[1] for i in imports if i.startswith("import ") and i.split()[1] in built_roots(root)]
    origin = (" modules " + " ".join(mods)) if mods else ""
    out_dir = os.path.join(root, ".cache", "handler-check")
    os.makedirs(out_dir, exist_ok=True)
    check = os.path.join(out_dir, "Check.lean")
    report = os.path.join(root, "reports", "handler-machines.json")
    os.makedirs(os.path.dirname(report), exist_ok=True)
    with open(check, "w", encoding="utf-8") as fh:
        fh.write("\n".join(imports) + "\n\n" + "\n\n".join(parts) + "\n\n#check_handlers\n"
                 + f"#write_handler_machines {json.dumps(report)}{origin}\n")
    run = subprocess.run(lean + [check], capture_output=True, text=True)
    out = run.stdout + run.stderr
    # a project whose handlers define no machine keeps no report from an earlier check
    if run.returncode == 0 and "handler machines: none defined" in out and os.path.isfile(report):
        os.remove(report)
    lines = [l for l in out.splitlines() if "error" in l or "handlers:" in l or "handler machines:" in l]
    print("\n".join(lines) if lines else "(no output)")
    if run.returncode != 0:
        print(f"handler check failed: {os.path.relpath(check, root)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
