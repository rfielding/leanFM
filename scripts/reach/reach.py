#!/usr/bin/env python3
"""Who reaches each declaration written in LeanFM (make reach): the product, only the book, or nothing.

Builds on scripts/reach/Reach.lean, which loads the compiled library and walks the constants each root
uses. The roots, generously (a name a script mentions keeps every declaration it could mean):
  product  the programs (every lean_exe root: Server, McpServer, Validate, Diagrams, Main,
           LeanFM.CtlRatioMain), the tests, the library
           files run as scripts (RequirementsCheck), the check scripts at the root,
           every name a test file or a project's spec file mentions (#guard lines and examples declare nothing to walk; project specs are run as scripts), the theorems the proofs cite, the names LeanFM's specification cites and the Lean names a script
           writes into a driver it compiles (scripts/spec_check.py);
  book     the scripts and modules of the book package (book/lean).
Writes reports/reach.md: by module, what only the book reaches (to move into book/lean) and what nothing
reaches (to delete). Needs `make build` first; takes a few minutes. Read-only apart from reports/reach.md and
.cache/reach/.
"""
import collections
import glob
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
WORK = os.path.join(ROOT, ".cache", "reach")
PRODUCT = ["Server", "McpServer", "Validate", "Diagrams", "Main", "LeanFM.CtlRatioMain", "keep"]
CHECKS = ["scripts/lean/ProofCheck.lean", "scripts/lean/ReviewSelfHosting.lean", "scripts/lean/SetupScript.lean",
          "examples/ConstructorsExample.lean", "Validate.lean", "LeanFM/RequirementsCheck.lean"]
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_.'!?]*")


def tokens(files, extra=()):
    out = set(extra)
    for f in files:
        out |= set(IDENT.findall(open(os.path.join(ROOT, f), errors="replace").read()))
    # x.name is also name: field notation (attempt.latency) names TaskAttempt.latency by its last part
    out |= {part for t in list(out) for part in t.split(".")}
    return sorted(t.strip(".") for t in out if len(t) > 2)


def run(out, root, toks):
    tf = out + ".tokens"
    open(tf, "w").write("\n".join(toks))
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/reach/Reach.lean", out, root, tf],
                       cwd=ROOT, capture_output=True, text=True, timeout=1800)
    if r.returncode != 0:
        sys.exit(f"reach: the walk from {root} failed: {r.stderr[-500:]}")
    print(r.stdout.strip())


def load(files):
    rows = {}
    for f in files:
        for r in json.load(open(f)):
            k = r["name"]
            rows.setdefault(k, dict(r))
            rows[k]["reached"] = rows[k]["reached"] or r["reached"]
    return rows


def is_test(module):
    """A test module: its name, or the name of a package it sits in, ends in Tests or Test."""
    return any(part.endswith(("Tests", "Test")) for part in module.split("."))


def main():
    os.makedirs(WORK, exist_ok=True)
    keep = set()
    for k in json.load(open(os.path.join(ROOT, "LeanFM/LLMGenerated/proofs.json"))):
        keep |= set(k.split())
    for f in glob.glob(os.path.join(ROOT, "LeanFM/LLMGenerated/*.lean")):
        keep |= set(re.findall(r"LeanFM\.[A-Za-z0-9_.]+", open(f, errors="replace").read()))
    # a script that writes a Lean driver (scripts/spec_check.py calls LeanFM.TasksJson.tasksJson in one)
    # reaches the names it writes into it
    for f in glob.glob(os.path.join(ROOT, "scripts/*.py")) + glob.glob(os.path.join(ROOT, "scripts/*.sh")):
        keep |= set(re.findall(r"LeanFM\.[A-Za-z0-9_.]+", open(f, errors="replace").read()))
    # a test is mostly #guard lines and examples, which declare nothing the walk could follow, so every
    # name a test file mentions is a root too
    # a test module ends in Tests or Test, or sits in a directory that does (SessionToolsTests/Part1.lean)
    tests = [os.path.relpath(f, ROOT) for f in glob.glob(os.path.join(ROOT, "LeanFM/**/*.lean"), recursive=True)
             if is_test(os.path.relpath(f, ROOT)[:-len(".lean")].replace(os.sep, "."))]
    # a project's spec files are run as scripts (make views, spec-check), not built here: every name
    # they mention is a root
    projects = [os.path.relpath(f, ROOT) for f in glob.glob(os.path.join(ROOT, "projects/*/spec/**/*.lean"), recursive=True)]
    keep_toks = tokens(CHECKS + tests + projects, keep)
    book_files = [os.path.relpath(f, ROOT) for f in glob.glob(os.path.join(ROOT, "book/lean/**/*.lean"), recursive=True)]
    for r in PRODUCT:
        run(os.path.join(WORK, f"product-{r}.json"), r, keep_toks)
    run(os.path.join(WORK, "book.json"), "-", tokens(book_files))
    product = load([os.path.join(WORK, f"product-{r}.json") for r in PRODUCT])
    book = load([os.path.join(WORK, "book.json")])

    def size(r):
        return r["end"] - r["start"] + 1

    def test(r):
        return is_test(r["module"])

    book_only = [r for k, r in book.items() if r["reached"] and not product.get(k, {}).get("reached") and not test(r)]
    nobody = [r for k, r in book.items() if not r["reached"] and not product.get(k, {}).get("reached") and not test(r)]

    def section(title, rows, n):
        g = collections.defaultdict(list)
        for r in rows:
            g[r["module"]].append(r)
        out = [f"## {title}: {len(rows)} declarations, about {sum(size(r) for r in rows)} lines", ""]
        for m, rs in sorted(g.items(), key=lambda kv: -sum(size(r) for r in kv[1])):
            top = sorted(rs, key=lambda r: -size(r))[:n]
            out.append(f"- `{m}` ({sum(size(r) for r in rs)} lines): " + ", ".join(f"`{r['name'].split('.')[-1]}` ({r['start']})" for r in top)
                       + (" ..." if len(rs) > n else ""))
        return out + [""]

    lines = ["# Who reaches LeanFM's declarations", "",
             "Generated by `make reach` (scripts/reach/): do not edit. What only the book package reaches belongs in",
             "book/lean; what nothing reaches can go. Roots are generous, so what is listed is not used. Theorems",
             "(proved facts) and derived instances (they go with their deriving clause) are never listed.", ""]
    lines += section("Only the book package", book_only, 8) + section("Nothing", nobody, 6)
    open(os.path.join(ROOT, "reports", "reach.md"), "w").write("\n".join(lines))
    print(f"only the book: {len(book_only)} declarations; nothing: {len(nobody)}; wrote reports/reach.md")


def self_test():
    assert is_test("LeanFM.MCPTests") and is_test("LeanFM.SessionToolsTests.Part1") and is_test("LeanFM.SessionToolsTests.Common")
    assert not is_test("LeanFM.SessionTools") and not is_test("LeanFM.Session.Load")
    print("ok: reach self-test (a module in a Tests package is a test)")


if __name__ == "__main__":
    self_test() if "--self-test" in sys.argv else main()
