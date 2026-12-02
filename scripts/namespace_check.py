#!/usr/bin/env python3
"""Namespaces follow packages (clause selfhost.build.structure): every module of LeanFM's library opens a
namespace that is its directory's package (LeanFM/SessionCtl/Faithful.lean: LeanFM.SessionCtl.Faithful
or LeanFM.SessionCtl), so where a name lives says where its file is. Three kinds of module have no
namespace of their own, each for a reason: an umbrella that only imports, a module whose top-level
main is a program's entry point, and generated code, named after the protocol it was generated from
(LeanFM/Generated). A method a module adds to another package's type is declared in that type's
namespace with _root_, so the reach across packages is written where it happens.

    python3 scripts/namespace_check.py [--self-test]
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def problem(path, text):
    """Why the module at `path` (relative to the root) breaks the rule, or None."""
    mod = path[:-len(".lean")].replace(os.sep, ".")
    package = ".".join(mod.split(".")[:-1])
    body = [l for l in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines() if l.strip() and not l.strip().startswith("--")]
    if body and all(l.startswith("import ") for l in body):
        return None  # an umbrella: it only imports
    if re.search(r"^def main\b[^\n]*:\s*IO\b", text, re.M):
        return None  # a program's entry point is top-level
    if mod.startswith("LeanFM.Generated."):
        return None  # generated, named after its protocol
    spaces = re.findall(r"^namespace\s+([\w.']+)", text, re.M)
    if not spaces:
        return f"{mod} opens no namespace; it should open {package} or {mod}"
    first = spaces[0]
    if first == package or first.startswith(package + "."):
        return None
    return f"{mod} opens namespace {first}, not its package {package}"


def self_test():
    ok = "import X\nnamespace LeanFM.SessionCtl.Faithful\ndef f := 1\nend LeanFM.SessionCtl.Faithful\n"
    assert problem("LeanFM/SessionCtl/Faithful.lean", ok) is None
    assert "not its package LeanFM.SessionCtl" in problem("LeanFM/SessionCtl/Faithful.lean", ok.replace("SessionCtl", "Session"))
    assert problem("LeanFM/Library.lean", "/-! an umbrella -/\nimport LeanFM.A\nimport LeanFM.B\n") is None
    assert problem("LeanFM/MCPTests.lean", "import X\ndef main : IO Unit := pure ()\n") is None
    assert "opens no namespace" in problem("LeanFM/AnyTests.lean", "import X\n#guard 1 = 1\n")
    assert problem("LeanFM/Generated/PlaceOrder.lean", "namespace PlaceOrder\nend PlaceOrder\n") is None
    print("ok: namespace_check self-test")


def main():
    if "--self-test" in sys.argv:
        return self_test()
    found = []
    for dp, _, fs in os.walk(os.path.join(ROOT, "LeanFM")):
        for f in sorted(fs):
            if f.endswith(".lean"):
                p = os.path.relpath(os.path.join(dp, f), ROOT)
                why = problem(p, open(os.path.join(ROOT, p), encoding="utf-8").read())
                if why:
                    found.append(why)
    if found:
        sys.exit("namespace_check: modules whose namespace is not their package:\n  " + "\n  ".join(sorted(found)))
    print("ok: every module of LeanFM's library opens its package's namespace, or is an umbrella, a program, or generated")


if __name__ == "__main__":
    main()
