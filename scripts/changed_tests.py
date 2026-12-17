#!/usr/bin/env python3
"""The short test tier: test what changed (selfhost.build.changed-tests).

Asks git what changed, finds every implementation decision whose source files or tests name a
changed file, and runs exactly those decisions' tests, plus the checks that are always cheap.
A changed file no decision names is reported as uncovered.

    python3 -I scripts/changed_tests.py            # test what changed
    python3 -I scripts/changed_tests.py --self-test
"""
import glob
import json
import os
import re
import subprocess
import threading
from concurrent.futures import ThreadPoolExecutor
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUDGET_S = 120
ALWAYS_MODULES = [("the self-hosting specification's checks", "LeanFM.LLMGenerated.SelfHostingTests")]
ALWAYS = [("the environment variable list", ["python3", "-I", "scripts/env_registry_check.py"]),
          ("every implementation entry names files that exist", ["python3", "-I", "scripts/changed_tests.py", "--files-exist"])]
EXECUTABLES = ["LeanFM", "leanfm", "leanfm-server", "leanfm-mcp", "leanfm-diagrams", "leanfm-validate"]
PATH = re.compile(r"[\w./-]+\.(?:lean|py|sh|js)")


def git_changed():
    def run(*args):
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True).stdout.split("\n")
    # tracked changes, staged new files included; untracked files that were never added are not
    # this checkout's work yet (they may be someone's own), so they are left out
    names = run("diff", "--name-only", "HEAD")
    return sorted({n for n in names if n and os.path.exists(os.path.join(ROOT, n))})


def generated(path):
    """Outputs the build writes, checked by what writes them, not by a test of their own."""
    return (path.startswith("book/generated/") or "/book/generated/" in path or path.endswith(".pdf")
            or path.startswith("reports/") or "/reports/" in path or path in ("reports/self-hosting-review.md", "reports/layers.md", "reports/reach.md")
            or path.endswith("spec/tasks.json"))


# the requirements check, compiled (selfhost.build.changed-tests); main builds it when a run needs it
REQ_CHECK = os.path.join(".lake", "build", "bin", "leanfm-requirements-check")


def project_code(path):
    """The project whose own code a path is (projects/P/source|spec|impl|scripts/..., or its Makefile or
    lakefile.toml, not generated), else None: its make check runs what is under scripts/ and reads both."""
    parts = path.split("/")
    if len(parts) == 3 and parts[0] == "projects" and parts[2] in ("Makefile", "lakefile.toml"):
        return parts[1]
    if len(parts) > 3 and parts[0] == "projects" and parts[2] in ("source", "spec", "impl", "scripts") and not generated(path):
        return parts[1]
    return None


def project_target(project):
    """The target a project's own code runs in the short tier: its test target when it has one (a short
    tier of its own), else its check; None without a Makefile or either target."""
    try:
        text = open(os.path.join(ROOT, "projects", project, "Makefile")).read()
    except OSError:
        return None
    for t in ("test", "check"):
        if re.search(rf"^{t}:", text, re.M):
            return t
    return None


def project_checks(changed):
    """The projects whose make check a change calls for: those with a check target whose own code changed."""
    return sorted({p for p in map(project_code, changed) if p and project_target(p)})


def quoted_files():
    """The files the book's listings quote (-- from PATH, or \\* from PATH in a TLA+ listing)."""
    out = set()
    for tex in glob.glob(os.path.join(ROOT, "book", "chapters", "*.tex")):
        out.update(re.findall(r"^(?:--|\\\*) from (\S+)", open(tex, encoding="utf-8").read(), re.M))
    return out


def by_kind(changed):
    """Checks a changed file's kind calls for: a protocol file its project's requirement list, a book
    chapter the book's listings, the specification its checks, any Lean file the executables' build."""
    runs, covered = [], set()
    projects = sorted({c.split("/")[1] for c in changed if c.startswith("projects/") and c.endswith(".leanfm")})
    for p in projects:
        runs.append((f"{p}'s requirement list", [REQ_CHECK, p]))
    if any(c.startswith("LeanFM/LLMGenerated/") and c.endswith(".leanfm") for c in changed):
        runs.append(("LeanFM's requirement list", [REQ_CHECK, "LeanFM"]))
    books = sorted({c.split("/")[1] for c in changed if c.startswith("projects/") and "/book/" in c and c.endswith(".tex")})
    for p in books:
        if os.path.exists(os.path.join(ROOT, "projects", p, "book", "Makefile")):
            runs.append((f"{p}'s book", ["make", "-C", f"projects/{p}/book"]))
    # a project's own code is tested by the project's make check, once per project
    for p in project_checks(changed):
        t = project_target(p)
        runs.append((f"{p}'s make {t}", ["make", "--no-print-directory", "-C", f"projects/{p}", t]))
    # the TLA+ examples: a changed model or proof is checked by their fast check (each model against TLC's result)
    if any(c.startswith("examples/tla/") for c in changed):
        runs.append(("the TLA+ examples' fast check", ["make", "--no-print-directory", "-C", "examples/tla", "check"]))
    # the PRISM examples likewise (each model's counts and values against PRISM's)
    if any(c.startswith("examples/prism/") for c in changed):
        runs.append(("the PRISM examples' fast check", ["make", "--no-print-directory", "-C", "examples/prism", "check"]))
    # a change to a pipeline stage's file, or to the stages, checks the pipeline's order
    if any(c == "pipeline.json" or "/.kiro/" in "/" + c or c.startswith("openspec/") or "/openspec/" in c or c.endswith(".leanfm") for c in changed):
        runs.append(("the pipeline's order", ["python3", "-I", "scripts/pipeline_order_check.py"]))
    # the outputs CI checks are current, written again when their sources change
    if "LeanFM/LLMGenerated/SelfHosting.lean" in changed:
        runs.append(("reports/self-hosting-review.md written again", ["lake", "env", "lean", "--run", "scripts/lean/ReviewSelfHosting.lean"]))
    # a library module's imports keep the graph's shape and layers: an import the wrong way, or a tangle,
    # fails here rather than first in CI (make shape-check, of the long tier); namespaces likewise
    if any((c.startswith("LeanFM/") or "/" not in c) and c.endswith(".lean") for c in changed):
        runs.append(("the module graph's shape and layers", ["make", "--no-print-directory", "shape-check"]))
        runs.append(("namespaces follow packages", ["python3", "-I", "scripts/namespace_check.py"]))
    # the book's generators import the library, and make book is the only other thing that runs them
    if any(c.startswith(("LeanFM/", "book/lean/")) and c.endswith(".lean") for c in changed):
        runs.append(("the book's Lean generators elaborate", ["python3", "-I", "scripts/book_lean_check.py"]))
    # ProofCheck also walks what the pure and read-only entry points reach, which any library change can break
    if any(c.endswith(".leanfm") or (c.startswith("LeanFM/") and c.endswith(".lean")) or c == "scripts/lean/ProofCheck.lean" for c in changed):
        runs.append(("proofs.json written again, purity and read-only reach checked", ["lake", "env", "lean", "--run", "scripts/lean/ProofCheck.lean"]))
    # a listing breaks when its chapter changes, when the file it quotes changes, or when the check does
    quoted = quoted_files()
    if any(c == "book/lean/BookListingsCheck.lean" or c in quoted for c in changed):
        runs.append(("the book's listings checker", ["lake", "env", "lean", "--run", "book/lean/BookListingsCheck.lean", "--self-test"]))
    if any((c.startswith("book/") and c.endswith(".tex")) or c in quoted or c == "book/lean/BookListingsCheck.lean" for c in changed):
        runs.append(("the book's listings", ["lake", "env", "lean", "--run", "book/lean/BookListingsCheck.lean"]))
    if any(c.startswith("book/") and c.endswith(".tex") for c in changed):
        # the bounds CI holds the prose to (paragraph and run lengths), cheap enough for every chapter edit
        runs.append(("the book's paragraph bounds", ["python3", "-I", "scripts/book_structure_check.py", "--strict"]))
    for c in changed:
        project_book = c.startswith("projects/") and "/book/" in c and c.endswith(".tex") and \
            os.path.exists(os.path.join(ROOT, "projects", c.split("/")[1], "book", "Makefile"))
        if (project_book or c.startswith(("examples/tla/", "examples/prism/")) or project_code(c) in project_checks([c]) or c.endswith(".leanfm") or (c.startswith("book/") and c.endswith(".tex")) or c.startswith("LeanFM/LLMGenerated/")
                or c in ("Main.lean", "Diagrams.lean", "LeanFM.lean", "Validate.lean") or generated(c)):
            covered.add(c)
    return runs, covered


def lean_lists(text, start):
    """The bracketed string lists after `start`, read as JSON (Lean's escapes are JSON's here)."""
    out, i = [], start
    while len(out) < 3:
        i = text.find("[", i)
        if i < 0:
            break
        depth, j, in_str = 0, i, False
        while j < len(text):
            c = text[j]
            if in_str:
                if c == "\\":
                    j += 1
                elif c == '"':
                    in_str = False
            elif c == '"':
                in_str = True
            elif c == "[":
                depth += 1
            elif c == "]":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        try:
            out.append(json.loads(text[i:j + 1]))
        except json.JSONDecodeError:
            out.append([])
        i = j + 1
        # the description string sits between the files and the tests, and may hold brackets of its
        # own (an inbox Api[8], an example list): skip it whole before looking for the tests
        if len(out) == 2:
            q = text.find('"', i)
            nxt = text.find("[", i)
            if 0 <= q < (nxt if nxt >= 0 else len(text)):
                k = q + 1
                while k < len(text) and text[k] != '"':
                    k += 2 if text[k] == "\\" else 1
                i = k + 1
    return out


def decisions():
    registries = glob.glob(os.path.join(ROOT, "LeanFM", "LLMGenerated", "*Implementation.lean")) + \
        glob.glob(os.path.join(ROOT, "LeanFM", "*", "Implementation.lean"))
    return decisions_in(sorted(set(registries)))


def decisions_in(paths):
    found = []
    for path in paths:
        found += decisions_in_text(open(path).read())
    return found


def decisions_in_text(text):
    found = []
    if True:
        for m in re.finditer(r'decision "([^"]+)"', text):
            lists = lean_lists(text, m.end())
            if len(lists) < 3:
                continue
            refs, files, tests = lists
            strings = lambda xs: [x for x in xs if isinstance(x, str)] if isinstance(xs, list) else []
            found.append((m.group(1), strings(files), strings(tests)))
    return found


def missing_files(decs, root):
    """The (decision, file) pairs whose file is not in the tree: a stale or garbled file list, which would
    leave the code stage's links from a source file to its decisions wrong."""
    return [(d, f) for d, files, _ in decs for f in files if not os.path.exists(os.path.join(root, f))]


def files_exist():
    own = [d for d in decisions_in(sorted(glob.glob(os.path.join(ROOT, "LeanFM", "LLMGenerated", "*Implementation.lean"))))]
    bad = missing_files(own, ROOT)
    for d, f in bad:
        print(f"decision {d} names a file that does not exist: {f[:120]}")
    if not bad:
        print(f"ok: the {len(own)} implementation entries name only files that exist")
    sys.exit(1 if bad else 0)


def test_paths(entry):
    """The test files a test entry names before its first colon; a planned entry names none."""
    if entry.startswith("planned"):
        return []
    head = entry.split(": ", 1)[0]
    return [p for p in PATH.findall(head) if os.path.exists(os.path.join(ROOT, p))]


def test_args(entry, path):
    """The flags an entry writes right after a test's path (scripts/changed_tests.py --self-test)."""
    head = entry.split(": ", 1)[0].split()
    if path not in head:
        return []
    out = []
    for tok in head[head.index(path) + 1:]:
        if not tok.startswith("-"):
            break
        out.append(tok)
    return out


ARGS = {}
DRIVER = {}
# a line that starts a process, in Lean or Python
RUNS = re.compile(r"IO\.Process|subprocess|Popen|check_call|check_output")


def exes():
    """Compiled test executables: lakefile.toml's lean_exe whose root is a module, by that module."""
    try:
        text = open(os.path.join(ROOT, "lakefile.toml")).read()
    except OSError:
        return {}
    pairs = re.findall(r'\[\[lean_exe\]\]\s*name\s*=\s*"([^"]+)"\s*root\s*=\s*"([^"]+)"', text)
    return {root: name for name, root in pairs}


def drivers(decs):
    """A test another test runs (its source names the path) is driven by that test, which gives it
    the files and arguments it needs: MCPTests runs scripts/session_view_smoke.js."""
    tests = sorted({p for _, _, ts in decs for e in ts for p in test_paths(e)})
    for driver in tests:
        if os.path.basename(driver) == os.path.basename(__file__):
            continue  # the runner names checks it runs itself; it drives nothing as a test
        try:
            text = open(os.path.join(ROOT, driver)).read()
        except OSError:
            continue
        for t in tests:
            # the path ends at a quote, any whitespace or the end of the text (a line may end with it),
            # on a line that starts a process: a comment, a fixture string or a file read drives nothing
            if t != driver and t not in DRIVER and any(
                    re.search(re.escape(t) + r"(?:[\"'\s]|$)", line) and RUNS.search(line) for line in text.splitlines()):
                DRIVER[t] = driver


def select(changed, decs):
    chosen, covered = {}, set()
    for name, files, tests in decs:
        tpaths = [p for e in tests for p in test_paths(e)]
        hit = [c for c in changed if c in files or c in tpaths]
        if hit:
            covered.update(hit)
            for p in tpaths:
                chosen.setdefault(p, set()).add(name)
            for e in tests:
                ps = test_paths(e)
                for p in ps:
                    ARGS.setdefault(p, test_args(e, p))
    drivers(decs)
    for p in [p for p in chosen if p in DRIVER]:
        chosen.setdefault(DRIVER[p], set()).update(chosen.pop(p))
    uncovered = [c for c in changed if c not in covered]
    return chosen, uncovered


def module(path):
    """The library module a Lean file under LeanFM/ is (checked by lake build), else None."""
    if path.startswith("LeanFM/") and path.endswith(".lean"):
        return path[:-len(".lean")].replace("/", ".")
    return None


def has_main(path):
    return bool(re.search(r"^def main\b[^\n]*:\s*IO\b", open(os.path.join(ROOT, path)).read(), re.M))


def failed_modules(output, modules):
    """The modules a lake build output reports failing: a ✖ line naming one, or an error in its file."""
    bad = set()
    for line in output.split("\n"):
        for m in modules:
            f = m.replace(".", "/") + ".lean"
            if ("✖" in line and re.search(re.escape(m) + r"\b", line)) or (line.startswith("error:") and f in line):
                bad.add(m)
    return bad


def package_of(path):
    """The nearest folder above a file, below the root, that holds a lakefile: its own Lean package."""
    d = os.path.dirname(path)
    while d:
        if os.path.isfile(os.path.join(ROOT, d, "lakefile.toml")) or os.path.isfile(os.path.join(ROOT, d, "lakefile.lean")):
            return d
        d = os.path.dirname(d)
    return None


def own_imports(path, pkg):
    """The modules a file imports that are files of its own package (import spec.Board for spec/Board.lean)."""
    mods = re.findall(r"^import\s+(\S+)", open(os.path.join(ROOT, path)).read(), re.M)
    return [m for m in mods if os.path.isfile(os.path.join(ROOT, pkg, *m.split(".")) + ".lean")]


def command(path):
    if path.endswith(".js"):
        return ["node", path]
    if path.endswith(".lean"):
        has_main = re.search(r"^def main\b[^\n]*:\s*IO\b", open(os.path.join(ROOT, path)).read(), re.M)
        # a file of a Lean package of its own (book/lean, a project with a lakefile) is checked in that package,
        # the nearest folder above it with a lakefile, as an editor elaborates it; the package's own
        # modules the file imports are built first
        pkg = package_of(path)
        lake = ["lake", "-d", pkg] if pkg else ["lake"]
        run = lake + (["env", "lean", "--run", path] if has_main else ["env", "lean", path])
        own = own_imports(path, pkg) if pkg else []
        if own:
            return ["sh", "-c", " ".join(lake + ["build", "-q", *own]) + " && " + " ".join(run)]
        return run
    if path.endswith(".py"):
        args = ARGS.get(path, [])
        # the runner never runs itself as a whole run, which would recurse
        if os.path.basename(path) == os.path.basename(__file__) and "--self-test" not in args:
            args = ["--self-test"]
        # as make check runs it: the script's own folder stays on the import path for its sibling modules
        return ["python3", path, *args]
    return ["bash", path]


def self_test():
    decs = [("d", ["a.lean"], ["t.py: checks a", "planned: later"])]
    for p in ("t.py",):
        open(os.path.join("/tmp", p), "w").close()
    global ROOT
    assert missing_files([("d", ["scripts/changed_tests.py", "a sentence, not a path"], [])], ROOT) == \
        [("d", "a sentence, not a path")], "a file list holding a sentence was not caught"
    old, ROOT = ROOT, "/tmp"
    try:
        assert select(["a.lean"], decs) == ({"t.py": {"d"}}, [])
        assert select(["t.py"], decs) == ({"t.py": {"d"}}, [])
        assert select(["b.lean"], decs) == ({}, ["b.lean"])
        assert test_paths("planned: later") == []
        assert module("LeanFM/A/BTests.lean") == "LeanFM.A.BTests" and module("Payload.lean") is None
        out = "✔ [1/3] Built LeanFM.A.C\n✖ [2/3] Building LeanFM.A.BTests\nerror: build failed"
        assert failed_modules(out, ["LeanFM.A.BTests", "LeanFM.A.C", "LeanFM.A.B"]) == {"LeanFM.A.BTests"}
        assert command("v.js") == ["node", "v.js"]
        assert test_args("s/x.py --fast: checks", "s/x.py") == ["--fast"]
        assert command("scripts/changed_tests.py")[-1] == "--self-test"
        open("/tmp/v.js", "w").close()
        open("/tmp/M.lean", "w").write('let r ← IO.Process.output { cmd := "node", args := #["v.js"] }')
        assert select(["v.js"], [("e", [], ["M.lean and v.js: drives v"])])[0] == {"M.lean": {"e"}}
        # a mention that starts no process (a fixture string, a comment) drives nothing
        open("/tmp/w.js", "w").close()
        open("/tmp/N.lean", "w").write('-- see "w.js"\nassert problem("w.js", text)')
        assert select(["w.js"], [("f", [], ["N.lean and w.js: names w"])])[0] == {"N.lean": {"f"}, "w.js": {"f"}}
    finally:
        ROOT = old
    assert not has_main("LeanFM/OpenSpecTests.lean"), "a value named main is not a program's main"
    assert has_main("LeanFM/MCPTests.lean"), "MCPTests' main IO Unit is"
    assert "lake -d book/lean env lean --run book/lean/SessionExample.lean" in " ".join(command("book/lean/SessionExample.lean")), \
        "a file of the book's own Lean package is checked in that package"
    assert command("projects/GoServer/spec/BoardChecks.lean") == ["sh", "-c",
        "lake -d projects/GoServer build -q spec.Board && lake -d projects/GoServer env lean projects/GoServer/spec/BoardChecks.lean"], \
        "a project's own package builds the modules a file imports from it, then checks the file there"
    names = [n for n, _ in by_kind(["projects/GoServer/spec/BoardChecks.lean"])[0]]
    assert "the book's listings" in names and "the book's listings checker" in names, \
        "a change to a file a book listing quotes checks the listings and the checker's own self-test"
    assert command("LeanFM/LogicTests.lean")[:2] == ["lake", "env"], \
        "a file of the root package is checked in the root package"
    bracketed = 'decision "d"\n  ["clause:x"]\n  ["a.lean"]\n  "an inbox Api[8] and [a list]"\n  ["t.py: checks"]'
    assert decisions_in_text(bracketed) == [("d", ["a.lean"], ["t.py: checks"])], "a description holding brackets hides no tests"
    runs, _ = by_kind(["LeanFM/LLMGenerated/SelfHosting.lean", "x/Y.leanfm"])
    assert ("reports/self-hosting-review.md written again", ["lake", "env", "lean", "--run", "scripts/lean/ReviewSelfHosting.lean"]) in runs
    assert any(label.startswith("proofs.json written again") for label, _ in runs), "a requirements map's change writes proofs.json again"
    runs3, _ = by_kind(["book/chapters/requirement-lists.tex"])
    assert ("the book's paragraph bounds", ["python3", "-I", "scripts/book_structure_check.py", "--strict"]) in runs3, \
        "a chapter's change checks the paragraph bounds CI holds"
    assert not any(label == "the book's paragraph bounds" for label, _ in by_kind(["LeanFM/MCP.lean"])[0]), "a Lean change does not"
    runs2, _ = by_kind(["LeanFM/MCP.lean"])
    assert any(label == "the book's Lean generators elaborate" for label, _ in runs2), "a library change elaborates the book's generators"
    assert any(label.startswith("proofs.json written again") for label, _ in runs2), "a library change checks read-only reach again"
    assert serial(["python3", "-I", "scripts/keepalive_check.py"]), "a test that starts leanfm-server runs in the serial lane"
    assert not serial(["python3", "-I", "scripts/graph_shape.py", "--self-test"]), "a test that only reads runs in the pool"
    assert not serial(["lake", "env", "lean", "x.lean"]), "a Lean file runs in the pool"
    assert serial(["make", "--no-print-directory", "-C", "projects/GoServer", "check"]), "a project's make check runs in the serial lane"
    # the tests most likely to fail run first: a changed test file, and one that failed last time
    chosen_r = {"LeanFM/ATests.lean": {"d"}, "LeanFM/BTests.lean": {"d"}, "scripts/c_check.py": {"d"}}
    assert risky_tests(chosen_r, ["LeanFM/ATests.lean", "LeanFM/Logic.lean"], ["scripts/c_check.py (for d)"]) == \
        ["LeanFM/ATests.lean", "scripts/c_check.py"]
    assert risky_tests(chosen_r, ["LeanFM/Logic.lean"], []) == []
    # a project's own code runs the project's make check, once, and is covered by it; its outputs are not code
    pruns, pcov = by_kind(["projects/GoServer/source/claims.go", "projects/GoServer/spec/generated/Payload.lean",
                           "projects/GoServer/source/cmd/demo/static/session/goserver-dark.pdf", "projects/GoServer/README.md"])
    assert [l for l, _ in pruns if l.endswith("make check")] == ["GoServer's make check"], pruns
    assert ("Maqam's make check", ["make", "--no-print-directory", "-C", "projects/Maqam", "check"]) in \
        by_kind(["projects/Maqam/spec/Maqam.leanfm"])[0], "a project without a test target runs its check"
    assert "projects/GoServer/source/claims.go" in pcov and "projects/GoServer/spec/generated/Payload.lean" in pcov
    assert "projects/GoServer/README.md" not in pcov, "a file outside source/, spec/, impl/, scripts/ and its Makefile is not the project's code"
    assert {"projects/IslandUploads/scripts/busy_log.py", "projects/IslandUploads/Makefile"} <= set(by_kind(["projects/IslandUploads/scripts/busy_log.py", "projects/IslandUploads/Makefile"])[1]), \
        "a project's scripts and Makefile are its code"
    assert "projects/GoServer/lakefile.toml" in by_kind(["projects/GoServer/lakefile.toml"])[1], "a project's lakefile is its code"
    assert not any(l.endswith("make check") for l, _ in by_kind(["projects/NoSuch/source/x.go"])[0]), "no Makefile, no check"
    # a failing run keeps its transcript; negative: a passing run leaves the last failure's alone
    global FAILED_FILE, FAILURE_LOG
    keep = (FAILED_FILE, FAILURE_LOG, list(SAID))
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        FAILED_FILE, FAILURE_LOG = os.path.join(d, "f.json"), os.path.join(d, "f.log")
        SAID[:] = ["FAILED: x"]
        write_failed(["x"])
        SAID[:] = ["all passed"]
        write_failed([])
        assert open(FAILURE_LOG).read() == "FAILED: x\n", "a passing run overwrote the last failure's transcript"
    FAILED_FILE, FAILURE_LOG = keep[0], keep[1]
    SAID[:] = keep[2]
    print("ok: changed_tests selects by file and by test, reports the uncovered, ignores planned entries, "
          "names modules, passes an entry's flags, puts tests that start a server in their own lane, writes CI's checked outputs again when their sources change, reads a decision whose description holds brackets, checks the book's listings when a file they quote changes, checks book/lean files and a project's files in their own package (building the package's modules they import first), runs only a main that returns IO, runs a test through the test that starts it as a process, never through one that only names it, never runs itself whole, reads failed modules from lake's output, runs .js with node, runs a project's make test (else its make check) for its own code, runs the tests most likely to fail first and keeps a failing run's transcript")


SAY = threading.Lock()


# the tests that failed in the previous run, so the next run tries them first (selfhost.build.changed-tests)
FAILED_FILE = os.path.join(ROOT, ".cache", "changed-tests-failed.json")
FAILURE_LOG = os.path.join(ROOT, ".cache", "changed-tests-failure.log")
SAID = []


def last_failed():
    try:
        return json.load(open(FAILED_FILE))
    except (OSError, ValueError):
        return []


def write_failed(labels):
    os.makedirs(os.path.dirname(FAILED_FILE), exist_ok=True)
    with open(FAILED_FILE, "w") as f:
        json.dump(sorted(set(labels)), f)
    # a failing run keeps its whole transcript, so a failure that does not repeat can still be read
    if labels:
        with SAY, open(FAILURE_LOG, "w") as f:
            f.write("\n".join(SAID) + "\n")


def risky_tests(chosen, changed, failed_before):
    """The chosen tests most likely to fail: their own file is new or changed, or they failed last
    time (a failed label begins with its test's path)."""
    return sorted(p for p in chosen if p in changed or any(f == p or f.startswith(p + " ") for f in failed_before))


def say(text):
    with SAY:
        SAID.append(str(text))
        print(text, flush=True)


def run_one(label, cmd, failed):
    s = time.time()
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    ok = r.returncode == 0
    # one print per verdict, under the lock, so concurrent runs never interleave their lines
    text = f"{'ok' if ok else 'FAILED'} ({time.time() - s:.0f} s): {label}"
    if not ok:
        failed.append(label)
        text += "\n" + "\n".join((r.stdout + r.stderr).strip().split("\n")[-15:])
    say(text)


def serial(cmd):
    """A test that starts a server (leanfm-server or leanfm-mcp, which append to logs other tests read)
    runs one at a time; every other test only reads once the build is done, so it runs in parallel.
    A project's make check writes its project's outputs and starts its own servers, so it is serial too."""
    if cmd[:1] == ["make"] and "-C" in cmd and cmd[cmd.index("-C") + 1].startswith("projects/") and cmd[-1] in ("test", "check"):
        return True
    for a in cmd:
        if a.endswith((".py", ".sh", ".js")) and os.path.exists(os.path.join(ROOT, a)):
            text = open(os.path.join(ROOT, a), errors="replace").read()
            return "leanfm-server" in text or "leanfm-mcp" in text
    return False


def run_all(runs, failed):
    """The serial lane in one thread, beside a pool of workers for the rest."""
    lane = [r for r in runs if serial(r[1])]
    rest = [r for r in runs if not serial(r[1])]
    def serial_lane():
        for label, cmd in lane:
            run_one(label, cmd, failed)
    t = threading.Thread(target=serial_lane)
    t.start()
    with ThreadPoolExecutor(max_workers=max(2, (os.cpu_count() or 4) // 2)) as pool:
        list(pool.map(lambda r: run_one(r[0], r[1], failed), rest))
    t.join()


def main():
    if "--self-test" in sys.argv:
        return self_test()
    if "--files-exist" in sys.argv:
        return files_exist()
    t0 = time.time()
    changed = git_changed()
    chosen, uncovered = select(changed, decisions())
    kind_runs, kind_covered = by_kind(changed)
    uncovered = [c for c in uncovered if c not in kind_covered]
    say(f"{len(changed)} changed files; {len(chosen)} tests cover them")
    labels = {p: f"{p} (for {', '.join(sorted(d))})" for p, d in chosen.items()}
    mods = {module(p): labels[p] for p in sorted(chosen) if module(p)}
    mods.update({m: label for label, m in ALWAYS_MODULES})
    compiled = exes()
    mains = [p for p in sorted(chosen) if module(p) and has_main(p)]
    failed, count = [], 0
    # first the tests most likely to fail, built and run alone: a failure stops make test there
    risky = risky_tests(chosen, changed, last_failed())
    if risky:
        say(f"first, {'the test' if len(risky) == 1 else f'the {len(risky)} tests'} most likely to fail (new, changed or failed last time): {', '.join(risky)}")
        rmods = {module(p): labels[p] for p in risky if module(p)}
        rmains = [p for p in risky if module(p) and has_main(p)]
        rtargets = sorted(rmods) + sorted({compiled[module(p)] for p in rmains if module(p) in compiled})
        rbad = set()
        if rtargets:
            s = time.time()
            r = subprocess.run(["lake", "build", *rtargets], cwd=ROOT, capture_output=True, text=True)
            out = r.stdout + r.stderr
            rbad = failed_modules(out, list(rmods)) if r.returncode else set()
            if r.returncode and not rbad:
                rbad = set(rmods)
            for m, label in sorted(rmods.items(), key=lambda x: x[1]):
                count += 1
                if m in rbad:
                    failed.append(label)
                    say(f"FAILED (build {time.time() - s:.0f} s): {label}")
                else:
                    say(f"ok (build {time.time() - s:.0f} s): {label}")
            if r.returncode:
                say("\n".join(out.strip().split("\n")[-25:]))
        rruns = [(labels[p] + " (main)", [os.path.join(".lake", "build", "bin", compiled[module(p)])] if module(p) in compiled
                  else ["lake", "env", "lean", "--run", p]) for p in rmains if module(p) not in rbad]
        rruns += [(labels[p], command(p)) for p in risky if not module(p)]
        count += len(rruns)
        run_all(rruns, failed)
        if failed:
            write_failed(failed)
            say(f"{len(failed)} of the tests most likely to fail failed; the rest were not run: fix these first")
            sys.exit(1)
        # what passed here is not built or run again
        mods = {m: l for m, l in mods.items() if m not in rmods}
        mains = [p for p in mains if p not in risky]
        chosen = {p: d for p, d in chosen.items() if p not in risky}
    targets = (EXECUTABLES if any(c.endswith(".lean") for c in changed) else []) + sorted(mods) + \
        sorted({compiled[module(p)] for p in mains if module(p) in compiled}) + \
        (["leanfm-requirements-check"] if any(cmd[0] == REQ_CHECK for _, cmd in kind_runs) else [])
    # one lake build: modules already checked are reused, independent ones checked in parallel
    s = time.time()
    r = subprocess.run(["lake", "build", *targets], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    bad = failed_modules(out, list(mods)) if r.returncode else set()
    took = time.time() - s
    for m, label in sorted(mods.items(), key=lambda x: x[1]):
        count += 1
        if m in bad or (r.returncode and not bad):
            failed.append(label)
            say(f"FAILED (build {took:.0f} s): {label}")
        else:
            say(f"ok (build {took:.0f} s): {label}")
    if EXECUTABLES[0] in targets:
        count += 1
        if r.returncode and not bad:
            failed.append("the executables' build")
        say(f"{'FAILED' if r.returncode and not bad else 'ok'} (build {took:.0f} s): the executables' build")
    if r.returncode:
        say("\n".join(out.strip().split("\n")[-25:]))
    # a test module's main runs compiled; one with no lean_exe falls back to the interpreter, and says so
    runs = [(labels[p] + " (main)", [os.path.join(".lake", "build", "bin", compiled[module(p)])] if module(p) in compiled
             else ["lake", "env", "lean", "--run", p]) for p in mains if module(p) not in bad]
    for p in mains:
        if module(p) not in compiled:
            say(f"note: {p} has a main but no lean_exe in lakefile.toml, so it runs interpreted (slow)")
    runs += [(labels[p], command(p)) for p in sorted(chosen) if not module(p)] + kind_runs + ALWAYS
    # after the build the tests only read: run them concurrently (clause selfhost.build.changed-tests)
    count += len(runs)
    run_all(runs, failed)
    if uncovered:
        say(f"changed, but no test covers it ({len(uncovered)}): " + ", ".join(uncovered[:40]) +
            (f" and {len(uncovered) - 40} more" if len(uncovered) > 40 else ""))
    write_failed(failed)
    total = time.time() - t0
    say(f"{count - len(failed)} of {count} passed in {total:.0f} s" +
        (f"; over the {BUDGET_S} s budget of the short tier" if total > BUDGET_S else ""))
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
