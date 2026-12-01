#!/usr/bin/env python3
"""What make ci-clean needs to decide whether a clean rebuild can catch anything (clause
selfhost.build.ci-clean), and the cheap check it runs when it cannot.

  fingerprint      print a hash of the build setup as staged: the build and CI files (their staged
                   blobs) and the sorted paths of the staged .lean files. A module's text is not in
                   it: only a change to how things build, or to which modules exist, needs the clean
                   copy.
  outputs-staged   exit 1, showing the difference, when an output CI regenerates and compares
                   (SELF_HOSTING_REVIEW.md, LeanFM/LLMGenerated/proofs.json, book/generated other
                   than PDFs) differs between the working tree and the index: CI would regenerate it
                   and fail, as it did when proofs.json was left unstaged.
  --self-test      check both in a scratch repository.
"""
import hashlib
import os
import subprocess
import sys
import tempfile

SETUP = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "book/lean/lakefile.toml",
         "book/lean/lake-manifest.json", "scripts/ci_clean.sh", "Makefile", "ui/package.json",
         "ui/package-lock.json"]
SETUP_DIRS = [".github/workflows", "mk"]
OUTPUTS = ["SELF_HOSTING_REVIEW.md", "LeanFM/LLMGenerated/proofs.json", "book/generated", ":(exclude)*.pdf"]


def git(root, *args, check=True):
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True, check=check).stdout


def fingerprint(root):
    staged = git(root, "ls-files", "-s", "--", *SETUP, *SETUP_DIRS)
    modules = git(root, "ls-files", "--", "*.lean")
    return hashlib.sha256((staged + "\n--\n" + modules).encode()).hexdigest()


def outputs_staged(root):
    r = subprocess.run(["git", "diff", "--exit-code", "--stat", "--", *OUTPUTS], cwd=root,
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.stdout.write(r.stdout)
        print("ci-clean: CI regenerates these outputs and compares them with the commit; stage them (git add) first")
    return r.returncode == 0


def self_test():
    with tempfile.TemporaryDirectory() as d:
        def write(p, t):
            os.makedirs(os.path.dirname(os.path.join(d, p)) or d, exist_ok=True)
            open(os.path.join(d, p), "w").write(t)
        git(d, "init", "-q")
        write("lakefile.toml", "name = \"x\"\n")
        write("A.lean", "def a := 1\n")
        write("LeanFM/LLMGenerated/proofs.json", "{}\n")
        git(d, "add", "-A")
        f0 = fingerprint(d)
        write("A.lean", "def a := 2\n"); git(d, "add", "A.lean")
        assert fingerprint(d) == f0, "a module's text changed the fingerprint"
        write("B.lean", "def b := 1\n"); git(d, "add", "B.lean")
        f1 = fingerprint(d)
        assert f1 != f0, "a new module did not change the fingerprint"
        write("lakefile.toml", "name = \"y\"\n"); git(d, "add", "lakefile.toml")
        assert fingerprint(d) != f1, "a build file did not change the fingerprint"
        assert outputs_staged(d), "staged outputs reported unstaged"
        write("LeanFM/LLMGenerated/proofs.json", "{\"reached\": 2}\n")
        assert not outputs_staged(d), "an unstaged proofs.json passed"
        git(d, "add", "-A")
        assert outputs_staged(d)
    print("ok: ci-clean fingerprint self-test")


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "--self-test":
        self_test()
    elif cmd == "fingerprint":
        print(fingerprint(root))
    elif cmd == "outputs-staged":
        sys.exit(0 if outputs_staged(root) else 1)
    else:
        sys.exit("usage: ci_fingerprint.py fingerprint | outputs-staged | --self-test")


if __name__ == "__main__":
    main()
