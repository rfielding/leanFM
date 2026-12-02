#!/usr/bin/env python3
"""The book's Lean generators still elaborate (clause selfhost.build.changed-tests). make book runs each
book/lean/*.lean, but make book needs TeX, which CI does not install, and make test ran only the
generators a decision names; so a change to the library could break a generator unseen until the next
make book (a namespace rename did). This elaborates every one, in the book's own package, writing
nothing, in parallel: elaboration only reads.

    python3 scripts/book_lean_check.py
"""
import glob
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def elaborate(path):
    r = subprocess.run(["lake", "-d", "book/lean", "env", "lean", path], cwd=ROOT, capture_output=True, text=True, timeout=600)
    return path, r.returncode, (r.stdout + r.stderr).strip().splitlines()[-8:]


def main():
    files = sorted(os.path.relpath(f, ROOT) for f in glob.glob(os.path.join(ROOT, "book", "lean", "*.lean")) if not f.endswith("lakefile.lean"))
    with ThreadPoolExecutor(max_workers=max(2, (os.cpu_count() or 4) // 2)) as pool:
        results = list(pool.map(elaborate, files))
    bad = [(p, out) for p, rc, out in results if rc != 0]
    for p, out in bad:
        print(f"FAILED: {p}\n  " + "\n  ".join(out))
    if bad:
        sys.exit(f"book_lean_check: {len(bad)} of {len(files)} book generators do not elaborate")
    print(f"ok: all {len(files)} of the book's Lean generators elaborate against the library")


if __name__ == "__main__":
    main()
