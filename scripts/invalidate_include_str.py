#!/usr/bin/env python3
"""Force Lake to rebuild modules whose include_str inputs changed (clause selfhost.build.changed-tests).

Lake hashes a module's Lean source, not the files it pulls in with include_str (assets, .proto
schemas, examples). Instead of `lake clean` on every build, delete only the build outputs of modules
whose included files changed; Lake then rebuilds those modules and everything that imports them.
A change is a change of content: .lake/build/include-str.json records, per module, a SHA-256 over
the paths and bytes of its included files, so a generator that writes the same bytes again (as
make book does to examples it regenerates) rebuilds nothing. A module with no record yet falls back
to comparing modification times with its .olean.

    python3 scripts/invalidate_include_str.py
    python3 scripts/invalidate_include_str.py --self-test
"""
from pathlib import Path
import hashlib
import json
import os
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".lake/build"
INCLUDE = re.compile(r'include_str\s+"([^"]+)"')


def digest(paths):
    h = hashlib.sha256()
    for path in paths:
        h.update(str(path).encode() + b"\0")
        h.update(path.read_bytes() if path.exists() else b"<missing>")
        h.update(b"\0")
    return h.hexdigest()


def stale_modules(root, build, stamps):
    """The modules to rebuild, and the hashes to record."""
    stale, now = [], {}
    for source in sorted(root.glob("LeanFM/**/*.lean")) + sorted(root.glob("*.lean")):
        text = source.read_text(errors="replace")
        included = [source.parent / name for name in INCLUDE.findall(text)]
        if not included:
            continue
        module = str(source.relative_to(root).with_suffix(""))
        now[module] = digest(included)
        olean = build / "lib/lean" / (module + ".olean")
        if not olean.exists():
            continue
        if module in stamps:
            if stamps[module] != now[module]:
                stale.append(module)
        else:
            built = olean.stat().st_mtime
            if any(path.exists() and path.stat().st_mtime > built for path in included):
                stale.append(module)
    return stale, now


def self_test():
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        build = root / ".lake/build"
        (root / "LeanFM").mkdir()
        (root / "LeanFM/A.lean").write_text('def a := include_str "a.txt"\n')
        (root / "LeanFM/a.txt").write_text("one")
        (build / "lib/lean/LeanFM").mkdir(parents=True)
        (build / "lib/lean/LeanFM/A.olean").write_text("")
        stale, now = stale_modules(root, build, {})
        stamps = now
        # rewritten with the same bytes, and newer than the olean: nothing to rebuild
        os.utime(root / "LeanFM/a.txt", (2e9, 2e9))
        assert stale_modules(root, build, stamps)[0] == [], "the same bytes rebuilt a module"
        (root / "LeanFM/a.txt").write_text("two")
        assert stale_modules(root, build, stamps)[0] == ["LeanFM/A"], "changed bytes did not rebuild"
        # no record: a newer input rebuilds, as before
        assert stale_modules(root, build, {})[0] == ["LeanFM/A"]
    print("ok: include_str invalidation self-test")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return 0
    record = BUILD / "include-str.json"
    try:
        stamps = json.loads(record.read_text())
    except (OSError, ValueError):
        stamps = {}
    stale, now = stale_modules(ROOT, BUILD, stamps)
    for module in stale:
        for base in [BUILD / "lib/lean", BUILD / "ir"]:
            for output in base.glob(module + ".*"):
                if output.is_file():
                    output.unlink()
        print("rebuild: " + module.replace("/", ".") + " (an include_str input changed)")
    if BUILD.exists():
        record.write_text(json.dumps(now, indent=1, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
