#!/usr/bin/env python3
"""The pipeline runs one way (clause selfhost.build.pipeline): every file of a stage in pipeline.json is
last modified no earlier than every file of the stages it follows, so a LeanFM protocol is never older
than a Kiro or OpenSpec specification it answers. A file's last modification is its last commit's
time, or its own time on disk when it has uncommitted changes: a clone's file times are checkout
times, so only git's history gives every clone the same order.

    python3 scripts/pipeline_order_check.py [--self-test]
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True).stdout


def files_of(paths):
    """The tracked and new files under each path (a file or a directory)."""
    out = set()
    for p in paths:
        out |= {l for l in git("ls-files", "--cached", "--others", "--exclude-standard", "--", p).splitlines() if l}
    return sorted(out)


def changed():
    return {l[3:] for l in git("status", "--porcelain").splitlines() if l}


def modified(path, dirty):
    """Seconds since the epoch: its own time when changed and not committed, else its last commit's."""
    if path in dirty:
        return os.path.getmtime(os.path.join(ROOT, path))
    t = git("log", "-1", "--format=%ct", "--", path).strip()
    return float(t) if t else os.path.getmtime(os.path.join(ROOT, path))


def violations(stages, when):
    """Each (later file, earlier file) where the later stage's file was last modified first."""
    by = {s["name"]: s for s in stages}
    out = []
    for s in stages:
        for name in s.get("after", []):
            if name not in by:
                out.append((s["name"], f"follows {name}, which pipeline.json does not declare"))
                continue
            newest_before = max(((when[f], f) for f in by[name]["_files"]), default=None)
            for f in s["_files"]:
                if newest_before and when[f] < newest_before[0]:
                    out.append((f, f"last modified before {newest_before[1]}, of {name}, which it follows: revisit it"))
    return out


def self_test():
    stages = [{"name": "spec", "_files": ["a.md", "b.md"]}, {"name": "protocol", "_files": ["p.leanfm"], "after": ["spec"]}]
    assert violations(stages, {"a.md": 1, "b.md": 2, "p.leanfm": 3}) == []
    v = violations(stages, {"a.md": 1, "b.md": 5, "p.leanfm": 3})
    assert len(v) == 1 and v[0][0] == "p.leanfm" and "b.md" in v[0][1]
    assert violations([{"name": "x", "_files": [], "after": ["nope"]}], {})[0][1].startswith("follows nope")
    print("ok: pipeline_order_check self-test")


def main():
    if "--self-test" in sys.argv:
        return self_test()
    spec = json.load(open(os.path.join(ROOT, "pipeline.json")))
    dirty = changed()
    stages = spec["stages"]
    when = {}
    for s in stages:
        s["_files"] = files_of(s["files"])
        if not s["_files"]:
            sys.exit(f"pipeline_order_check: the stage {s['name']} names no file that exists")
        for f in s["_files"]:
            when[f] = modified(f, dirty)
    bad = violations(stages, when)
    if bad:
        sys.exit("pipeline_order_check: a later stage predates an earlier one:\n  " + "\n  ".join(f"{f}: {why}" for f, why in bad))
    print(f"ok: {len(stages)} pipeline stages in order ({sum(len(s['_files']) for s in stages)} files)")


if __name__ == "__main__":
    main()
