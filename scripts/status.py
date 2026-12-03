#!/usr/bin/env python3
"""make status: where everything stands, in a few lines.

For LeanFM and each project: its requirements check's summary (entries, failing, proved in Lean,
sorry) and its OpenSpec's scenarios (make specs-status); then the last CI run's result. Writes
nothing.

    python3 -I scripts/status.py
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import write_ears  # noqa: E402


def requirements_line(name):
    r = subprocess.run([os.path.join(ROOT, ".lake", "build", "bin", "leanfm-requirements-check"), name], cwd=ROOT,
                       capture_output=True, text=True, timeout=900)
    lines = [l for l in r.stdout.splitlines() if l.startswith(name + ":")]
    return lines[-1] if lines else f"{name}: requirements check gave no summary"


def main():
    # the requirements check runs compiled (selfhost.build.changed-tests)
    subprocess.run(["lake", "build", "leanfm-requirements-check"], cwd=ROOT, check=True, capture_output=True)
    print("requirements:")
    for name, _, _, _ in write_ears.projects():
        print("  " + requirements_line(name))
    print("OpenSpec:")
    for name, root, file, protocol in write_ears.projects():
        _, _, (n, proved, sorry, questions, findings) = write_ears.ears_of(name, file, protocol)
        print(f"  {name}: {n} scenarios, {proved} proved, {sorry} sorry, {questions} questions, {findings} findings")
    ci = subprocess.run(["gh", "run", "list", "--limit", "1", "--json", "conclusion,status,displayTitle",
                         "-q", '.[0] | "\\(.status) \\(.conclusion) \\(.displayTitle)"'], cwd=ROOT, capture_output=True, text=True)
    print("last CI run: " + (ci.stdout.strip() or "unknown (gh not available)"))


if __name__ == "__main__":
    main()
