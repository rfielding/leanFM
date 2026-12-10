#!/usr/bin/env python3
"""The simulated log follows the protocols it claims (make log-check, in make check).

Writes a small busy day with scripts/busy_log.py into a scratch file and has LeanFM's
scripts/log_conform.py check it against spec/IslandUploads.leanfm as Upload and as Process, so a
field the simulator writes that the protocol does not declare (or declares with another type) fails
here, not first in the view.
Usage: log_check.py [--uploads N]
"""
import argparse
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PROJECT = os.path.dirname(HERE)
LEANFM = os.path.dirname(os.path.dirname(PROJECT))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--uploads", type=int, default=12)
    a = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "events.log")
        subprocess.run([sys.executable, "-I", os.path.join(HERE, "busy_log.py"), "--uploads", str(a.uploads), "--out", out],
                       check=True, capture_output=True)
        r = subprocess.run([sys.executable, "-I", os.path.join(LEANFM, "scripts", "log_conform.py"),
                            "--spec", os.path.join(PROJECT, "spec", "IslandUploads.leanfm"), "--log", out,
                            "--protocol", "Upload", "--protocol", "Process"])
    sys.exit(r.returncode)


if __name__ == "__main__":
    main()
