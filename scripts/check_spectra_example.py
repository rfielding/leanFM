#!/usr/bin/env python3
"""The Spectra comparison (clause selfhost.compare.spectra): run the pinned Spectra command line tool
on examples/spectra and check each verdict. Spectra decides GR(1) realizability (can some controller
meet the guarantees against every environment that keeps the assumptions); LeanFM's requirements
game asks the same question of a protocol. Run make spectra-toolchain first."""
import hashlib
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
JAR = os.path.join(ROOT, ".toolchains", "spectra", "spectra-cli-2023-07-04.jar")
EXPECTED = "7c43f990bac66ad58a022fbccdade86fbe4ccc7475b10d5654a46399100da3fc"
CASES = [("Arbiter.spectra", "realizable"), ("NeverGrant.spectra", "unrealizable")]


def verdict(spec):
    """Spectra's verdict on one specification, with --jtlv (its pure-Java BDDs, no native library)."""
    r = subprocess.run(["java", "-jar", JAR, "-i", spec, "--jtlv"], cwd=os.path.join(ROOT, "examples", "spectra"),
                       capture_output=True, text=True, timeout=300)
    for line in (r.stdout + r.stderr).splitlines():
        if line.startswith("Result: Specification is "):
            return line[len("Result: Specification is "):].strip()
    sys.exit(f"spectra-check: no verdict for {spec}:\n" + "\n".join((r.stdout + r.stderr).splitlines()[-10:]))


def main():
    if not os.path.exists(JAR):
        # optional, as the TLA+ comparison is: said, not failed, where Spectra is not installed
        print("skipped: Spectra is not installed here; run make spectra-toolchain for the Spectra comparison")
        return
    if hashlib.sha256(open(JAR, "rb").read()).hexdigest() != EXPECTED:
        sys.exit("spectra-check: the Spectra jar is not the pinned release")
    for spec, want in CASES:
        t0 = time.monotonic()
        got = verdict(spec)
        if got != want:
            sys.exit(f"spectra-check: {spec} is {got}, expected {want}")
        print(f"ok: Spectra finds {spec} {got} ({time.monotonic() - t0:.1f} s)")


if __name__ == "__main__":
    main()
