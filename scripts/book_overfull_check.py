#!/usr/bin/env python3
"""make book's guard on the page: no box in the book may stick out of the text block by more than
LIMIT points, which is visible on the page (a table or listing running into the margin), and no float
may be taller than its page, which LaTeX cuts off (clause selfhost.book.listings). Reads the LaTeX
logs of the last build and names each offender with its source file and line."""
import re
import sys

LIMIT = 10.0


def offenders(log):
    out = []
    for m in re.finditer(r"Overfull \\hbox \(([\d.]+)pt too wide\) (?:in paragraph at lines|detected at line) (\d+)", log):
        if float(m.group(1)) > LIMIT:
            files = re.findall(r"\((\./[^\s()]+\.tex)", log[:m.start()])
            out.append(f"{files[-1] if files else '?'}:{m.group(2)} sticks out {float(m.group(1)):.1f}pt")
    for m in re.finditer(r"Float too large for page by ([\d.]+)pt on input line (\d+)", log):
        files = re.findall(r"\((\./[^\s()]+\.tex)", log[:m.start()])
        out.append(f"{files[-1] if files else '?'}:{m.group(2)} a float {float(m.group(1)):.1f}pt taller than its page")
    return out


def self_test():
    log = "(./chapters/a.tex\nOverfull \\hbox (70.6pt too wide) detected at line 3\nOverfull \\hbox (1.2pt too wide) detected at line 9\n"
    assert offenders(log) == ["./chapters/a.tex:3 sticks out 70.6pt"], offenders(log)
    tall = "(./generated/pd-x.tex\nLaTeX Warning: Float too large for page by 27.9pt on input line 5.\n"
    assert offenders(tall) == ["./generated/pd-x.tex:5 a float 27.9pt taller than its page"], offenders(tall)
    print("ok: book_overfull_check self-test")


def main(paths):
    if "--self-test" in paths:
        self_test()
        return 0
    bad = []
    for p in paths:
        bad += [f"{p}: {o}" for o in offenders(open(p, errors="replace").read())]
    for b in bad:
        print("FAIL:", b)
    print(f"{'ok' if not bad else 'FAIL'}: book page: {len(bad)} boxes stick out more than {LIMIT:.0f}pt or floats are taller than their page")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
