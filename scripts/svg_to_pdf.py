#!/usr/bin/env python3
"""Turn SVG diagrams that LeanFM generated into PDFs the book can include.

Usage: python3 scripts/svg_to_pdf.py book/generated/lang-*.svg

Each foo.svg becomes foo.pdf beside it, one page exactly the SVG's size, with its own background
(light diagrams for book/main.pdf, dark ones for book/main-dark.pdf). The SVG is rendered by
headless Chromium through Playwright; nothing is redrawn, so the PDF shows what LeanFM drew.
An SVG without a numeric width and height (in px, or in pt as Graphviz writes them) is refused rather
than guessed at.

The same SVG always gives the same bytes (clause selfhost.build.reproducible): Chromium stamps the
time it printed as /CreationDate and /ModDate, so both are set to one fixed date of the same length.

    python3 scripts/svg_to_pdf.py --self-test
"""
import re
import sys
from pathlib import Path


def size(svg: str) -> tuple[float, float]:
    start = svg.find("<svg")
    head = svg[start: svg.find(">", start) + 1]
    w = re.search(r'\bwidth="([0-9.]+)(px|pt)?"', head)
    h = re.search(r'\bheight="([0-9.]+)(px|pt)?"', head)
    if not (w and h):
        raise SystemExit("an SVG needs numeric width and height on its root element")

    def px(m):
        return float(m.group(1)) * (4 / 3 if m.group(2) == "pt" else 1)

    return px(w), px(h)


FIXED = b"D:20000101000000+00'00'"
STAMP = re.compile(rb"/(CreationDate|ModDate) \(D:\d{14}[+-]\d{2}'\d{2}'\)")


def fixed_dates(pdf: bytes) -> bytes:
    """The PDF with its print time replaced by FIXED, byte for byte the same length, so no offset moves."""
    out = STAMP.sub(lambda m: b"/" + m.group(1) + b" (" + FIXED + b")", pdf)
    if len(out) != len(pdf):
        raise SystemExit("svg_to_pdf: a date of another length; the PDF would be corrupted")
    return out


def self_test() -> None:
    a = b"<< /CreationDate (D:20261201155724+00'00') /ModDate (D:20261201175950-05'00') >>"
    b = fixed_dates(a)
    assert len(a) == len(b) and b.count(FIXED) == 2 and b"2026" not in b
    assert size('<svg width="30pt" height="15pt">') == (40.0, 20.0)
    assert size('<svg width="40" height="20">') == (40.0, 20.0)
    assert size('<?xml version="1.0"?>\n<!DOCTYPE svg>\n<svg width="30pt" height="15pt">') == (40.0, 20.0)
    print("ok: svg_to_pdf self-test")


def main(paths: list[str]) -> None:
    if paths == ["--self-test"]:
        return self_test()
    if not paths:
        raise SystemExit(__doc__)
    from playwright.sync_api import sync_playwright

    with sync_playwright() as p:
        browser = p.chromium.launch()
        page = browser.new_page()
        for name in paths:
            src = Path(name)
            svg = src.read_text(encoding="utf-8")
            svg = svg[svg.find("<svg"):]  # without an XML declaration or DOCTYPE, as Graphviz writes
            w, h = size(svg)
            page.set_content(
                "<!doctype html><html><head><style>html,body{margin:0;padding:0}"
                "svg{display:block}</style></head><body>" + svg + "</body></html>"
            )
            out = src.with_suffix(".pdf")
            pdf = page.pdf(width=f"{w}px", height=f"{h}px", print_background=True,
                           margin={"top": "0", "right": "0", "bottom": "0", "left": "0"})
            out.write_bytes(fixed_dates(pdf))
            print(f"wrote {out} ({w:g} x {h:g} px)")
        browser.close()


if __name__ == "__main__":
    main(sys.argv[1:])
