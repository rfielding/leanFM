#!/usr/bin/env python3
"""Every protocol the book lists is also drawn (clause selfhost.book.listings).

Finds each listing in book/chapters/*.tex, and in the book/generated files a chapter inputs, that
defines a protocol (a line `protocol Name (Roles) {`). For each protocol whose figure a chapter shows it asks LeanFM's
session_diagram, over MCP (leanfm-mcp --stdio), for the interaction diagram in light and dark, and
writes book/generated/pd-<chapter>-<Name>-<theme>.svg; make book turns them into PDFs. The text drawn
is the listing's own, or for an excerpt (-- from <file>) that file's, so the picture is of exactly the
protocol shown.

--check: fail when a protocol listing is not followed, within WINDOW lines of its chapter, by a
diagram (\\ThemedDiagram, \\includegraphics or a TikZ picture); report each one with the figure line
to add. --self-test checks the scanner.
"""
import glob
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WINDOW = 30
PROTO = re.compile(r"^protocol (\w+) ?\(.*\{\s*$", re.M)
DIAGRAM = re.compile(r"ThemedDiagram|includegraphics|tikzpicture|\\input\{generated/(pd-|[^}]*(interaction|diagram))")


def listings_in(tex):
    return re.findall(r"\\begin\{lstlisting\}[^\n]*\n(.*?)\\end\{lstlisting\}", tex, re.S)


def protocol_listings(chapter):
    """(line, body, names) for each listing in the chapter, or input by it, that defines protocols."""
    lines = open(chapter).read().split("\n")
    out, i = [], 0
    while i < len(lines):
        l, body, end = lines[i], None, i
        if l.strip().startswith("\\begin{lstlisting}"):
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith("\\end{lstlisting}"):
                j += 1
            body, end = "\n".join(lines[i + 1:j]), j
        m = re.search(r"\\(?:input|ToolOutput)\{(generated/[^}]+)\}", l)
        if m:
            f = os.path.join(ROOT, "book", m.group(1) if m.group(1).endswith(".tex") else m.group(1) + ".tex")
            if os.path.exists(f):
                bs = listings_in(open(f).read())
                if bs:
                    body = "\n".join(bs)
        if body is not None:
            names = PROTO.findall(body)
            if names:
                out.append((i + 1, end, body, names))
        i = end + 1
    return out, lines


def source_of(body):
    first = body.strip().split("\n")[0]
    if first.startswith("-- from "):
        path = os.path.join(ROOT, first[len("-- from "):].strip())
        if os.path.exists(path):
            return open(path).read()
    return body


def figure_name(chapter, name):
    return f"pd-{os.path.splitext(os.path.basename(chapter))[0]}-{name}"


def mcp(calls):
    msgs = [{"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-06-18",
            "capabilities": {}, "clientInfo": {"name": "book-protocol-diagrams", "version": "1"}}},
            {"jsonrpc": "2.0", "method": "notifications/initialized"}]
    msgs += [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": n, "arguments": a}}
             for i, (n, a) in enumerate(calls, 1)]
    p = subprocess.run([os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp"), "--stdio", "--root", ROOT], cwd=ROOT,
                       input="".join(json.dumps(m) + "\n" for m in msgs), capture_output=True, text=True, timeout=900)
    replies = {}
    for line in p.stdout.splitlines():
        if line.startswith("{"):
            r = json.loads(line)
            if r.get("jsonrpc") == "2.0":
                replies[r.get("id")] = r
    return [replies.get(i, {}).get("result") for i in range(1, len(calls) + 1)]


def alt_text(text, name):
    """The diagram in words, from the protocol's own lines: its roles, then each message in order.
    No commas: the tagged-PDF alt text is a key-value argument."""
    body = text[text.find(f"protocol {name}"):]
    head = re.match(r"protocol \w+ ?\(([^)]*)\)", body)
    roles = [r.strip() for r in head.group(1).split(",")] if head else []
    depth, end = 0, len(body)
    for i, ch in enumerate(body):
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                end = i
                break
    msgs = re.findall(r"(?:\w+:\s*)?(\w+) from (\w+) to (\w+)", body[:end])
    words = [f"{m} from {a} to {b}" for m, a, b in msgs[:24]]
    more = f"; and {len(msgs) - 24} more messages" if len(msgs) > 24 else ""
    return (f"Interaction diagram of {name}: lifelines {' and '.join(roles)}; " + "; ".join(words) + more + ".").replace(",", "")


def figure_tex(fig, args, svg):
    m = re.search(r'width="([\d.]+)', svg)
    w = min(1.0, (float(m.group(1)) if m else 700) / 720)
    name = args["protocolName"]
    return ("\\begin{figure}[ht]\n\\centering\n"
            f"\\AccessibleFigure{{{alt_text(args['lean'], name)}}}{{\\ThemedDiagram{{width={w:.2f}\\textwidth,height=0.8\\textheight,keepaspectratio}}{{{fig}}}}}\n"
            f"\\caption{{{name} as an interaction diagram, drawn by \\texttt{{session\\_diagram}} from the listing above.}}\n"
            "\\end{figure}\n")


def chapters():
    return sorted(glob.glob(os.path.join(ROOT, "book", "chapters", "*.tex")))


def generate():
    """Draw each protocol whose figure a chapter shows (\\ThemedDiagram{...}{pd-<chapter>-<Name>})."""
    jobs = []
    for ch in chapters():
        found, lines = protocol_listings(ch)
        used = set(re.findall(r"generated/(pd-[\w-]+?)(?:\.tex)?\}", "\n".join(lines)))
        for _, _, body, names in found:
            text = source_of(body)
            for n in [n for n in names if figure_name(ch, n) in used]:
                for theme in ("light", "dark"):
                    jobs.append((figure_name(ch, n), theme, ("session_diagram", {"lean": text, "protocolName": n, "theme": theme})))
    results = mcp([j[2] for j in jobs])
    bad = []
    for (fig, theme, call), r in zip(jobs, results):
        svg = r and not r.get("isError") and (r.get("structuredContent") or {}).get("svg")
        if not svg:
            text = r and "".join(c.get("text", "") for c in r.get("content", []))
            bad.append(f"{fig}: session_diagram gave no picture: {(text or '')[:200]}")
            continue
        open(os.path.join(ROOT, "book", "generated", f"{fig}-{theme}.svg"), "w").write(svg)
        if theme == "light":
            open(os.path.join(ROOT, "book", "generated", f"{fig}.tex"), "w").write(figure_tex(fig, call[1], svg))
    for b in bad:
        print("FAIL:", b)
    print(f"{'ok' if not bad else 'FAIL'}: {len(jobs) // 2 - len(bad) // 2} protocol diagrams written to book/generated/pd-*")
    return 1 if bad else 0


def check():
    missing = []
    for ch in chapters():
        found, lines = protocol_listings(ch)
        for line, end, _, names in found:
            if not DIAGRAM.search("\n".join(lines[end + 1:end + 1 + WINDOW])):
                missing.append(f"{os.path.relpath(ch, ROOT)}:{line}: protocol {', '.join(names)} is listed but not drawn; add "
                               f"\\input{{generated/{figure_name(ch, names[0])}.tex}} after it")
    for m in missing:
        print(m)
    print(f"{'ok' if not missing else 'FAIL'}: book protocol diagrams: {len(missing)} protocol listings without a diagram")
    return 1 if missing else 0


def self_test():
    import tempfile
    d = tempfile.mkdtemp()
    p = os.path.join(d, "c.tex")
    open(p, "w").write("x\n\\begin{lstlisting}[language=LeanFM]\nprotocol P (A, B) {\n  M from A to B;\n}\n\\end{lstlisting}\n\nText.\n")
    found, _ = protocol_listings(p)
    assert [f[3] for f in found] == [["P"]], found
    assert figure_name(p, "P") == "pd-c-P"
    assert source_of("-- from nowhere/x.leanfm\nprotocol P (A) {") .startswith("-- from")
    # a tall drawing is shrunk to its page, keeping its proportions
    tall = figure_tex("pd-c-P", {"lean": "protocol P (A, B) {\n  M from A to B;\n}", "protocolName": "P"}, '<svg width="300" height="2122">')
    assert "width=0.42\\textwidth,height=0.8\\textheight,keepaspectratio" in tall, tall
    print("ok: protocol_diagrams self-test")
    return 0


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        sys.exit(self_test())
    sys.exit(check() if "--check" in sys.argv else generate())
