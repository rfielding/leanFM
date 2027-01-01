#!/usr/bin/env python3
"""The book's implicit structure (clause selfhost.book.structure): a prose paragraph is roughly five
sentences, and about five paragraphs in a row start a new subsection titled for the next idea.

Reads book/main.tex's preface and book/chapters/*.tex. A paragraph is a run of prose lines between
blank lines; listings, figures, tables, tool outputs and other environments are not prose and do not
count, but they do not break a run of paragraphs either. Reports each paragraph over MAX_SENTENCES
sentences, two neighbouring paragraphs with nothing between them that together have at most five
(join them), and each run of
more than MAX_RUN paragraphs with no \\section, \\subsection or \\subsubsection.

Over the whole book, in reading order, it also reports a term used before the \\defn that defines it (a
sentence that refers to another chapter or section may look ahead), a sentence of MIN_REPEAT words or
more written twice, and a generated listing or picture printed twice.
Usage: book_structure_check.py [--strict] [files...]; --strict exits non-zero when anything is reported.
With files, only those files' paragraphs are checked.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAX_SENTENCES = 7
MAX_RUN = 8
MIN_REPEAT = 8
# words every reader knows, which the book sharpens where it defines them: an earlier use is no riddle
EVERYDAY = {"claim", "guarantee", "message", "label", "run", "log", "implementation", "interface", "island", "core"}
HEADING = re.compile(r"\\(chapter|section|subsection|subsubsection|paragraph)\*?\{")
SKIP_ENVS = ("lstlisting", "figure", "table", "tabular", "longtable", "verbatim", "align", "equation",
             "itemize", "enumerate", "description", "center", "minipage", "tikzpicture", "quote")


def blocks(text):
    """Prose paragraphs and headings, in order: ("h", title) or ("p", text, line)."""
    out, cur, start, depth = [], [], 0, 0
    def flush():
        nonlocal cur
        if cur:
            out.append(("p", " ".join(cur), start))
        cur = []
    for n, raw in enumerate(text.splitlines(), 1):
        line = raw.split("%")[0] if not raw.lstrip().startswith("\\%") else raw
        s = line.strip()
        if any(s.startswith("\\begin{" + e) for e in SKIP_ENVS):
            flush(); depth += 1; out.append(("e", s, n))
        if depth:
            if any(("\\end{" + e) in s for e in SKIP_ENVS):
                depth -= 1
            continue
        if HEADING.match(s):
            flush(); out.append(("h", s, n)); continue
        if not s:
            flush(); continue
        if s.startswith("\\") and not re.match(r"\\(emph|defn|texttt|textsf|textbf|sloppy|noindent|S\b|ref|cite)", s):
            # a command line (\ToolOutput, \label, \input, \ToolShot ...) is not prose
            flush(); out.append(("e", s, n)); continue
        if not cur:
            start = n
        cur.append(s)
    flush()
    return out


def sentences(p):
    t = re.sub(r"\\[a-zA-Z]+\*?(\[[^\]]*\])?", "", p)
    t = re.sub(r"\b(e\.g|i\.e|etc|vs|cf)\.", "", t)
    t = re.sub(r"\d\.\d", "", t)
    return max(1, len(re.findall(r"[.!?](?=[\s})]|$)", t)))


def check(path):
    issues = []
    text = open(path).read()
    if path.endswith("main.tex"):
        a, b = text.find("\\chapter*{Preface}"), text.find("\\mainmatter")
        if a < 0 or b < 0:
            return issues
        text = "\n" * text[:a].count("\n") + text[a:b]
    run, run_start, prev = 0, 0, None
    for blk in blocks(text):
        if blk[0] == "h":
            run = 0; prev = None; continue
        if blk[0] == "e":
            prev = None; continue
        _, p, line = blk
        k = sentences(p)
        if prev is not None and prev + k <= 5 and not p.rstrip().endswith(":"):
            issues.append(f"{os.path.relpath(path, ROOT)}:{line}: a paragraph of {k} after one of {prev}, with nothing between: join them (aim for about 5)")
        prev = k
        if k > MAX_SENTENCES:
            issues.append(f"{os.path.relpath(path, ROOT)}:{line}: a paragraph of {k} sentences (aim for about 5)")
        run += 1
        if run == 1:
            run_start = line
        if run == MAX_RUN + 1:
            issues.append(f"{os.path.relpath(path, ROOT)}:{run_start}: more than {MAX_RUN} paragraphs without a subsection (aim for one about every 5)")
    return issues


def reading_order():
    """The preface and the chapters main.tex includes, in order, as (path, text)."""
    main = open(os.path.join(ROOT, "book", "main.tex")).read()
    a, b = main.find("\\chapter*{Preface}"), main.find("\\mainmatter")
    out = [("book/main.tex", "\n" * main[:a].count("\n") + main[a:b])]
    for c in re.findall(r"^\\include\{(chapters/[\w-]+)\}", main, re.M):
        out.append((f"book/{c}.tex", open(os.path.join(ROOT, "book", c + ".tex")).read()))
    return out


def whole_book(order):
    """What only the whole book shows: terms before their definitions, and things said or shown twice."""
    issues, prose, defs, said, shown = [], [], {}, {}, {}
    blank = lambda m: re.sub(r"[^\n]", " ", m.group(0))
    for k, (path, text) in enumerate(order):
        for m in re.finditer(r"\\(?:ToolOutput|input)\{([^{}]*)\}|\\ThemedDiagram\{[^{}]*\}\{([^{}]*)\}|\\ToolShot\{[^{}]*\}\{([^{}]*)\}", text):
            name = next(g for g in m.groups() if g)
            line = text[:m.start()].count("\n") + 1
            if name in shown:
                issues.append(f"{path}:{line}: {name} is already printed at {shown[name]}")
            shown.setdefault(name, f"{path}:{line}")
        for kind, *rest in blocks(text):
            if kind != "p":
                continue
            for s in re.split(r"(?<=[.!?])\s+", rest[0]):
                words = re.findall(r"[A-Za-z0-9+']+", s)
                key = " ".join(words).lower()
                if len(words) >= MIN_REPEAT and key in said:
                    issues.append(f"{path}:{rest[1]}: a sentence already written at {said[key]}: {s[:70]}")
                said.setdefault(key, f"{path}:{rest[1]}")
        t = re.sub(r"(?<!\\)%.*", blank, text)
        t = re.sub(r"\\begin\{(lstlisting|tabular|verbatim|tikzpicture)\}.*?\\end\{\1\}", blank, t, flags=re.S)
        t = re.sub(r"\\begin\{\w+\}\[[^\]]*\]", blank, t)
        t = re.sub(r"\\(chapter|section|subsection|subsubsection|paragraph|AccessibleFigure|texttt|label|input|ToolOutput|caption)\*?(\[[^\]]*\])?\{[^{}]*\}", blank, t)
        prose.append(t)
        for m in re.finditer(r"\\defn(?:\[([^\]]*)\])?\{([^{}]*)\}", t):
            # a term printed as code is blank here, and goes by its index key
            for term in {m.group(1) or m.group(2), m.group(2)} - {""}:
                if term.strip():
                    defs.setdefault(term.replace("\\", "").lower(), (k, m.start()))
    for term, (k, at) in defs.items():
        if term in EVERYDAY or term.rstrip("s") in EVERYDAY:
            continue
        use = re.compile(r"(?<![\w\\{-])" + re.escape(term) + r"(s|es)?(?![\w-])", re.I)
        for j in range(k + 1):
            t = prose[j]
            for m in use.finditer(t, 0, at if j == k else len(t)):
                start = max(t.rfind(c, 0, m.start()) for c in (". ", ".\n", "? ", "\n\n")) + 1
                ends = [e for e in (t.find(c, m.end()) for c in (". ", ".\n", "? ", "\n\n")) if e >= 0]
                if "\\ref{" in t[start:min(ends, default=len(t))] or "\\defn" in t[start:m.start()]:
                    continue
                where = f"{order[k][0]}:{prose[k][:at].count(chr(10)) + 1}"
                issues.append(f"{order[j][0]}:{t[:m.start()].count(chr(10)) + 1}: uses {m.group(0)}, which {where} defines")
    return issues


def self_test():
    import tempfile
    def issues(body):
        with tempfile.NamedTemporaryFile("w", suffix=".tex", delete=False) as f:
            f.write("\\chapter{T}\n\n" + body)
        try:
            return check(f.name)
        finally:
            os.unlink(f.name)
    para = lambda k: " ".join(f"Sentence {i}." for i in range(k))
    assert any("8 sentences" in i for i in issues(para(8))), "a long paragraph is reported"
    assert any("join" in i for i in issues(para(2) + "\n\n" + para(2))), "two short neighbours are reported"
    listing = "\n\n\\begin{lstlisting}\nOne. Two. Three. Four. Five. Six. Seven. Eight.\n\\end{lstlisting}\n\n"
    assert issues(para(2) + listing + para(2)) == [], "a listing between them, and its lines, are not prose"
    assert any("without a subsection" in i for i in issues("\n\n".join(para(5) for _ in range(9)))), "nine paragraphs are reported"
    assert issues("\n\n".join(para(5) for _ in range(8))) == [], "eight paragraphs are not"
    define = ("b.tex", "A \\defn{deadlock} is a wait that never ends.\n")
    book = lambda first: whole_book([("a.tex", first), define])
    assert any("uses deadlocks" in i for i in book("It finds deadlocks.\n")), "a term used before its definition is reported"
    assert book("It finds deadlocks (Chapter~\\ref{ch:b}).\n") == [], "a sentence that says where may look ahead"
    assert book("It finds waits.\n\n\\section{No deadlock}\n") == [], "a heading may name what its section defines"
    code = ("b.tex", "A \\defn[sorry]{\\texttt{sorry}} is not shown yet.\n")
    assert whole_book([("a.tex", "It finds waits.\n"), code]) == [], "a term printed as code goes by its index key"
    assert any("uses sorry" in i for i in whole_book([("a.tex", "It stays sorry.\n"), code])), "and is still looked for"
    twice = "The shop never charges a card that it has not been given.\n"
    assert any("already written" in i for i in whole_book([("a.tex", twice), ("b.tex", twice)])), "a repeated sentence is reported"
    assert any("already printed" in i for i in whole_book([("a.tex", "\\ToolOutput{g/x.tex}\n"), ("b.tex", "\\ToolOutput{g/x.tex}\n")])), "a listing printed twice is reported"
    print("ok: book_structure_check self-test")


def main():
    if "--self-test" in sys.argv:
        self_test(); return 0
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    files = args or [os.path.join(ROOT, "book", "main.tex")] + sorted(glob.glob(os.path.join(ROOT, "book", "chapters", "*.tex")))
    issues = [i for f in files for i in check(f)] + ([] if args else whole_book(reading_order()))
    for i in issues:
        print(i)
    print(f"{'ok' if not issues else 'warning'}: book structure: {len(issues)} reports in {len(files)} files (paragraphs and headings{'' if args else ', terms before their definitions, repeats'})")
    return 1 if issues and "--strict" in sys.argv else 0


if __name__ == "__main__":
    sys.exit(main())
