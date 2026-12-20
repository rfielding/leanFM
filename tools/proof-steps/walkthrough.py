"""A Paperproof-style walkthrough of a Lean file (selfhost.mcp.proof-view): one page that steps through
every tactic, hypotheses as green boxes and goals as red, new facts sliding in, changed ones flashing,
the old goal struck through above the new one, a closed goal stamped. It reads the steps
scripts/proof_steps.py recorded and a notes file (chapters in order with their declarations, an
introduction per declaration, and notes on chosen steps keyed name#index), and stops when a declaration
is in no chapter or a chapter names one that is not in the file. The page is self-contained, with no
network access, and sets every text from the data as text.
Usage: walkthrough.py STEPS.json NOTES.json OUT.html TITLE"""
import html
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def build(steps_path, notes_path, out, title):
    d = json.load(open(steps_path, encoding="utf-8"))
    notes = json.load(open(notes_path, encoding="utf-8"))
    short = lambda name: name.split(".")[-1]
    by = {short(x["name"]): x for x in d["declarations"]}
    chapters, seen = [], set()
    for c in notes["chapters"]:
        decls = []
        for n in c["decls"]:
            if n not in by:
                sys.exit(f"walkthrough: chapter {c['title']!r} names {n}, which is not a declaration with steps")
            x = by[n]; seen.add(n)
            decls.append({"name": n, "line": x["line"], "statement": x["statement"], "intro": notes["intro"].get(n, ""),
                          "steps": [{"t": s["tactic"], "line": s["line"], "depth": s["depth"], "head": s["head"],
                                     "before": s["before"], "after": s["after"],
                                     "note": notes["steps"].get(f"{n}#{i}", "")} for i, s in enumerate(x["steps"])]})
        chapters.append({"title": c["title"], "text": c["text"], "decls": decls})
    missing = sorted(set(by) - seen)
    if missing:
        sys.exit(f"walkthrough: declarations in no chapter: {', '.join(missing)}")
    data = {"title": title, "chapters": chapters, "toolchain": d["toolchain"], "axioms": notes.get("axioms", "see #print axioms")}
    page = open(os.path.join(HERE, "Walkthrough.html"), encoding="utf-8").read()
    page = page.replace("/*TITLE*/", html.escape(title)).replace("/*DATA*/null", json.dumps(data, ensure_ascii=False).replace("</", "<\\/"))
    open(out, "w", encoding="utf-8").write(page)
    return len(seen), sum(len(x["steps"]) for x in d["declarations"])


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    n, k = build(*sys.argv[1:])
    print(f"walkthrough: {n} declarations, {k} steps: {sys.argv[3]}")
