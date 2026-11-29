#!/usr/bin/env python3
"""The book's listings are highlighted by their text (clause selfhost.book.listings).

The rule is LeanFM.BookListing.languageOf's: MCP when the first line is tools/call or resources/read;
LeanFM when a line starts a structure, protocol,
requirements, implementation or deployment block or the first line is -- from a .leanfm or
.protocol file; Protobuf when a line declares the syntax or starts a message, enum or service block or
the first line is a from line naming a .proto file; Lean when a line starts a Lean declaration or command or the first line is -- from a
.lean file; TypeScript when a line starts an exported declaration, an interface or an import from;
YAML for an OpenAPI document or lines of keys and list items; Python when a line is def name(args):; JSON when a line begins with {" or the text, or every nonempty line of it, parses
as JSON and it starts with { or [; Lisp when it starts with ( and, outside strings and ; comments, is
parenthesized forms that balance; otherwise no language. Reads book/chapters/*.tex and
book/generated/*.tex and reports each lstlisting whose language= disagrees (a listing with no
language= takes the default, Lean). --fix rewrites the chapters' listings; generated files are fixed by
their generators. --self-test checks the rule. Exits non-zero when anything is reported.
"""
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BLOCK = re.compile(r"\\begin\{lstlisting\}(\[[^\n]*\])?\n(.*?)\n?\\end\{lstlisting\}", re.S)


def parses(t):
    try:
        json.loads(t)
        return True
    except ValueError:
        return False


def is_json(body):
    t = body.strip()
    if not (t.startswith("{") or t.startswith("[")):
        return False
    return parses(t) or all(parses(l.strip()) for l in t.splitlines() if l.strip())


def is_lisp(body):
    code = "\n".join(l.split(";")[0] for l in body.split("\n")).strip()
    if not code.startswith("("):
        return False
    d, in_str, esc = 0, False, False
    for c in code:
        if in_str:
            if esc: esc = False
            elif c == "\\": esc = True
            elif c == '"': in_str = False
            continue
        if c == '"': in_str = True
        elif c == "(": d += 1
        elif c == ")":
            if d == 0: return False
            d -= 1
        elif d == 0 and not c.isspace(): return False
    return d == 0 and not in_str


def starts_block(l):
    return ((l.startswith("structure ") and l.rstrip().endswith(" where")) or
            (l.startswith("protocol ") and "(" in l and l.rstrip().endswith("{")) or
            l.startswith("requirements {") or
            ((l.startswith("implementation ") or l.startswith("deployment ")) and " of " in l))


def is_leanfm(body):
    lines = body.strip().split("\n")
    first = lines[0].rstrip() if lines else ""
    local_step = lambda t: (t.startswith(("send ", "receive ")) and t.endswith(";") and (" to " in t or " from " in t))
    return any(starts_block(l) for l in lines) or any(local_step(l.strip()) for l in lines) or (
        first.startswith("-- from ") and (first.endswith(".leanfm") or first.endswith(".protocol")))


LEAN_STARTS = ("theorem ", "def ", "inductive ", "namespace ", "import ", "example ", "abbrev ",
               "instance ", "partial def ", "private def ", "@[", "open ", "variable ")


def is_lean(body):
    lines = body.strip().split("\n")
    first = lines[0].rstrip() if lines else ""
    # def name(args): is the book's pseudocode, not Lean, which puts a space before its arguments
    pseudo = lambda l: l.startswith("def ") and "(" in l[4:].split(" ")[0]
    return any(l.startswith(LEAN_STARTS) and not pseudo(l) for l in lines) or (first.startswith("-- from ") and first.endswith(".lean"))


def is_proto(body):
    lines = body.strip().split("\n")
    first = lines[0].rstrip() if lines else ""
    block = lambda l: l.startswith(("message ", "enum ", "service ")) and l.rstrip().endswith("{")
    return any(l.startswith('syntax = "proto') or block(l) for l in lines) or (
        first.startswith(("// from ", "-- from ")) and first.endswith(".proto"))


def is_mcp(body):
    return body.strip().startswith(("tools/call ", "resources/read "))


def is_python(body):
    for l in body.split("\n"):
        l = l.lstrip()
        if l.startswith("def ") and "(" in l[4:].split(" ")[0] and l.split("#")[0].rstrip().endswith(":"):
            return True
    return False


def has_json_line(body):
    return any(l.lstrip().startswith('{"') for l in body.split("\n"))


def is_yaml(body):
    lines = [l for l in body.strip().split("\n") if l.strip()]

    def key(l):
        t = l.lstrip()
        if t.startswith("- "):
            t = t[2:]
        k, sep, r = t.partition(":")
        return bool(k) and bool(sep) and " " not in k and not k.startswith(("{", "(")) and (r == "" or r.startswith(" "))

    if any(l.startswith("openapi:") for l in lines):
        return True
    nested = any(l.startswith((" ", "- ")) for l in lines)
    return (len(lines) >= 2 and nested and not lines[0].startswith(" ") and key(lines[0]) and
            all(key(l) or l.lstrip().startswith("- ") for l in lines))


TS_STARTS = ("export class ", "export interface ", "export function ", "export const ", "export type ", "interface ",
             "export abstract class ", "export default ")


def is_typescript(body):
    return any(l.startswith(TS_STARTS) or (l.startswith("import ") and " from " in l) for l in body.split("\n"))


def language_of(body):
    return ("MCP" if is_mcp(body) else "LeanFM" if is_leanfm(body) else "Protobuf" if is_proto(body) else
            "Lean" if is_lean(body) else "Python" if is_python(body) else
            "TypeScript" if is_typescript(body) else "YAML" if is_yaml(body) else
            "JSON" if is_json(body) or has_json_line(body) else "Lisp" if is_lisp(body) else "{}")


def opts_language(opts):
    m = re.search(r"language=(\{\}|[A-Za-z]+)", opts or "")
    return m.group(1) if m else None


def check(path, fix=False):
    text = open(path).read()
    issues = []

    def visit(m):
        opts, body = m.group(1) or "", m.group(2)
        have, want = opts_language(opts), language_of(body)
        if have == want or (have is None and want in ("{}", "Lean")):
            return m.group(0)
        line = text[:m.start()].count("\n") + 1
        issues.append(f"{os.path.relpath(path, ROOT)}:{line}: language={have} but the text is {want}")
        if have:
            opts = re.sub(r"language=(\{\}|[A-Za-z]+)", lambda _: "language=" + want, opts, count=1)
        else:
            opts = "[language=" + want + ("," + opts[1:] if opts else "]")
        return m.group(0).replace("\\begin{lstlisting}" + (m.group(1) or ""), "\\begin{lstlisting}" + opts, 1)

    new = BLOCK.sub(visit, text)
    if fix and new != text:
        open(path, "w").write(new)
    return issues


def self_test():
    assert language_of('{"a": 1}') == "JSON"
    assert language_of('{"a": 1}\n{"b": [true, null]}') == "JSON"
    assert language_of("(always (implies (on A) (eventually (on B))))") == "Lisp"
    assert language_of("; a comment\n(define (f x) (+ x 1))\n(f 2)") == "Lisp"
    assert language_of('(at "a ( b")') == "Lisp"
    assert language_of("(a) then words") == "{}"
    assert language_of("protocol P where") == "{}"
    assert language_of("protocol Ping(A, B) {\n  A -> B : Ping\n}") == "LeanFM"
    assert language_of('-- from x/Y.leanfm\n  "R" => proof "T";') == "LeanFM"
    assert language_of("structure S where\n  x : Nat") == "LeanFM"
    assert language_of("send CreateOrder to Shop;\noffer {\n  receive Quote from Shop;\n}") == "LeanFM"
    assert language_of("theorem t : 1 = 1 := rfl") == "Lean"
    assert language_of('tools/call session_check\n{"lean": "x"}\n\nanswer (excerpt)\n{"verdict": "ok"}') == "MCP"
    assert language_of('syntax = "proto3";\nmessage Ping {\n  string id = 1;\n}') == "Protobuf"
    assert language_of("def sat(f):   # pseudocode") == "Python"
    assert language_of('openapi: "3.1.0"\ninfo:\n  title: "x"') == "YAML"
    assert language_of("export class A extends B {\n}") == "TypeScript"
    assert language_of("a:\n  b: 1\n  - c") == "YAML"
    assert language_of("A: the first\nB: the second") == "{}"
    assert language_of("Note: a sentence with spaces here") == "{}"
    assert language_of('a log:\n{"id": "e1"}') == "JSON"
    assert language_of("-- from LeanFM/CTL.lean\n  | .ex f => x") == "Lean"
    assert language_of("{ not json") == "{}"
    print("ok: book_listing_languages self-test")


def main():
    if "--self-test" in sys.argv:
        self_test(); return 0
    fix = "--fix" in sys.argv
    chapters = sorted(glob.glob(os.path.join(ROOT, "book", "chapters", "*.tex"))) + [os.path.join(ROOT, "book", "main.tex")]
    generated = sorted(glob.glob(os.path.join(ROOT, "book", "generated", "*.tex")))
    issues = [i for f in chapters for i in check(f, fix)] + [i for f in generated for i in check(f)]
    for i in issues:
        print(i)
    print(f"{'ok' if not issues else 'FAIL'}: book listing languages: {len(issues)} listings disagree with their text")
    return 1 if issues else 0


if __name__ == "__main__":
    sys.exit(main())
