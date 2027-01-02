#!/usr/bin/env python3
"""LeanFM's session-type language, compiled down to CTL, in one file (clause selfhost.session.python).

A second implementation, written apart from LeanFM with Python's standard library only. It reads a
protocol text as LeanFM's tools do, and turns one session of its main protocol into CTL:

1. the global type, as LeanFM.Session.Text builds it;
2. the state graph, as Global.stateGraph explores it: a state is the protocol left to run with the
   message ids it has bound;
3. the checker model, as Logic.buildModel makes it: a node is a state and the message that reached
   it, and a state where the session may stop (or that is stuck) repeats forever;
4. the protocol's transition rules: one CTL rule per class of the model's coarsest bisimulation,
   saying which next classes are possible and that nothing else is.

A CTL formula over the model is decided as LeanFM decides it, so a verdict here can be compared with
session_ctl's.

    python3 -I python/session_ctl.py check FILE FORMULA [--protocol NAME]
    python3 -I python/session_ctl.py graph FILE [--protocol NAME]      the state graph, as JSON
    python3 -I python/session_ctl.py compile FILE [--protocol NAME]    the protocol as CTL rules
    python3 -I python/session_ctl.py --self-test                       the recorded cases
    python3 -I python/session_ctl.py --record [URL]                    re-record them from session_ctl

FORMULA is an s-expression, such as "(always (implies (on Ask) (inevitably (on Answer))))", or JSON.
Atoms: (on M), the message M has just been delivered; stop, the session may stop here; start, no
message yet; (state M) and (state M stop); violated, the step just taken was marked breach.
"""
import functools
import json
import os
import sys
from collections import deque

sys.setrecursionlimit(20000)

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = os.path.join(HERE, "session_ctl_cases.json")
UNTIL = "\u0001until "  # marks the body of an accept block that a message ends
MAX_STATES = 20000


class Refused(Exception):
    """Something this implementation does not read, or a bound it stopped at."""


# ---------------------------------------------------------------------------------------------
# Reading the text
# ---------------------------------------------------------------------------------------------

def tokens(text):
    """Identifiers (dotted, or in guillemets), numbers, strings and symbols; comments dropped.
    Each token is (kind, value): kind is 'id', 'num', 'str' or 'sym'."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif c == '"':
            j, acc = i + 1, []
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n:
                    acc.append(text[j + 1])
                    j += 2
                else:
                    acc.append(text[j])
                    j += 1
            out.append(("str", "".join(acc)))
            i = j + 1
        elif c == "«":
            j = text.index("»", i)
            out.append(("id", text[i + 1:j]))
            i = j + 1
        elif c.isalpha() or c == "_" or ord(c) > 127:
            j = i
            while j < n and (text[j].isalnum() or text[j] in "_'!?." or ord(text[j]) > 127):
                j += 1
            word = text[i:j]
            # a trailing dot ends a sentence, not a name
            while word.endswith("."):
                word, j = word[:-1], j - 1
            out.append(("id", word))
            i = j
        elif c.isdigit():
            j = i
            while j < n and text[j].isdigit():
                j += 1
            out.append(("num", int(text[i:j])))
            i = j
        else:
            out.append(("sym", c))
            i += 1
    return out


class Reader:
    """A cursor over the tokens."""

    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        j = self.i + k
        return self.t[j] if j < len(self.t) else (None, None)

    def is_word(self, w, k=0):
        return self.peek(k) == ("id", w)

    def is_sym(self, s, k=0):
        return self.peek(k) == ("sym", s)

    def take(self):
        tok = self.peek()
        if tok[0] is None:
            raise Refused("the text ends early")
        self.i += 1
        return tok

    def word(self, w):
        tok = self.take()
        if tok != ("id", w):
            raise Refused(f"expected {w}, found {tok[1]!r}")

    def sym(self, s):
        tok = self.take()
        if tok != ("sym", s):
            raise Refused(f"expected {s}, found {tok[1]!r}")

    def ident(self, what):
        kind, v = self.take()
        if kind != "id":
            raise Refused(f"expected {what}, found {v!r}")
        return v

    def number(self):
        kind, v = self.take()
        if kind != "num":
            raise Refused(f"expected a number, found {v!r}")
        return v

    def skip_balanced(self):
        """Skip a { ... } block, the reader at its opening brace."""
        self.sym("{")
        depth = 1
        while depth:
            kind, v = self.take()
            if kind == "sym" and v == "{":
                depth += 1
            elif kind == "sym" and v == "}":
                depth -= 1

    def skip_to_semicolon(self):
        """Skip to the ; that ends a statement, outside brackets."""
        depth = 0
        while True:
            kind, v = self.take()
            if kind == "sym" and v in "([{":
                depth += 1
            elif kind == "sym" and v in ")]}":
                depth -= 1
            elif kind == "sym" and v == ";" and depth == 0:
                return


# Statements, as LeanFM.Session.Text.Stmt has them (the ones that shape a session):
#   ("msg", id, label, src, dst, cause, breach)    ("event", label, role)
#   ("choice", [branches])   ("par", [branches])   ("join", n, [branches])
#   ("loop", name, body)     ("bounded", name, n, body, otherwise)   ("cont", name)
#   ("sessions", body)       ("group", name, body)  ("incl", name, [roles])

TOP_SKIPPED = {"require", "system", "deployment", "requirements", "implementation"}


def read_file(text):
    """Every protocol of the text, in order: (name, roles, body)."""
    r = Reader(tokens(text))
    protos = []
    while r.peek()[0] is not None:
        if r.is_word("protocol") and r.peek(1)[0] == "id" and r.is_sym("(", 2):
            protos.append(read_protocol(r))
        elif r.peek()[0] == "id" and r.peek()[1] in TOP_SKIPPED:
            # a block: skip to its braces, then past them
            while not r.is_sym("{"):
                r.take()
            r.skip_balanced()
        else:
            r.take()  # imports, structures, Lean declarations: nothing of a session
    if not protos:
        raise Refused("the text defines no protocol")
    return protos


def read_protocol(r):
    r.word("protocol")
    name = r.ident("a protocol name")
    r.sym("(")
    roles = []
    while not r.is_sym(")"):
        roles.append(r.ident("a role"))
        if r.is_sym("["):  # an inbox size: read by session_realizable only
            r.sym("[")
            r.number()
            r.sym("]")
        if r.is_word("tls") or r.is_word("mtls"):  # the TLS it demands: read by (identified ...) only
            r.take()
        if r.is_sym(","):
            r.sym(",")
    r.sym(")")
    if r.is_word("version"):
        r.take()
        r.number()
    if r.is_word("given"):
        r.take()
        while r.peek()[0] == "id" and not r.is_sym("{"):
            r.take()
    return name, roles, unroll(read_block(r))


def read_block(r):
    r.sym("{")
    body = []
    while not r.is_sym("}"):
        body.append(read_stmt(r))
    r.sym("}")
    return body


def read_branches(r, sep):
    bs = [read_block(r)]
    while r.is_word(sep):
        r.take()
        bs.append(read_block(r))
    return bs


def read_stmt(r):
    """One statement, the forms tried in the grammar's order: keyword forms first, messages last."""
    w = r.peek()[1] if r.peek()[0] == "id" else None
    if w == "clock" and r.peek(1)[0] == "id" and r.is_sym("=", 2):
        r.skip_to_semicolon()
        return None
    if w == "obligation" and r.peek(1)[0] == "id" and r.is_word("on", 2):
        while not r.is_sym("{"):
            r.take()
        r.skip_balanced()
        return None
    if w == "accrue" and (r.peek(1)[0] == "num" or r.is_sym("{", 1) or r.is_sym("-", 1)):
        r.skip_to_semicolon()
        return None
    if w == "choice" and r.is_word("at", 1):
        # choice at R using declared("n") { probability p: ... } or { ... }: a choice
        r.take(); r.take(); r.ident("a role"); r.word("using"); r.word("declared")
        r.sym("("); r.take(); r.sym(")")
        bs = [read_weighted(r)]
        while r.is_word("or"):
            r.take()
            bs.append(read_weighted(r))
        return ("choice", bs)
    if w == "choice" and r.is_sym("{", 1):
        r.take()
        return ("choice", read_branches(r, "or"))
    if w in ("parallel", "par") and r.is_sym("{", 1):
        r.take()
        return ("par", read_branches(r, "and"))
    if w == "accept" and r.is_word("until", 1):
        r.take(); r.take()
        return ("sessions", [("group", UNTIL + r.ident("the message that ends the sessions"), read_block(r))])
    if w == "accept" and r.is_word("by", 1):
        r.take(); r.take(); r.ident("a session key")
        return ("sessions", read_block(r))
    if w == "accept" and r.is_sym("{", 1):
        r.take()
        return ("sessions", read_block(r))
    if w == "join" and r.peek(1)[0] == "num":
        r.take()
        need = r.number()
        r.word("of")
        return ("join", need, read_branches(r, "and"))
    if w in ("loop", "rec") and r.peek(1)[0] == "id" and r.is_word("at", 2):
        r.take()
        name = r.ident("a loop name")
        r.word("at"); r.word("most")
        n = r.number()
        body = read_block(r)
        other = []
        if r.is_word("otherwise"):
            r.take()
            other = read_block(r)
        return ("bounded", name, n, body, other)
    if w in ("loop", "rec") and r.peek(1)[0] == "id" and r.is_sym("{", 2):
        r.take()
        name = r.ident("a loop name")
        return ("loop", name, read_block(r))
    if w == "group" and r.peek(1)[0] == "id" and r.is_sym("{", 2):
        r.take()
        name = r.ident("a group name")
        return ("group", name, read_block(r))
    if w == "continue" and r.peek(1)[0] == "id" and r.is_sym(";", 2):
        r.take()
        name = r.ident("a loop name")
        r.sym(";")
        return ("cont", name)
    if w == "include" and r.peek(1)[0] == "id":
        r.take()
        name = r.ident("a protocol name")
        args = []
        while r.peek()[0] == "id" and not r.is_word("with"):
            args.append(r.take()[1])
        if r.is_word("with"):
            r.skip_to_semicolon()  # bindings of given fields: no part of a session's order
        else:
            r.sym(";")
        return ("incl", name, args)
    if r.peek()[0] == "id" and r.is_word("at", 1):
        label = r.take()[1]
        r.take()
        role = r.ident("a role")
        if not r.is_sym(";"):
            r.skip_to_semicolon()  # its timing
        else:
            r.sym(";")
        return ("event", label, role)
    return read_msg(r)


def read_weighted(r):
    r.sym("{")
    if r.is_word("probability"):
        r.take()
        r.number()
        if r.is_sym("/"):
            r.sym("/")
            r.number()
        r.sym(":")
    body = []
    while not r.is_sym("}"):
        body.append(read_stmt(r))
    r.sym("}")
    return body


def read_msg(r):
    """x: Label from A to B cause y route "..." status 201 media "..." amount ... at/after ...
    where condition breach handled by f;"""
    mid = None
    if r.peek()[0] == "id" and r.is_sym(":", 1):
        mid = r.take()[1]
        r.sym(":")
    label = r.ident("a message label or a statement")
    if not r.is_word("from"):
        raise Refused(f"{label}: not a statement this implementation reads")
    r.take()
    src = r.ident("the sending role")
    r.word("to")
    dst = r.ident("the receiving role")
    cause = None
    if r.is_word("cause"):
        r.take()
        cause = r.ident("a message id")
    breach = False
    depth = 0
    while True:
        kind, v = r.take()
        if kind == "sym" and v in "([{":
            depth += 1
        elif kind == "sym" and v in ")]}":
            depth -= 1
        elif depth == 0 and kind == "id" and v == "where":
            # the condition runs to the ; and takes any breach after it, as the grammar's does
            r.skip_to_semicolon()
            break
        elif depth == 0 and kind == "id" and v == "breach":
            breach = True
        elif depth == 0 and kind == "sym" and v == ";":
            break
    return ("msg", mid, label, src, dst, cause, breach)


def declared_ids(body):
    out = []
    for s in body:
        if s is None:
            continue
        if s[0] == "msg" and s[1]:
            out.append(s[1])
        for b in children(s):
            out += declared_ids(b)
    return out


def children(s):
    """The statement lists inside a statement."""
    k = s[0]
    if k in ("choice", "par"):
        return s[1]
    if k == "join":
        return s[2]
    if k in ("loop", "group"):
        return [s[2]]
    if k == "sessions":
        return [s[1]]
    if k == "bounded":
        return [s[3], s[4]]
    return []


def rename_ids(ids, sfx, body):
    def r(x):
        return x + sfx if x in ids else x

    def go(s):
        if s is None:
            return None
        k = s[0]
        if k == "msg":
            return ("msg", r(s[1]) if s[1] else None, s[2], s[3], s[4], r(s[5]) if s[5] else None, s[6])
        if k in ("choice", "par"):
            return (k, [rename_ids(ids, sfx, b) for b in s[1]])
        if k == "join":
            return (k, s[1], [rename_ids(ids, sfx, b) for b in s[2]])
        if k in ("loop", "group"):
            return (k, s[1], rename_ids(ids, sfx, s[2]))
        if k == "sessions":
            return (k, rename_ids(ids, sfx, s[1]))
        if k == "bounded":
            return (k, s[1], s[2], rename_ids(ids, sfx, s[3]), rename_ids(ids, sfx, s[4]))
        return s
    return [go(s) for s in body]


def splice(name, nxt, body):
    """Each `continue name` (not inside a loop of that name) replaced by the statements nxt."""
    out = []
    for s in body:
        if s is not None and s[0] == "cont" and s[1] == name:
            out += nxt
            continue
        if s is not None:
            k = s[0]
            if k in ("choice", "par"):
                s = (k, [splice(name, nxt, b) for b in s[1]])
            elif k == "join":
                s = (k, s[1], [splice(name, nxt, b) for b in s[2]])
            elif k == "loop" and s[1] != name:
                s = (k, s[1], splice(name, nxt, s[2]))
            elif k == "group":
                s = (k, s[1], splice(name, nxt, s[2]))
            elif k == "sessions":
                s = (k, splice(name, nxt, s[1]))
        out.append(s)
    return out


def unroll(body):
    """Every bounded loop as explicit copies: copy k continues into copy k+1, copy N into otherwise."""
    out = []
    for s in body:
        if s is None:
            out.append(s)
            continue
        k = s[0]
        if k == "bounded":
            _, name, n, b, other = s
            ids = declared_ids(b)
            b, other = unroll(b), unroll(other)

            def copy(i):
                mine = b if i == 1 else rename_ids(ids, f"_{i}", b)
                return splice(name, other if i >= n else copy(i + 1), mine)
            out += copy(1)
            continue
        if k in ("choice", "par"):
            s = (k, [unroll(x) for x in s[1]])
        elif k == "join":
            s = (k, s[1], [unroll(x) for x in s[2]])
        elif k in ("loop", "group"):
            s = (k, s[1], unroll(s[2]))
        elif k == "sessions":
            s = (k, unroll(s[1]))
        out.append(s)
    return out


# ---------------------------------------------------------------------------------------------
# Global types (LeanFM.Session.Global), as immutable tuples; UNTIL marks the body of accept until M
# ---------------------------------------------------------------------------------------------
#   ("done",)   ("msg", (id, label, src, dst, cause), breach, k)   ("act", role, label, k)
#   ("choice", (branches), k)   ("par", (branches), k)   ("join", n, (branches), k)
#   ("loop", name, body)   ("var", name)   ("sessions", body, k)   ("box", name, body, k)

DONE = ("done",)
REENTRY = "\u0001reentry"


def peel(b):
    """The messages that end the sessions of an accept block with this body, and the body unmarked."""
    ls = ()
    while b[0] == "box" and b[3] == DONE and b[1].startswith(UNTIL):
        ls, b = ls + (b[1][len(UNTIL):],), b[2]
    return ls, b


def until_each(ls, b):
    """A body marked as ended by each of ls that does not mark it already."""
    own = peel(b)[0]
    for l in reversed([x for x in ls if x not in own]):
        b = ("box", UNTIL + l, b, DONE)
    return b


def until_labels(g):
    """Every message that ends the sessions of some accept block of g."""
    k = g[0]
    if k in ("done", "var"):
        return set()
    if k in ("msg", "act"):
        return until_labels(g[3])
    if k == "loop":
        return until_labels(g[2])
    if k == "sessions":
        return until_labels(g[1]) | until_labels(g[2])
    if k == "box":
        here = {g[1][len(UNTIL):]} if g[1].startswith(UNTIL) else set()
        return here | until_labels(g[2]) | until_labels(g[3])
    bs, rest = (g[2], g[3]) if k == "join" else (g[1], g[2])
    return set().union(*[until_labels(b) for b in bs], until_labels(rest))


def first_between(a, b, g):
    """The first messages a and b may exchange from here, each (sender, whether it names a cause), and
    whether the protocol can end without one (Global.firstBetween)."""
    k = g[0]
    if k == "done":
        return [], True
    if k == "var":
        return [], False
    if k == "msg":
        _, _, src, dst, cause = g[1]
        return ([(src, cause is not None)], False) if {src, dst} == {a, b} and src != dst else first_between(a, b, g[3])
    if k == "act":
        return first_between(a, b, g[3])
    if k == "sessions":
        return first_between(a, b, g[2])
    if k == "loop":
        return first_between(a, b, g[2])
    if k == "box":
        return first_between(a, b, and_then(g[2], g[3]))
    bs, rest = (g[2], g[3]) if k == "join" else (g[1], g[2])
    each = [first_between(a, b, x) for x in bs]
    done = sum(1 for _, e in each if e)
    firsts = [x for f, _ in each for x in f]
    if done >= {"choice": 1, "par": len(bs)}.get(k, g[1]):
        more, e = first_between(a, b, rest)
        return firsts + more, e
    return firsts, False


def and_then(f, g):
    """Sequential composition: g wherever f reaches done. A choice keeps what follows once, as its
    continuation; a loop entered again at a continue already holds what follows."""
    k = f[0]
    if k == "done":
        return g
    if k == "msg":
        return ("msg", f[1], f[2], and_then(f[3], g))
    if k == "act":
        return ("act", f[1], f[2], and_then(f[3], g))
    if k in ("choice", "par"):
        return (k, f[1], and_then(f[2], g))
    if k == "join":
        return (k, f[1], f[2], and_then(f[3], g))
    if k == "loop":
        return ("loop", f[1], and_then(f[2], g))
    if k == "var":
        return f
    if k == "sessions":
        return ("sessions", f[1], and_then(f[2], g))
    if k == "box":
        return f if f[1] == REENTRY else ("box", f[1], f[2], and_then(f[3], g))
    raise AssertionError(k)


def build(protos, main_index):
    """The global type of protocol main_index, includes resolved against the protocols before it."""
    name, roles, body = protos[main_index]
    earlier = protos[:main_index]
    steps = [0]

    def latest(n):
        for d in reversed(earlier):
            if d[0] == n:
                return d
        return None

    def go(ss, rename, loops, inside, path):
        if not ss:
            return DONE
        s, rest = ss[0], ss[1:]
        steps[0] += 1
        if steps[0] > 10000:
            raise Refused("the protocol has more than 10000 steps")

        def role(x):
            y = rename.get(x, x)
            if y not in roles:
                raise Refused(f"in {path}: {x} is not one of the roles")
            return y

        def nxt():
            return go(rest, rename, loops, inside, path)

        def nest(bs):
            return tuple(go(b, rename, loops, inside, path) for b in bs)
        if s is None:
            return nxt()
        k = s[0]
        if k == "msg":
            _, mid, label, src, dst, cause, breach = s
            return ("msg", (mid, label, role(src), role(dst), cause), breach, nxt())
        if k == "event":
            return ("act", role(s[2]), s[1], nxt())
        if k == "choice":
            return ("choice", nest(s[1]), nxt())
        if k == "par":
            return ("par", nest(s[1]), nxt())
        if k == "join":
            if s[1] == 0 or s[1] > len(s[2]):
                raise Refused(f"in {path}: join {s[1]} of {len(s[2])} branches is out of range")
            return ("join", s[1], nest(s[2]), nxt())
        if k == "loop":
            b = go(s[2], rename, [s[1]] + loops, inside, path)
            return and_then(("loop", s[1], b), nxt())
        if k == "cont":
            if s[1] not in loops:
                raise Refused(f"in {path}: continue {s[1]} is not inside loop {s[1]}")
            if rest:
                raise Refused(f"in {path}: continue {s[1]} must be the last statement of its block")
            return ("var", s[1])
        if k == "sessions":
            return ("sessions", go(s[1], rename, loops, inside, path), nxt())
        if k == "group":
            return ("box", s[1] if s[1].startswith(UNTIL) else "group " + s[1], go(s[2], rename, loops, inside, path), nxt())
        if k == "incl":
            d = latest(s[1])
            if d is None:
                raise Refused(f"include {s[1]}: no protocol {s[1]} is defined before this one")
            if s[1] in inside:
                raise Refused(f"include {s[1]} includes itself")
            if len(s[2]) != len(d[1]):
                raise Refused(f"include {s[1]} needs {len(d[1])} roles, not {len(s[2])}")
            mapped = [role(a) for a in s[2]]
            b = go(d[2], dict(zip(d[1], mapped)), [], [s[1]] + inside, s[1])
            return ("box", s[1], b, nxt())
        raise Refused(f"in {path}: the statement {k} is not read")

    return name, go(body, {}, [], [name], name)


def protocol_of(text, protocol_name=None):
    protos = read_file(text)
    if protocol_name is None:
        return build(protos, len(protos) - 1)
    for i, d in enumerate(protos):
        if d[0] == protocol_name:
            return build(protos, i)
    raise Refused(f"protocolName {protocol_name} is not a protocol of the text")


# ---------------------------------------------------------------------------------------------
# What a residual allows (LeanFM.Session.Conform)
# ---------------------------------------------------------------------------------------------

def subst(n, body, g):
    """A continue n becomes loop n entered again, marked so that nothing is appended to it."""
    k = g[0]
    if k == "var":
        return ("box", REENTRY, ("loop", n, body), DONE) if g[1] == n else g
    if k == "loop":
        return g if g[1] == n else ("loop", g[1], subst(n, body, g[2]))
    if k == "msg":
        return ("msg", g[1], g[2], subst(n, body, g[3]))
    if k == "act":
        return ("act", g[1], g[2], subst(n, body, g[3]))
    if k in ("choice", "par"):
        return (k, tuple(subst(n, body, b) for b in g[1]), subst(n, body, g[2]))
    if k == "join":
        return (k, g[1], tuple(subst(n, body, b) for b in g[2]), subst(n, body, g[3]))
    if k == "sessions":
        return (k, subst(n, body, g[1]), subst(n, body, g[2]))
    if k == "box":
        return (k, g[1], subst(n, body, g[2]), subst(n, body, g[3]))
    return g


def nullable(g):
    """Whether the protocol can end here without another step."""
    k = g[0]
    if k == "done":
        return True
    if k in ("msg", "act", "var"):
        return False
    if k == "choice":
        return any(nullable(b) for b in g[1]) and nullable(g[2])
    if k == "par":
        return all(nullable(b) for b in g[1]) and nullable(g[2])
    if k == "join":
        return sum(1 for b in g[2] if nullable(b)) >= g[1] and nullable(g[3])
    if k == "loop":
        return nullable(g[2])
    if k == "sessions":
        return nullable(g[2])
    if k == "box":
        return nullable(g[2]) and nullable(g[3])
    raise AssertionError(k)


def lookup(bind, x):
    for a, b in bind:
        if a == x:
            return b
    return None


def come_round(g, inside):
    """Whether the box g is a continue back to a loop entered with no event since: `inside` holds the
    labels of those. Only a continue carries the re-entry mark, so an inner loop of the same label,
    which carries none, is entered as the new loop it is."""
    return g[1] == REENTRY and g[2][0] == "loop" and g[2][1] in inside


def next_of(bind, g, fuel=32, inside=()):
    """The steps allowed next: (label, src, dst, is_act, cause event, breach)."""
    k = g[0]
    if k == "msg":
        mid, label, src, dst, cause = g[1]
        return [(label, src, dst, False, lookup(bind, cause) if cause else None, g[2])]
    if k == "act":
        return [(g[2], g[1], g[1], True, None, False)]
    if k == "choice":
        out = [s for b in g[1] for s in next_of(bind, b, fuel, inside)]
        return out + (next_of(bind, g[2], fuel, inside) if any(nullable(b) for b in g[1]) else [])
    if k == "par":
        out = [s for b in g[1] for s in next_of(bind, b, fuel, inside)]
        return out + (next_of(bind, g[2], fuel, inside) if all(nullable(b) for b in g[1]) else [])
    if k == "join":
        out = [s for b in g[2] for s in next_of(bind, b, fuel, inside)]
        done = sum(1 for b in g[2] if nullable(b)) >= g[1]
        return out + (next_of(bind, g[3], fuel, inside) if done else [])
    if k == "loop":
        if fuel == 0:
            return []
        return next_of(bind, subst(g[1], g, g[2]), fuel - 1, inside + (g[1],))
    if k == "sessions":
        return next_of(bind, g[2], fuel, inside)
    if k == "box" and come_round(g, inside):
        return []  # it offers nothing it did not offer when it was entered
    if k == "box":
        return next_of(bind, and_then(g[2], g[3]), fuel)
    return []


def passed(g):
    """The accept blocks passed when g ends here without another event."""
    k = g[0]
    if k == "sessions":
        return (g[1],) + passed(g[2])
    if k == "choice":
        return tuple(x for b in g[1] if nullable(b) for x in passed(b)) + passed(g[2])
    if k == "par":
        return tuple(x for b in g[1] for x in passed(b)) + passed(g[2])
    if k == "join":
        return tuple(x for b in g[2] if nullable(b) for x in passed(b)) + passed(g[3])
    if k == "loop":
        return passed(g[2])
    if k == "box":
        return passed(g[2]) + passed(g[3])
    return ()


def step(e, g, bind, fuel=64, inside=(), opened=()):
    """The states (residual, bindings, accept blocks passed on the way) after the event
    e = (label, src, dst, is_act, cause, id)."""
    label, src, dst, is_act, cause, eid = e
    k = g[0]

    def go(h, more=()):
        return step(e, h, bind, fuel, inside, opened + tuple(more))
    if k in ("done", "var"):
        return []
    if k == "msg":
        mid, l, s, d, c = g[1]
        ok = c is None or (lookup(bind, c) is not None and cause == lookup(bind, c))
        if not is_act and l == label and s == src and d == dst and ok:
            nb = (((mid, eid),) + tuple(p for p in bind if p[0] != mid)) if mid else bind
            return [(g[3], nb, opened)]
        return []
    if k == "act":
        return [(g[3], bind, opened)] if is_act and g[2] == label and g[1] == src else []
    if k == "choice":
        return [r for b in g[1] for r in go(and_then(b, g[2]))]
    if k == "par":
        bs = g[1]
        moves = [(("par", bs[:i] + (r,) + bs[i + 1:], g[2]), nb, op)
                 for i in range(len(bs)) for (r, nb, op) in go(bs[i])]
        done = all(nullable(b) for b in bs)
        return moves + (go(g[2], [x for b in bs for x in passed(b)]) if done else [])
    if k == "join":
        n, bs, kk = g[1], g[2], g[3]
        moves = [(("join", n, bs[:i] + (r,) + bs[i + 1:], kk), nb, op)
                 for i in range(len(bs)) for (r, nb, op) in go(bs[i])]
        # once n branches are done, what follows runs beside the branches still going
        ended = [b for b in bs if nullable(b)]
        if len(ended) < n:
            return moves
        rest = ("par", (kk,) + tuple(b for b in bs if not nullable(b)), DONE)
        return moves + go(rest, [x for b in ended for x in passed(b)])
    if k == "loop":
        if fuel == 0:
            return []
        return step(e, subst(g[1], g, g[2]), bind, fuel - 1, inside + (g[1],), opened)
    if k == "sessions":
        return go(g[2], [g[1]])
    if k == "box" and come_round(g, inside):
        return []  # it offers nothing it did not offer when it was entered
    if k == "box":
        return go(and_then(g[2], g[3]))
    raise AssertionError(k)


def startable(g, fuel=32, inside=()):
    """The accept blocks a session can start here with no event of its own: (body, what is left of g)."""
    k = g[0]

    def go(h):
        return startable(h, fuel, inside)
    if k == "sessions":
        return [(g[1], g[2])] + [(c, ("sessions", g[1], r)) for c, r in go(g[2])]
    if k == "choice":
        return [x for b in g[1] for x in go(and_then(b, g[2]))]
    if k == "par":
        bs = g[1]
        out = [(c, ("par", bs[:i] + (r,) + bs[i + 1:], g[2])) for i in range(len(bs)) for c, r in go(bs[i])]
        return out + (go(g[2]) if all(nullable(b) for b in bs) else [])
    if k == "join":
        n, bs, kk = g[1], g[2], g[3]
        out = [(c, ("join", n, bs[:i] + (r,) + bs[i + 1:], kk)) for i in range(len(bs)) for c, r in go(bs[i])]
        if sum(1 for b in bs if nullable(b)) >= n:
            out += go(("par", (kk,) + tuple(b for b in bs if not nullable(b)), DONE))
        return out
    if k == "loop":
        if fuel == 0:
            return []
        return startable(subst(g[1], g, g[2]), fuel - 1, inside + (g[1],))
    if k == "box" and come_round(g, inside):
        return []  # it offers nothing it did not offer when it was entered
    if k == "box":
        return go(and_then(g[2], g[3]))
    return []


def causes_in(g):
    """The ids the messages of g name as their causes."""
    k = g[0]
    if k == "msg":
        return ({g[1][4]} if g[1][4] else set()) | causes_in(g[3])
    if k == "act":
        return causes_in(g[3])
    if k in ("choice", "par"):
        return set().union(*[causes_in(b) for b in g[1]], causes_in(g[2]))
    if k == "join":
        return set().union(*[causes_in(b) for b in g[2]], causes_in(g[3]))
    if k == "loop":
        return causes_in(g[2])
    if k == "sessions":
        return causes_in(g[1]) | causes_in(g[2])
    if k == "box":
        return causes_in(g[2]) | causes_in(g[3])
    return set()


class World:
    """A conversation with its accept blocks' sessions (LeanFM.Session.Conform.World): its own state,
    the sessions running beside it, the blocks passed but not started, and the blocks started. Nothing
    waits for a session, none has to start, and each block's runs at most once. Blocks are known by
    their bodies' names."""

    def __init__(self, main, kids=None, waiting=None, used=frozenset(), enders=frozenset(), ended=()):
        self.main, self.kids, self.waiting, self.used = main, kids or {}, waiting or {}, used
        # the labels that end some block's sessions, and those sent so far: (label, its two roles)
        self.enders, self.ended = enders, ended

    def made(self, **change):
        now = {"main": self.main, "kids": self.kids, "waiting": self.waiting, "used": self.used,
               "enders": self.enders, "ended": self.ended}
        return World(**{**now, **change})

    def over(self, untils):
        return any(l in untils for l, _ in self.ended)

    def allowed(self, untils, s):
        """No message passes between the two roles a session has ended for."""
        return s[3] or not any(l in untils and {s[1], s[2]} == pair for l, pair in self.ended)

    def ready(self, s):
        """A message that ends sessions waits until its sender is owed no answer in any of them."""
        if s[3] or s[0] not in self.enders:
            return True
        for st in self.kids.values():
            if s[0] in untils_of(st):
                firsts, ends = first_between(s[1], s[2], st[0])
                if not ends and any(src == s[2] and caused for src, caused in firsts):
                    return False
        return True

    def moves(self, st):
        return any(self.allowed(untils_of(st), s) for s in next_of(st[1], st[0])) or \
            (not self.over(untils_of(st)) and bool(startable(st[0])))

    def finish(self, s):
        """After a step that ends sessions: those with no step left, and the blocks waiting, are dropped."""
        if s[3] or s[0] not in self.enders or self.over((s[0],)):
            return self
        w = self.made(ended=tuple(sorted(self.ended + ((s[0], frozenset((s[1], s[2]))),), key=lambda x: x[0])))
        return w.made(waiting={n: v for n, v in w.waiting.items() if not w.over(peel(v[0])[0])},
                      kids={n: st for n, st in w.kids.items() if not w.over(untils_of(st)) or w.moves(st)})

    def with_main(self, st):
        return self.made(main=st)

    def opening(self, blocks, bind, untils=()):
        waiting = dict(self.waiting)
        for b in blocks:
            b = until_each(untils, b)
            n = state_key(b)
            if n not in self.used and n not in waiting and not self.over(peel(b)[0]):
                cs = causes_in(b)
                waiting[n] = (b, tuple(x for x in bind if x[0] in cs))
        return self.made(waiting=waiting)

    def settle(self, st):
        """A loop that only serves sessions never leaves its place: its blocks are waiting already."""
        here = state_key(st[0])
        return self.opening([b for b, rest in startable(st[0]) if state_key(rest) == here], st[1], untils_of(st))

    def begun(self, n):
        return self.made(waiting={m: v for m, v in self.waiting.items() if m != n}, used=self.used | {n})

    def with_kid(self, n, st):
        kids = {m: v for m, v in self.kids.items() if m != n}
        if not ((nullable(st[0]) or self.over(untils_of(st))) and not self.moves(st)):
            kids[n] = st
        return self.made(kids=kids)

    def key(self):
        def name(st):
            return (state_key(st[0]), frozenset(a for a, _ in st[1]))
        return (name(self.main), frozenset((n, name(st)) for n, st in self.kids.items()),
                frozenset((n, frozenset(a for a, _ in v[1])) for n, v in self.waiting.items()), self.used,
                frozenset(l for l, _ in self.ended))

    def may_stop(self):
        return nullable(self.main[0]) and all(nullable(st[0]) for st in self.kids.values())

    def steps(self, eid, st, put):
        """Every step of the conversation or session at st; put writes it back into a world."""
        g, bind, untils = st[0], st[1], untils_of(st)
        out, keys = [], set()
        for s in next_of(bind, g):
            if s[:5] in keys or not (self.allowed(untils, s) and self.ready(s)):
                continue
            keys.add(s[:5])
            for g2, b2, opened in step((s[0], s[1], s[2], s[3], s[4], eid), g, bind):
                now = (g2, b2, untils)
                out.append((s, put(self, now).finish(s).opening(opened, b2, untils).settle(now)))
        for b, rest in startable(g):
            b = until_each(untils, b)
            n = state_key(b)
            if n not in self.used and n not in self.waiting and not self.over(peel(b)[0]):
                kid = self.opening([b], bind).waiting[n]
                out += put(self, (rest, bind, untils)).begun(n).steps(eid, fresh(kid), lambda w, x, n=n: w.with_kid(n, x))
        return out

    def next(self, eid):
        out = self.steps(eid, self.main, World.with_main)
        for n, st in self.kids.items():
            out += self.steps(eid, st, lambda w, x, n=n: w.with_kid(n, x))
        for n, kid in self.waiting.items():
            out += self.begun(n).steps(eid, fresh(kid), lambda w, x, n=n: w.with_kid(n, x))
        return out


def untils_of(st):
    """The messages that end a session: a state is (residual, bindings, those messages)."""
    return st[2] if len(st) > 2 else ()


def fresh(kid):
    """A session of a waiting block, at its start."""
    untils, g = peel(kid[0])
    return (g, kid[1], untils)


def state_key(g):
    """A residual's name: loops directly inside a loop of the same name collapsed, the re-entry mark
    dropped, and what only marks a message (breach) left out, as Conform.key (collapseLoops g)."""
    k = g[0]
    if k == "box":
        if g[3] == DONE and g[1] == REENTRY:
            return state_key(g[2])
        return ("b", g[1], state_key(g[2]), state_key(g[3]))
    if k == "loop":
        inner = state_key(g[2])
        if inner[0] == "l" and inner[1] == g[1]:
            return inner
        return ("l", g[1], inner)
    if k == "msg":
        return ("m", g[1], state_key(g[3]))
    if k == "act":
        return ("a", g[1], g[2], state_key(g[3]))
    if k in ("choice", "par"):
        return (k[0], tuple(state_key(b) for b in g[1]), state_key(g[2]))
    if k == "join":
        return ("j", g[1], tuple(state_key(b) for b in g[2]), state_key(g[3]))
    if k == "sessions":
        return ("s", state_key(g[1]), state_key(g[2]))
    return g


def state_graph(g, max_states=MAX_STATES):
    """One conversation as a state graph, its accept blocks' sessions beside it: states s0, s1, ...
    in order of discovery, the states where it may stop, and each step (src, dst, (label, src role, dst role, is_act, cause, breach))."""
    body = g[1] if g[0] == "sessions" else g
    first = World((body, ()), enders=frozenset(until_labels(body))).settle((body, ()))
    names = {first.key(): 0}
    queue, head = [first], 0
    edges, seen, terminals = [], set(), []
    while head < len(queue):
        world, src = queue[head], head
        head += 1
        if world.may_stop():
            terminals.append(src)
        for s, after in world.next(f"g{head}"):
            key = after.key()
            if key not in names:
                if len(names) >= max_states:
                    raise Refused(f"more than {max_states} protocol states; the property was not checked")
                names[key] = len(names)
                queue.append(after)
            dst = names[key]
            ek = (src, dst) + s[:5]
            if ek not in seen:
                seen.add(ek)
                edges.append((src, dst, s))
    return {"states": len(names), "terminals": terminals, "edges": edges}


# ---------------------------------------------------------------------------------------------
# The checker model (LeanFM.Logic.buildModel)
# ---------------------------------------------------------------------------------------------

class Model:
    """Nodes (state, last message, breach), node 0 the start; succ[i] the successor nodes."""

    def __init__(self, graph):
        by_src = {}
        for src, dst, s in graph["edges"]:
            by_src.setdefault(src, []).append((dst, s))
        terminals = set(graph["terminals"])
        self.nodes = [(0, None, False)]
        index = {self.nodes[0]: 0}
        self.succ, self.labels = [], []
        i = 0
        while i < len(self.nodes):
            state = self.nodes[i][0]
            outs = by_src.get(state, [])
            nxt, labs = [], []
            stop = state in terminals or not outs
            if stop:
                nxt, labs = [i], [None]  # stutters on itself, keeping the message that reached it
            if outs:  # where it may stop, stopping is one of the steps, beside the others
                for dst, s in outs:
                    node = (dst, s[0], bool(s[5]))
                    if node not in index:
                        if len(self.nodes) >= 20 * MAX_STATES:
                            raise Refused("the model exceeds its node bound")
                        index[node] = len(self.nodes)
                        self.nodes.append(node)
                    j = index[node]
                    if j not in (nxt[1:] if stop else nxt):
                        nxt.append(j)
                        labs.append(s[0])
            self.succ.append(nxt)
            self.labels.append(labs)
            i += 1
        self.terminal = [n[0] in terminals for n in self.nodes]
        self.deadlocks = sorted({n[0] for n in self.nodes if n[0] not in terminals and not by_src.get(n[0])})

    def size(self):
        return len(self.nodes)


@functools.lru_cache(maxsize=8)
def model_of(g):
    """The checker model of a protocol, built once for the questions asked of it in a row."""
    return Model(state_graph(g))


# ---------------------------------------------------------------------------------------------
# Formulas (LeanFM.Logic.Formula), read from s-expressions or JSON
# ---------------------------------------------------------------------------------------------

WORDS = {"possibly": "EF", "inevitably": "AF", "always": "AG", "someAlways": "EG", "allNext": "AX",
         "someNext": "EX", "allUntil": "AU", "someUntil": "EU", "allUnless": "AW", "someUnless": "EW",
         "eventually": "AF"}
UNARY = {"not", "never", "EX", "AX", "EF", "AF", "EG", "AG"}
BINARY = {"implies", "stronglyImplies", "ifEver", "leadsTo", "precedes", "weaklyImplies",
          "EU", "AU", "EW", "AW"}
REFUSED = {"at", "where", "claimed", "crashed", "lost", "down", "secret", "knowsThat", "fairly",
           "stronglyFairly", "can", "permitted", "forbidden", "obliged", "derives", "field",
           "predicate", "derived", "knows", "identified", "onNet", "sealed"}


def refuse_op(op):
    if op in REFUSED:
        raise Refused(f"{op} is not among the operators this implementation reads")
    if op in ("after", "terminal"):
        raise Refused(f"{op} is a retired word: write on, or stop")
    raise Refused(f"unknown operator {op!r}")


def operator(op, args):
    """A formula from an operator and its argument formulas."""
    op = WORDS.get(op, op)
    if op in UNARY:
        if len(args) != 1:
            raise Refused(f"{op} takes 1 formula")
        return (op, args[0])
    if op in BINARY:
        if len(args) != 2:
            raise Refused(f"{op} takes 2 formulas")
        if op == "weaklyImplies":
            return ("AG", ("ifEver", args[0], args[1]))
        return (op, args[0], args[1])
    if op in ("and", "or"):
        if not args:
            raise Refused(f"{op} needs at least one formula")
        return (op, tuple(args))
    if op == "outcomes":
        if len(args) < 2:
            raise Refused("outcomes needs at least two formulas")
        return (op, tuple(args))
    if op == "follows":
        if len(args) < 2:
            raise Refused("follows needs a formula and at least one next formula")
        return (op, args[0], tuple(args[1:]))
    refuse_op(op)


def sexpr_tokens(s):
    out, i = [], 0
    plain = set("_.:/@$-")
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c in "()":
            out.append(c)
            i += 1
        elif c == "#":
            j = i + 1
            while j < len(s) and s[j].isdigit():
                j += 1
            if j == i + 1 or j >= len(s) or s[j] not in "=#":
                raise Refused("a # form is #n= or #n#")
            out.append(("define" if s[j] == "=" else "ref", int(s[i + 1:j])))
            i = j + 1
        elif c == '"':
            j, acc = i + 1, []
            while j < len(s) and s[j] != '"':
                if s[j] == "\\":
                    j += 1
                acc.append(s[j])
                j += 1
            if j >= len(s):
                raise Refused("a quoted name is not closed")
            out.append(("name", "".join(acc)))
            i = j + 1
        elif c.isalnum() or c in plain:
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] in plain):
                j += 1
            out.append(("name", s[i:j]))
            i = j
        else:
            raise Refused(f"unexpected character {c!r} in an s-expression formula")
    return out


def parse_sexpr(s):
    ts, pos, labels = sexpr_tokens(s), [0], {}

    def nxt():
        if pos[0] >= len(ts):
            raise Refused("the s-expression formula ends early")
        t = ts[pos[0]]
        pos[0] += 1
        return t

    def name_arg(op):
        t = nxt()
        if not (isinstance(t, tuple) and t[0] == "name"):
            raise Refused(f"{op} takes a name")
        if nxt() != ")":
            raise Refused(f"{op} takes exactly one name")
        return t[1]

    def table_states(op):
        acc = []
        while True:
            t = nxt()
            if t == ")":
                return acc
            if t == ("name", "start"):
                acc.append(("start", False))
            elif isinstance(t, tuple) and t[0] == "name":
                acc.append(("state", t[1], False))
            elif t == "(":
                n, w, close = nxt(), nxt(), nxt()
                if not (isinstance(n, tuple) and n[0] == "name" and w == ("name", "stop") and close == ")"):
                    raise Refused(f"{op} takes states: a name, (Name stop), start or (start stop)")
                acc.append(("start", True) if n[1] == "start" else ("state", n[1], True))
            else:
                raise Refused(f"{op} takes states: a name, (Name stop), start or (start stop)")

    def formula():
        t = nxt()
        if isinstance(t, tuple) and t[0] == "define":
            if t[1] in labels:
                raise Refused(f"label #{t[1]}= is defined twice")
            f = formula()
            labels[t[1]] = f
            return f
        if isinstance(t, tuple) and t[0] == "ref":
            if t[1] not in labels:
                raise Refused(f"#{t[1]}# refers to a label not yet defined")
            return labels[t[1]]
        if isinstance(t, tuple) and t[0] == "name":
            atoms = {"stop": ("stop",), "violated": ("violated",), "start": ("start", False),
                     "true": ("tt",), "false": ("ff",)}
            if t[1] in atoms:
                return atoms[t[1]]
            if t[1] == "terminal":
                refuse_op("terminal")
            raise Refused(f"bare name {t[1]} is not a formula; write (on {t[1]}) or stop")
        if t == ")":
            raise Refused("unexpected ) in an s-expression formula")
        op = nxt()
        if not (isinstance(op, tuple) and op[0] == "name"):
            raise Refused("( must be followed by an operator name")
        op = op[1]
        if op == "on":
            return ("on", name_arg(op))
        if op == "state":
            m = nxt()
            if not (isinstance(m, tuple) and m[0] == "name"):
                raise Refused("state takes a message and, where the conversation may stop, stop")
            t2 = nxt()
            if t2 == ")":
                return ("state", m[1], False)
            if t2 == ("name", "stop") and nxt() == ")":
                return ("state", m[1], True)
            raise Refused("state takes a message and, where the conversation may stop, stop")
        if op == "start":
            if nxt() == ("name", "stop") and nxt() == ")":
                return ("start", True)
            raise Refused("start takes nothing, or the word stop")
        if op in ("transition", "final"):
            xs = table_states(op)
            if op == "final":
                if len(xs) == 1 and xs[0][0] == "state" and not xs[0][2]:
                    return ("final", xs[0][1])
                raise Refused("final takes one message name: (final M)")
            if len(xs) < 2:
                raise Refused("transition takes a state and at least one next state")
            return ("follows", xs[0], tuple(xs[1:]))
        if op in REFUSED or op in ("after", "terminal"):
            refuse_op(op)
        args = []
        while pos[0] < len(ts) and ts[pos[0]] != ")":
            args.append(formula())
        nxt()
        return operator(op, args)

    f = formula()
    if pos[0] != len(ts):
        raise Refused("text after the formula")
    return f


def parse_json(j):
    if isinstance(j, str):
        atoms = {"stop": ("stop",), "violated": ("violated",), "start": ("start", False),
                 "true": ("tt",), "false": ("ff",)}
        if j in atoms:
            return atoms[j]
        refuse_op(j)
    if not isinstance(j, dict) or len(j) != 1:
        raise Refused("a JSON formula is a string atom or an object with one operator")
    (op, arg), = j.items()
    if op == "on":
        return ("on", arg)
    if op == "state":
        if isinstance(arg, str):
            return ("state", arg, False)
        if isinstance(arg, list) and len(arg) == 2 and arg[1] == "stop":
            return ("state", arg[0], True)
        raise Refused("state takes a message, or [message, \"stop\"]")
    if op == "start":
        if arg == "stop":
            return ("start", True)
        raise Refused("start takes \"stop\"")
    if op == "final":
        return ("final", arg)
    if op == "transition":
        fs = [parse_json(x) for x in arg]
        if len(fs) < 2 or not all(f[0] in ("state", "start") for f in fs):
            raise Refused("transition takes a state and at least one next state")
        return ("follows", fs[0], tuple(fs[1:]))
    if op in REFUSED or op in ("after", "terminal"):
        refuse_op(op)
    args = [parse_json(x) for x in arg] if isinstance(arg, list) else [parse_json(arg)]
    return operator(op, args)


def parse_formula(text):
    text = text.strip() if isinstance(text, str) else text
    if isinstance(text, str) and (text.startswith("{") or text.startswith('"')):
        return parse_json(json.loads(text))
    if isinstance(text, str):
        return parse_sexpr(text)
    return parse_json(text)


# ---------------------------------------------------------------------------------------------
# Deciding a formula (LeanFM.Logic.satTree)
# ---------------------------------------------------------------------------------------------

def core(f):
    """The formula in true, atoms, not, and, EX, EU and AU, as Logic.expand and satTree read it."""
    k = f[0]
    T = ("tt",)

    def NOT(x):
        return ("not", x)

    def AND(*xs):
        return ("and", tuple(xs))

    def OR(*xs):
        return NOT(AND(*[NOT(x) for x in xs]))

    def IMP(a, b):
        return OR(NOT(a), b)

    def EF(x):
        return ("EU", T, x)

    def AG(x):
        return NOT(EF(NOT(x)))

    def AF(x):
        return ("AU", T, x)

    def EX(x):
        return ("EX", x)

    def AX(x):
        return NOT(EX(NOT(x)))
    if k in ("tt", "ff", "on", "stop", "start", "violated"):
        return f
    if k == "state":
        return AND(("on", f[1]), ("stop",) if f[2] else NOT(("stop",)))
    if k == "not":
        return NOT(core(f[1]))
    if k == "and":
        return AND(*[core(x) for x in f[1]])
    if k == "or":
        return OR(*[core(x) for x in f[1]])
    if k in ("implies", "ifEver"):
        return IMP(core(f[1]), core(f[2]))
    if k == "stronglyImplies":
        a, b = core(f[1]), core(f[2])
        return AND(EF(a), AG(IMP(a, b)))
    if k == "leadsTo":
        return core(("stronglyImplies", f[1], ("AF", f[2])))
    if k == "outcomes":
        fs = [core(x) for x in f[1]]
        return AND(*([EF(x) for x in fs] + [AF(OR(*fs))]))
    if k == "follows":
        a, bs = core(f[1]), [core(x) for x in f[2]]
        return AG(IMP(a, AND(*([EX(b) for b in bs] + [AX(OR(*bs))]))))
    if k == "final":
        st = ("state", f[1], True)
        return core(("follows", st, (st,)))
    if k == "precedes":
        return NOT(("EU", NOT(core(f[1])), core(f[2])))
    if k == "never":
        return AG(NOT(core(f[1])))
    if k == "EX":
        return EX(core(f[1]))
    if k == "AX":
        return AX(core(f[1]))
    if k == "EF":
        return EF(core(f[1]))
    if k == "AF":
        return AF(core(f[1]))
    if k == "EG":
        return NOT(AF(NOT(core(f[1]))))
    if k == "AG":
        return AG(core(f[1]))
    if k in ("EU", "AU"):
        return (k, core(f[1]), core(f[2]))
    if k == "EW":
        a, b = core(f[1]), core(f[2])
        return OR(("EU", a, b), NOT(AF(NOT(a))))
    if k == "AW":
        a, b = core(f[1]), core(f[2])
        return NOT(("EU", NOT(b), AND(NOT(a), NOT(b))))
    raise AssertionError(k)


def sat(m, f, memo=None):
    """The set of nodes where the core formula f holds; each until is one least fixpoint."""
    memo = {} if memo is None else memo
    if f in memo:
        return memo[f]
    n, k = m.size(), f[0]
    if k == "tt":
        r = set(range(n))
    elif k == "ff":
        r = set()
    elif k == "on":
        r = {i for i in range(n) if m.nodes[i][1] == f[1]}
    elif k == "stop":
        r = {i for i in range(n) if m.terminal[i]}
    elif k == "start":
        r = {i for i in range(n) if m.nodes[i][1] is None and m.terminal[i] == f[1]}
    elif k == "violated":
        r = {i for i in range(n) if m.nodes[i][2]}
    elif k == "not":
        r = set(range(n)) - sat(m, f[1], memo)
    elif k == "and":
        r = set(range(n))
        for x in f[1]:
            r &= sat(m, x, memo)
    elif k == "EX":
        p = sat(m, f[1], memo)
        r = {i for i in range(n) if any(j in p for j in m.succ[i])}
    elif k in ("EU", "AU"):
        a, b = sat(m, f[1], memo), sat(m, f[2], memo)
        pred = [[] for _ in range(n)]
        for i in range(n):
            for j in m.succ[i]:
                pred[j].append(i)
        r, work = set(b), deque(b)
        left = [len(m.succ[i]) for i in range(n)]  # AU: successors not yet known to be in r
        while work:
            j = work.popleft()
            for i in pred[j]:
                if i in r or i not in a:
                    continue
                if k == "AU":
                    left[i] -= m.succ[i].count(j)
                    if left[i] > 0:
                        continue
                r.add(i)
                work.append(i)
    else:
        raise AssertionError(k)
    memo[f] = r
    return r


def path_to(m, targets):
    """The shortest path of messages from the start to a node of targets."""
    prev, work = {0: None}, deque([0])
    while work:
        i = work.popleft()
        if i in targets:
            out = []
            while i is not None:
                if m.nodes[i][1] is not None:
                    out.append(m.nodes[i][1])
                i = prev[i]
            return list(reversed(out))
        for j in m.succ[i]:
            if j not in prev:
                prev[j] = i
                work.append(j)
    return None


def lean_conditions(f):
    """The conditions a formula leans on, as Logic.leanConditions: each implies' condition and each
    precedes' second event, under no not or never. stronglyImplies, leadsTo and outcomes say their
    own condition can happen; follows, transition and final come from reachable states."""
    k = f[0]
    if k in ("not", "never"):
        return []
    if k == "implies":
        return [] if f[2] == ("ff",) else [f[1]] + lean_conditions(f[2])
    if k == "precedes":
        return [f[2]]
    if k in ("stronglyImplies", "leadsTo", "ifEver"):
        return lean_conditions(f[2])
    if k in ("and", "or"):
        return [c for x in f[1] for c in lean_conditions(x)]
    if k in ("EX", "AX", "EF", "AF", "EG", "AG"):
        return lean_conditions(f[1])
    if k in ("EU", "AU", "EW", "AW"):
        return lean_conditions(f[1]) + lean_conditions(f[2])
    return []


def check(m, f):
    """proved, disproved, or vacuous (proved only because a condition it leans on never happens) at
    the start, with a path where the formula's top says what one shows."""
    holds = 0 in sat(m, core(f))
    verdict = "proved" if holds else "disproved"
    if holds:
        empty = [c for c in lean_conditions(f) if 0 not in sat(m, core(("EF", c)))]
        if empty:
            verdict = "vacuous"
    answer = {"verdict": verdict, "nodes": m.size()}
    top = f[0]
    if top in ("AG", "never") and not holds:
        bad = sat(m, core(("not", f[1]) if top == "AG" else f[1]))
        answer["counterexample"] = path_to(m, bad)
    if top == "EF" and holds:
        answer["witness"] = path_to(m, sat(m, core(f[1])))
    return answer


# ---------------------------------------------------------------------------------------------
# The protocol as CTL: one transition rule per class of the coarsest bisimulation
# ---------------------------------------------------------------------------------------------

def classes(m):
    """Each node's class: refine by (message, may stop) and the classes of the successors until no
    class splits. Two nodes in one class satisfy the same formulas of this language."""
    cls = [(n[1], m.terminal[i], n[2]) for i, n in enumerate(m.nodes)]
    rounds = 0
    while True:
        rounds += 1
        sig = [(cls[i], tuple(sorted(set(cls[j] for j in m.succ[i]), key=repr))) for i in range(m.size())]
        number = {}
        new = [number.setdefault(s, len(number)) for s in sig]
        if len(set(new)) == len(set(cls)):
            break
        cls = new
    number = {}
    cls = [number.setdefault(c, len(number)) for c in cls]
    return cls, rounds


def compile_rules(m):
    """The start rule and one rule per class: (transition A B ...) where A's next classes are B ...,
    or (final A) where A may stop and nothing else can happen. Refused when two classes share a name:
    then the last message and whether it may stop do not say which state the session is in."""
    cls, _ = classes(m)
    rep = {}
    for i, c in enumerate(cls):
        rep.setdefault(c, i)
    names = {}
    for c, i in rep.items():
        msg, stop = m.nodes[i][1], m.terminal[i]
        names.setdefault((msg, stop), []).append(c)
    shared = [k for k, v in names.items() if len(v) > 1]
    if shared:
        said = ", ".join(f"{k[0] or 'start'}{' stop' if k[1] else ''}" for k in shared)
        raise Refused(f"two classes share a name ({said}): the last message does not say which state "
                      "the session is in, so these rules would not be faithful")

    def msg_name(i):
        msg = m.nodes[i][1]
        if msg is None:
            return "start"
        plain = msg and all(ch.isalnum() or ch in "_.:/@$-" for ch in msg) and msg not in ("start", "stop")
        return msg if plain else json.dumps(msg)

    def state_sexpr(i):
        return f"({msg_name(i)} stop)" if m.terminal[i] else msg_name(i)

    def state_formula(i):
        msg, stop = m.nodes[i][1], m.terminal[i]
        return ("start", stop) if msg is None else ("state", msg, stop)

    rules = [{"name": "start", "sexpr": "(start stop)" if m.terminal[0] else "start",
              "formula": ("start", m.terminal[0])}]
    for c in sorted(rep):
        i = rep[c]
        nxt = []
        for j in m.succ[i]:
            if cls[j] not in [cls[x] for x in nxt]:
                nxt.append(rep[cls[j]])
        if nxt == [i] and m.terminal[i] and m.nodes[i][1] is not None:
            sx, f = f"(final {msg_name(i)})", ("final", m.nodes[i][1])
        else:
            sx = "(transition " + " ".join(state_sexpr(x) for x in [i] + nxt) + ")"
            f = ("follows", state_formula(i), tuple(state_formula(x) for x in nxt))
        rules.append({"name": f"typestate {c}", "sexpr": sx, "formula": f})
    return rules


def compile_protocol(text, protocol_name=None):
    name, g = protocol_of(text, protocol_name)
    m = model_of(g)
    rules = compile_rules(m)
    for r in rules:
        if 0 not in sat(m, core(r["formula"])):
            raise AssertionError(f"rule {r['sexpr']} does not hold of its own model")
    return {"protocol": name, "nodes": m.size(), "typestates": len(rules) - 1,
            "rules": [r["sexpr"] for r in rules], "deadlocks": [f"s{d}" for d in m.deadlocks]}


# ---------------------------------------------------------------------------------------------
# Threads (LeanFM.SessionCtl.Threads): a formula about one thread is decided over its own machine
# ---------------------------------------------------------------------------------------------

FORK = "(fork)"


def own(g, blocks):
    """A thread's own body: each parallel, join or accept block one fork step, the blocks listed."""
    k = g[0]
    if k == "msg":
        return ("msg", g[1], g[2], own(g[3], blocks))
    if k == "act":
        return ("act", g[1], g[2], own(g[3], blocks))
    if k == "choice":
        return ("choice", tuple(own(b, blocks) for b in g[1]), own(g[2], blocks))
    if k in ("par", "join", "sessions"):
        sess = k == "sessions"
        blocks.append((sess, [g[1]] if sess else list(g[1] if k == "par" else g[2])))
        label = f"{'accept' if sess else 'parallel'} block {len(blocks)}"
        return ("act", FORK, label, own(g[2] if k != "join" else g[3], blocks))
    if k == "loop":
        return ("loop", g[1], own(g[2], blocks))
    if k == "box":
        return ("box", g[1], own(g[2], blocks), own(g[3], blocks))
    return g


def threads(name, g, forks=()):
    """Every thread, the protocol's own first: (name, own body, forks), a fork being an ancestor's
    body and the fork step that starts the next thread down."""
    blocks = []
    body = own(g, blocks)
    out = [(name, body, list(forks))]
    for j, (sess, bs) in enumerate(blocks):
        for i, b in enumerate(bs):
            place = "accept" if sess else f"branch {i + 1}"
            child = f"{name} / {place}" if len(blocks) == 1 else f"{name} / block {j + 1} {place}"
            label = f"{'accept' if sess else 'parallel'} block {j + 1}"
            out += threads(child, b, list(forks) + [(body, label)])
    return out


def own_labels(body):
    out = set()

    def walk(g):
        k = g[0]
        if k == "msg":
            out.add(g[1][1]); walk(g[3])
        elif k == "act":
            if g[1] != FORK:
                out.add(g[2])
            walk(g[3])
        elif k == "choice":
            for b in g[1]:
                walk(b)
            walk(g[2])
        elif k == "loop":
            walk(g[2])
        elif k == "box":
            walk(g[2]); walk(g[3])
    walk(body)
    return out


def unfold_shape(f):
    """Whether a formula's claim is one a thread answers alone (Threads.oneThreadShape over
    Formula.unfold): an always, a possibly, the negation of a possibly or of an until, or several
    of those together."""
    k = f[0]
    if k in ("AG", "EF", "never", "stronglyImplies", "leadsTo", "precedes", "follows", "final"):
        return True
    if k == "not":
        return f[1][0] in ("EF", "EU")
    if k == "and":
        return all(unfold_shape(x) for x in f[1])
    return False


def on_labels(f):
    """The labels a formula names with on, when every atom it reads is on, stop, true or false."""
    k = f[0]
    if k == "on":
        return [f[1]]
    if k in ("stop", "tt", "ff"):
        return []
    if k in ("start", "state", "violated", "final"):
        return None
    parts = []
    for x in f[1:]:
        if isinstance(x, tuple) and x and isinstance(x[0], str):
            parts.append(x)
        elif isinstance(x, tuple):
            parts += list(x)
    out = []
    for x in parts:
        ls = on_labels(x)
        if ls is None:
            return None
        out += ls
    return out


def owner(name, g, f):
    """The one thread a formula is about, when it is one thread's claim and every message it names
    belongs to that thread alone, which is started; else None."""
    ts = threads(name, g)
    if len(ts) <= 1 or not unfold_shape(f):
        return None
    ls = on_labels(f)
    if not ls:
        return None
    ends = {t[0]: ended_by(t) for t in ts}
    writes = {t[0]: own_labels(t[1]) | set(ends[t[0]]) for t in ts}
    holders = [t for t in ts if any(l in writes[t[0]] for l in ls)]
    if len(holders) != 1:
        return None
    t = holders[0]
    if not all(l in writes[t[0]] for l in ls):
        return None
    for body, label in t[2]:
        if 0 not in sat(model_of(body), core(("EF", ("on", label)))):
            return None
    if ends[t[0]]:
        # a session a message can end is never decided as if none could (Threads.deciding)
        return (t[0], cut(g, ends[t[0]], t[1]), t[2])
    return t


def ended_by(t):
    """The messages that end a thread's session: its own block's and those of the blocks around it."""
    return tuple(dict.fromkeys(peel(t[1])[0] + tuple(l for b, _ in t[2] for l in peel(b)[0])))


def cut(g, ls, body):
    """A session beside any number of the messages that can end it (Threads.cut)."""
    sent = {}

    def walk(h):
        k = h[0]
        if k == "msg":
            if h[1][1] in ls:
                sent.setdefault(h[1][1], (None, h[1][1], h[1][2], h[1][3], None))
            walk(h[3])
        elif k == "act":
            walk(h[3])
        elif k == "loop":
            walk(h[2])
        elif k == "sessions":
            walk(h[1]); walk(h[2])
        elif k == "box":
            walk(h[2]); walk(h[3])
        elif k in ("choice", "par", "join"):
            for b in (h[2] if k == "join" else h[1]):
                walk(b)
            walk(h[3] if k == "join" else h[2])
    walk(g)
    ends = ("loop", "(ends)", ("choice", tuple(("msg", i, False, ("var", "(ends)")) for i in sent.values()) + (DONE,), DONE))
    return ("par", (("sessions", until_each(ls, body), DONE), ends), DONE)


def check_text(text, formula, protocol_name=None):
    name, g = protocol_of(text, protocol_name)
    f = parse_formula(formula)
    t = owner(name, g, f)
    m = model_of(t[1] if t else g)
    answer = check(m, f)
    answer["protocol"] = name
    if t:
        answer["thread"] = t[0]
    return answer


# ---------------------------------------------------------------------------------------------
# Tests: the recorded verdicts of session_ctl, and every compiled rule against its own model
# ---------------------------------------------------------------------------------------------

def refusals():
    """Formulas and statements outside what this reads are refused, naming them."""
    text = "protocol P (A, B) { q: Ask from A to B; Answer from B to A cause q; }"
    out = []
    for f, word in [("(knowsThat A (on Ask))", "knowsThat"), ('{"secret": {}}', "secret"),
                    ("(identified receiver)", "identified"), ("(onNet)", "onNet"),
                    ("(at s0)", "at"), ("(after Ask)", "after")]:
        try:
            check_text(text, f)
            out.append(f"{f} was given a verdict")
        except Refused as e:
            if word not in str(e):
                out.append(f"{f} refused without naming {word}: {e}")
    try:
        check_text("protocol P (A, B) { q: Ask A B; }", "stop")
        out.append("a statement it cannot read was read")
    except Refused as e:
        if "Ask" not in str(e):
            out.append(f"the unread statement is not named: {e}")
    return out


def self_test():
    with open(CASES) as fh:
        cases = json.load(fh)["cases"]
    failures = refusals()
    count = 0
    texts = {}
    for c in cases:
        texts[c["lean"]] = c.get("protocolName")
        for f, want in c["formulas"]:
            count += 1
            try:
                got = check_text(c["lean"], f, c.get("protocolName"))["verdict"]
            except Refused as e:
                got = f"refused: {e}"
            if got != want:
                failures.append(f"{c['name']}: {f}: session_ctl says {want}, this says {got}")
    compiled = 0
    for text, pn in texts.items():
        try:
            compile_protocol(text, pn)
            compiled += 1
        except Refused:
            pass  # a protocol whose classes share a name is refused, and that is its answer
        except AssertionError as e:
            failures.append(str(e))
    for f in failures:
        print("FAIL", f)
    print(f"session_ctl.py: {count} recorded verdicts, {len(failures)} failing; "
          f"{compiled} of {len(texts)} protocols compiled, every rule holding of its model")
    return 1 if failures else 0


def record(url):
    """Ask a running LeanFM server for session_ctl's verdict on every case, and rewrite the file."""
    import urllib.request
    with open(CASES) as fh:
        data = json.load(fh)
    rid = 0
    for c in data["cases"]:
        fresh = []
        for f, _ in c["formulas"]:
            rid += 1
            args = {"lean": c["lean"], "formula": json.loads(f) if f.lstrip().startswith("{") else f}
            if c.get("protocolName"):
                args["protocolName"] = c["protocolName"]
            body = json.dumps({"jsonrpc": "2.0", "id": rid, "method": "tools/call",
                               "params": {"name": "session_ctl", "arguments": args}}).encode()
            req = urllib.request.Request(url, body, {"Content-Type": "application/json",
                                                     "Accept": "application/json, text/event-stream"})
            with urllib.request.urlopen(req, timeout=120) as resp:
                raw = resp.read().decode()
            if raw.startswith("event:") or raw.startswith("data:"):
                raw = next(l[5:] for l in raw.splitlines() if l.startswith("data:"))
            res = json.loads(raw)["result"]
            inner = res.get("structuredContent") or json.loads(res["content"][0]["text"])
            verdict = inner.get("verdict") or ("refused: " + str(inner.get("error", "?")))
            fresh.append([f, verdict])
        c["formulas"] = fresh
    with open(CASES, "w") as fh:
        json.dump(data, fh, indent=1)
        fh.write("\n")
    print(f"recorded {rid} verdicts from {url}")


def main(argv):
    if argv[:1] == ["--self-test"]:
        return self_test()
    if argv[:1] == ["--record"]:
        record(argv[1] if len(argv) > 1 else "http://127.0.0.1:8080/mcp")
        return 0
    pn = None
    if "--protocol" in argv:
        i = argv.index("--protocol")
        pn = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    try:
        if len(argv) == 3 and argv[0] == "check":
            out = check_text(open(argv[1]).read(), argv[2], pn)
        elif len(argv) == 2 and argv[0] == "graph":
            name, g = protocol_of(open(argv[1]).read(), pn)
            sg = state_graph(g)
            out = {"id": name, "states": [f"s{i}" for i in range(sg["states"])], "initial": "s0",
                   "terminals": [f"s{i}" for i in sg["terminals"]],
                   "transitions": [{"src": f"s{a}", "dst": f"s{b}", "message": s[0], "from": s[1]}
                                   | ({} if s[3] else {"to": s[2]}) for a, b, s in sg["edges"]]}
        elif len(argv) == 2 and argv[0] == "compile":
            out = compile_protocol(open(argv[1]).read(), pn)
        else:
            print(__doc__)
            return 2
    except Refused as e:
        print(json.dumps({"refused": str(e)}))
        return 1
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
