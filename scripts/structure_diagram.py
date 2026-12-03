#!/usr/bin/env python3
"""A diagram of LeanFM's Lean code, generated from the import graph (make structure).

Whole code base (no arguments; --all adds the support layer): one panel per layer of reports/layers.md (foundational, specification, served,
support); each box is a module family (LeanFM.Session.*, ... or a module of its own),
labelled with its modules and lines; an arrow is the imports from one family to another, labelled with
their number; an import that points the wrong way (a layer importing a later one) is red.

A portion: --focus PREFIX draws the modules under PREFIX one box each, with the families they import
and the ones that import them; --layer NAME draws one layer's families. --out BASE writes BASE-light.svg
and BASE-dark (.dot, .svg and .pdf, default book/generated/structure), with Graphviz's dot.

    python3 scripts/structure_diagram.py
    python3 scripts/structure_diagram.py --focus LeanFM.Session --out book/generated/structure-session
"""
import argparse
import collections
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from layer_map import classify, lines  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORDER = ["foundational", "specification", "served", "support"]
THEMES = {
    "light": {"bg": "#ffffff", "fg": "#000000", "muted": "#1f2937", "box": "#f3f4f6", "edge": "#111827", "wrong": "#b91c1c",
              "panel": {"foundational": "#bfdbfe", "specification": "#fde68a", "served": "#bbf7d0", "support": "#e5e7eb"}},
    "dark": {"bg": "#111111", "fg": "#e5e7eb", "muted": "#9ca3af", "box": "#1f2937", "edge": "#9ca3af", "wrong": "#f87171",
             "panel": {"foundational": "#172554", "specification": "#422006", "served": "#052e16", "support": "#1f2937"}},
}



def about(n):
    """A box's lines to the nearest hundred, so an edit that leaves the shape alone leaves the drawing
    (and the book that includes it) alone (clause selfhost.build.reproducible)."""
    return f"≈{max(100, round(n, -2))}"

def family(m, lay=None):
    """A module's family: LeanFM.X.Y... groups as LeanFM.X when X has submodules, else the module. A
    support module inside a family (its tests) is the family's own `X tests` box, so a test importing
    the tools that sit above its family does not fold the family into a cycle it does not have."""
    parts = m.split(".")
    f = ".".join(parts[:2]) if len(parts) > 2 else m
    return f + " tests" if lay == "support" and f != m else f


def graph(focus, layer_only, show_all=False):
    mods, layer, _ = classify()
    import re
    from graph_shape import header_imports  # imports from file headers only
    imports = {m: header_imports(mods[m], layer) for m in layer}
    key = (lambda m: m if m.startswith(focus) else family(m, layer[m])) if focus else (lambda m: family(m, layer[m]))
    nodes = collections.defaultdict(lambda: {"mods": 0, "lines": 0, "layers": collections.Counter()})
    edges = collections.Counter()
    wrong = set()
    rank = {n: i for i, n in enumerate(ORDER)}
    for m in layer:
        a = key(m)
        nodes[a]["mods"] += 1
        nodes[a]["lines"] += lines(mods, m)
        nodes[a]["layers"][layer[m]] += 1
        for i in imports[m]:
            b = key(i)
            if a != b:
                edges[(a, b)] += 1
                if rank[layer[i]] > rank[layer[m]]:
                    wrong.add((a, b))
    lay = {n: v["layers"].most_common(1)[0][0] for n, v in nodes.items()}
    keep = set(nodes)
    if focus:
        inside = {n for n in nodes if n.startswith(focus)}
        keep = inside | {b for (a, b) in edges if a in inside} | {a for (a, b) in edges if b in inside}
    if layer_only:
        keep = {n for n in keep if lay[n] == layer_only}
    elif not show_all:
        keep = {n for n in keep if lay[n] != "support"}  # the code itself; tests and proofs on request (--all)
    return nodes, edges, wrong, lay, keep


def dot(nodes, edges, wrong, lay, keep, theme, title):
    t = THEMES[theme]
    out = [f'digraph structure {{ graph [rankdir=TB, newrank=true, bgcolor="{t["bg"]}", fontname="Helvetica", fontcolor="{t["fg"]}", '
           f'label="{title}", labelloc=t, fontsize=18, nodesep=0.25, ranksep=0.9];',
           f'node [shape=box, style="rounded,filled", fillcolor="{t["box"]}", color="{t["muted"]}", fontname="Helvetica", fontcolor="{t["fg"]}", fontsize=11];',
           f'edge [color="{t["edge"]}", fontname="Helvetica", fontcolor="{t["muted"]}", fontsize=9, arrowsize=0.6];']
    for i, name in enumerate(["served", "foundational", "specification", "support"]):
        members = sorted(n for n in keep if lay[n] == name)
        if not members:
            continue
        ls = sum(nodes[n]["lines"] for n in members)
        out.append(f'subgraph cluster_{i} {{ label="{name}: {len(members)} boxes, {ls} lines"; style="rounded,filled"; '
                   f'fillcolor="{t["panel"][name]}"; color="{t["muted"]}"; fontcolor="{t["fg"]}"; fontsize=14;')
        for n in members:
            v = nodes[n]
            short = n.replace("LeanFM.", "", 1) if n != "LeanFM" else n
            w = 1.2 + min(2.5, v["lines"] / 4000)
            out.append(f'  "{n}" [label="{short}\\n{v["mods"]} module{"s" if v["mods"] != 1 else ""}, {v["lines"]} lines", width={w:.2f}];')
        out.append("}")
    for (a, b), k in sorted(edges.items()):
        if a in keep and b in keep:
            red = (a, b) in wrong
            lab = f'label="{k}"' if k > 1 else 'label=""'
            out.append(f'"{a}" -> "{b}" [{lab}' + (f', color="{t["wrong"]}", fontcolor="{t["wrong"]}", penwidth=2' if red else "") + "];")
    out.append("}")
    return "\n".join(out)


def shape(edges, keep):
    """Strongly connected components of the drawn graph, and each node's sink level: level 0 imports
    nothing drawn, level k only levels below k, computed on the components collapsed."""
    from graph_shape import tarjan
    succ = collections.defaultdict(set)
    for (a, b) in edges:
        if a in keep and b in keep:
            succ[a].add(b)
    comps = tarjan(keep, succ)
    comp_of = {n: i for i, c in enumerate(comps) for n in c}
    csucc = collections.defaultdict(set)
    for a in keep:
        for b in succ[a]:
            if comp_of[a] != comp_of[b]:
                csucc[comp_of[a]].add(comp_of[b])
    level = {}
    remaining = set(range(len(comps)))
    k = 0
    while remaining:
        sinks = {c for c in remaining if not (csucc[c] & remaining)}
        for c in sinks:
            level[c] = k
        remaining -= sinks
        k += 1
    tangles = [sorted(c) for c in comps if len(c) > 1]
    return {n: level[comp_of[n]] for n in keep}, tangles, comp_of


def simplify(nodes, edges, keep, min_lines=0, levels=None, reduce=False):
    """Smaller pictures of the same graph. min_lines hides families of fewer lines, an import through a
    hidden family drawn as a dashed arrow (so what reaches what is kept); levels (lo, hi) keeps the sink
    levels in that range, numbered as in the whole graph; reduce drops every arrow a longer path
    already implies (the transitive reduction, computed on the components), so what reaches what is
    unchanged. Returns the kept nodes and the arrows as {(a, b): dashed}."""
    succ = collections.defaultdict(set)
    for (a, b) in edges:
        if a in keep and b in keep and a != b:
            succ[a].add(b)
    lv, _, comp_of = shape(edges, keep)
    shown = {n for n in keep if nodes[n]["lines"] >= min_lines}
    if levels:
        shown = {n for n in shown if levels[0] <= lv[n] <= levels[1]}
    arrows = {}
    for a in shown:  # the shown nodes a reaches directly, or through hidden ones only
        stack, seen = list(succ[a]), set()
        while stack:
            b = stack.pop()
            if b in seen:
                continue
            seen.add(b)
            if b in shown:
                arrows[(a, b)] = arrows.get((a, b), True) and b not in succ[a]
            elif not levels or lv[b] >= levels[0]:
                stack.extend(succ[b])
    for (a, b) in list(arrows):
        if b in succ[a]:
            arrows[(a, b)] = False
    if reduce:
        out = collections.defaultdict(set)
        for (a, b) in arrows:
            out[a].add(b)

        def reaches(x, y, skip):
            stack, seen = [z for z in out[x] if (x, z) != skip], set()
            while stack:
                z = stack.pop()
                if z == y:
                    return True
                if z not in seen:
                    seen.add(z)
                    stack.extend(out[z])
            return False
        for (a, b) in sorted(arrows, key=lambda e: -lv[e[0]]):
            if comp_of[a] != comp_of[b] and reaches(a, b, (a, b)):
                del arrows[(a, b)]
                out[a].discard(b)
    return shown, arrows


def shape_dot(nodes, edges, lay, keep, theme, title, min_lines=0, levels=None, reduce=False, lr=False, focus=""):
    """The --shape view: rows by sink level (0 at the bottom, numbered as in the whole drawn graph),
    boxes coloured by layer, each tangle's boxes outlined red and numbered, the arrows inside a
    tangle that point up (they close its cycles) red, and an import through hidden families dashed."""
    t = THEMES[theme]
    lv, tangles, comp_of = shape(edges, keep)
    shown, arrows = simplify(nodes, edges, keep, min_lines, levels, reduce)
    tangle_no = {n: i + 1 for i, c in enumerate(tangles) for n in c}
    rows = sorted({lv[n] for n in shown})
    notes = [f"{max(lv.values()) + 1} sink levels", f"{len(tangles)} tangle{'s' if len(tangles) != 1 else ''}"]
    if min_lines:
        notes.append(f"families of {min_lines}+ lines")
    if levels:
        notes.append(f"levels {levels[0]}-{levels[1]}")
    if reduce:
        notes.append("implied arrows left out")
    out = [f'digraph structure {{ graph [rankdir={"LR" if lr else "BT"}, newrank=true, bgcolor="transparent", pad=0, margin=0, fontname="Helvetica", fontcolor="{t["fg"]}", '
           f'label="{(title + ": " + ", ".join(notes)) if title else ""}", labelloc=t, fontsize=22, nodesep=0.25, ranksep=0.3];',
           f'node [shape=box, style="rounded,filled", color="{t["fg"]}", penwidth=1.4, fontname="Helvetica", fontcolor="{t["fg"]}", fontsize=15];',
           f'edge [color="{t["edge"]}", arrowsize=0.8, penwidth=1.4];']
    for r in rows:
        out.append(f'subgraph level_{r} {{ rank=same; "level {r}" [shape=plaintext, style="", fontcolor="{t["fg"]}", fontsize=15];')
        for n in sorted(x for x in shown if lv[x] == r):
            tg = tangle_no.get(n)
            border = f', color="{t["wrong"]}", penwidth=2.5' if tg else ""
            mark = f"\ntangle {tg}" if tg else ""
            name = n[len(focus):] if focus and n.startswith(focus) and len(n) > len(focus) else n.replace("LeanFM.", "", 1)
            out.append(f'  "{n}" [label="{name}\n{about(nodes[n]["lines"])} lines{mark}", fillcolor="{t["panel"][lay[n]]}"{border}];')
        out.append("}")
    for a, b in zip(rows, rows[1:]):
        out.append(f'"level {a}" -> "level {b}" [style=invis];')
    for (a, b), dashed in sorted(arrows.items()):
        attrs = []
        if comp_of[a] == comp_of[b] and lv[b] >= lv[a]:
            attrs.append(f'color="{t["wrong"]}", penwidth=2.5')
        if dashed:
            attrs.append("style=dashed")
        out.append(f'"{a}" -> "{b}"' + (f" [{', '.join(attrs)}]" if attrs else "") + ";")
    out.append("}")
    return "\n".join(out), shown, arrows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--focus", default="")
    ap.add_argument("--layer", default="", choices=[""] + ORDER)
    ap.add_argument("--all", action="store_true", help="include the support layer (tests, proofs, check scripts)")
    ap.add_argument("--shape", action="store_true", help="rows by sink level, tangles (strongly connected components) outlined")
    ap.add_argument("--min-lines", type=int, default=0, help="--shape: hide families of fewer lines (imports through them dashed)")
    ap.add_argument("--levels", default="", help="--shape: LO-HI, only those sink levels")
    ap.add_argument("--reduce", action="store_true", help="--shape: leave out every arrow a longer path implies")
    ap.add_argument("--no-title", action="store_true", help="no title line (a book figure has its caption)")
    ap.add_argument("--lr", action="store_true", help="--shape: levels as columns, level 0 at the left")
    ap.add_argument("--out", default=os.path.join(ROOT, "book", "generated", "structure"))
    a = ap.parse_args()
    nodes, edges, wrong, lay, keep = graph(a.focus, a.layer, a.all)
    if not keep:
        sys.exit(f"structure: nothing matches focus {a.focus!r} and layer {a.layer!r}")
    title = "LeanFM's Lean code" + (f": {a.focus}" if a.focus else "") + (f", {a.layer} layer" if a.layer else "")
    if a.no_title:
        title = ""
    for theme in THEMES:
        if a.shape:
            lo_hi = tuple(int(x) for x in a.levels.split("-")) if a.levels else None
            src, shown, arrows = shape_dot(nodes, edges, lay, keep, theme, title, a.min_lines, lo_hi, a.reduce, a.lr, a.focus if a.focus.endswith(".") else "")
        else:
            src = dot(nodes, edges, wrong, lay, keep, theme, title)
        open(f"{a.out}-{theme}.dot", "w").write(src)
        subprocess.run(["dot", "-Tsvg", f"{a.out}-{theme}.dot", "-o", f"{a.out}-{theme}.svg"], check=True)
        # the PDF from the SVG, so the same graph gives the same bytes (selfhost.build.reproducible)
        subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "svg_to_pdf.py"),
                        f"{a.out}-{theme}.svg"], check=True, stdout=subprocess.DEVNULL)
    if a.shape:
        print(f"wrote {a.out}-light and -dark (.dot, .svg, .pdf): {len(shown)} boxes, {len(arrows)} arrows")
        return
    shown_wrong = len([e for e in wrong if e[0] in keep and e[1] in keep])
    print(f"wrote {a.out}-light and -dark (.dot, .svg, .pdf): {len(keep)} boxes, {sum(1 for (x, y) in edges if x in keep and y in keep)} arrows, {shown_wrong} wrong-way")


if __name__ == "__main__":
    main()
