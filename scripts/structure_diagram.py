#!/usr/bin/env python3
"""A diagram of LeanFM's Lean code, generated from the import graph (make structure).

Whole code base (no arguments; --all adds the support layer): one panel per layer of LAYERS.md (foundational, specification, served,
support); each box is a module family (LeanFM.Session.*, LeanFM.ChatUI.*, ... or a module of its own),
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
    "light": {"bg": "#ffffff", "fg": "#111827", "muted": "#4b5563", "box": "#f3f4f6", "edge": "#6b7280", "wrong": "#b91c1c",
              "panel": {"foundational": "#dbeafe", "specification": "#fef3c7", "served": "#dcfce7", "support": "#f3f4f6"}},
    "dark": {"bg": "#111111", "fg": "#e5e7eb", "muted": "#9ca3af", "box": "#1f2937", "edge": "#9ca3af", "wrong": "#f87171",
             "panel": {"foundational": "#172554", "specification": "#422006", "served": "#052e16", "support": "#1f2937"}},
}


def family(m):
    """A module's family: LeanFM.X.Y... groups as LeanFM.X when X has submodules, else the module."""
    parts = m.split(".")
    return ".".join(parts[:2]) if len(parts) > 2 else m


def graph(focus, layer_only, show_all=False):
    mods, layer, _ = classify()
    import re
    imports = {}
    for m in layer:
        t = open(os.path.join(ROOT, mods[m]), errors="replace").read()
        imports[m] = [i for i in re.findall(r"^import\s+([\w.]+)", t, re.M) if i in layer]
    key = (lambda m: m if m.startswith(focus) else family(m)) if focus else family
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--focus", default="")
    ap.add_argument("--layer", default="", choices=[""] + ORDER)
    ap.add_argument("--all", action="store_true", help="include the support layer (tests, proofs, check scripts)")
    ap.add_argument("--out", default=os.path.join(ROOT, "book", "generated", "structure"))
    a = ap.parse_args()
    nodes, edges, wrong, lay, keep = graph(a.focus, a.layer, a.all)
    if not keep:
        sys.exit(f"structure: nothing matches focus {a.focus!r} and layer {a.layer!r}")
    title = "LeanFM's Lean code" + (f": {a.focus}" if a.focus else "") + (f", {a.layer} layer" if a.layer else "")
    for theme in THEMES:
        src = dot(nodes, edges, wrong, lay, keep, theme, title)
        open(f"{a.out}-{theme}.dot", "w").write(src)
        for fmt in ("svg", "pdf"):
            subprocess.run(["dot", f"-T{fmt}", f"{a.out}-{theme}.dot", "-o", f"{a.out}-{theme}.{fmt}"], check=True)
    shown_wrong = len([e for e in wrong if e[0] in keep and e[1] in keep])
    print(f"wrote {a.out}-light and -dark (.dot, .svg, .pdf): {len(keep)} boxes, {sum(1 for (x, y) in edges if x in keep and y in keep)} arrows, {shown_wrong} wrong-way")


if __name__ == "__main__":
    main()
