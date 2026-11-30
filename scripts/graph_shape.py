#!/usr/bin/env python3
"""The shape of LeanFM's import graph (make shape): tangles and nested sinks.

Tangles: strongly connected components of the family graph (LeanFM.Session.* as one family, as the
structure diagram draws it), more than one family each, with the imports that close each cycle. Modules
cannot import in a cycle (Lean refuses), so a tangle is families that cannot be layered apart without
splitting one of them.

Nested sinks: level 0 is the modules that import nothing else of LeanFM; level k imports only levels
below k. The number of levels is how tall the stack is; each level is a candidate layer.

Imports are read from each file's header only (Lean allows them nowhere else), so an example in a doc
comment is never an import. Prints both; --json writes them to .cache/shape.json for the diagram.
"""
import collections
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from layer_map import classify, lines  # noqa: E402
from structure_diagram import family  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def header_imports(path, known):
    out = []
    in_comment = False
    for line in open(os.path.join(ROOT, path), errors="replace"):
        s = line.strip()
        if in_comment:
            if "-/" in s:
                in_comment = False
            continue
        if s.startswith("/-"):
            in_comment = "-/" not in s[2:]
            continue
        if not s or s.startswith("--"):
            continue
        m = re.match(r"import\s+([\w.]+)", s)
        if not m:
            break  # the header ends at the first line that is not an import
        if m.group(1) in known:
            out.append(m.group(1))
    return out


def tarjan(nodes, succ):
    index, low, stack, on, comps, counter = {}, {}, [], set(), [], [0]

    def visit(v):
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on.add(v)
        for w in succ.get(v, ()):
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            comps.append(comp)

    sys.setrecursionlimit(20000)
    for v in sorted(nodes):
        if v not in index:
            visit(v)
    return comps


def main():
    mods, layer, _ = classify()
    imp = {m: header_imports(mods[m], layer) for m in layer}
    # modules: a cycle would be a bug in this reader, so say so rather than loop
    level, remaining, k = {}, set(layer), 0
    while remaining:
        sinks = {m for m in remaining if all(i not in remaining for i in imp[m])}
        if not sinks:
            sys.exit(f"shape: the module imports have a cycle among {sorted(remaining)[:8]}; that cannot compile")
        for m in sinks:
            level[m] = k
        remaining -= sinks
        k += 1
    fam = collections.defaultdict(set)
    why = collections.defaultdict(list)
    for m in layer:
        for i in imp[m]:
            a, b = family(m), family(i)
            if a != b:
                fam[a].add(b)
                why[(a, b)].append(f"{m} imports {i}")
    comps = [c for c in tarjan({family(m) for m in layer}, fam) if len(c) > 1]
    print(f"tangles (families in a cycle): {len(comps)}")
    tangles = []
    for c in comps:
        ls = sum(lines(mods, m) for m in layer if family(m) in c)
        closing = [w for (a, b), ws in why.items() if a in c and b in c for w in ws]
        tangles.append({"families": sorted(c), "lines": ls, "imports": sorted(closing)})
        print(f"  {', '.join(sorted(x.replace('LeanFM.', '') for x in c))}: {ls} lines, held together by {len(closing)} imports")
        for w in sorted(closing)[:8]:
            print(f"      {w}")
    print(f"nested sinks: {k} levels")
    byl = collections.defaultdict(list)
    for m, l in level.items():
        byl[l].append(m)
    for l in range(k):
        code = sorted(m for m in byl[l] if layer[m] != "support")
        print(f"  level {l:2d}: {len(byl[l]):3d} modules, {len(code):3d} of them code: "
              + ", ".join(x.replace("LeanFM.", "") for x in code[:6]) + (" ..." if len(code) > 6 else ""))
    if "--json" in sys.argv:
        os.makedirs(os.path.join(ROOT, ".cache"), exist_ok=True)
        json.dump({"levels": level, "tangles": tangles}, open(os.path.join(ROOT, ".cache", "shape.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
