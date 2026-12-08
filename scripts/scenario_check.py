#!/usr/bin/env python3
"""Decide a project's state scenarios by running their handlers
(clause selfhost.requirements.openspec.handler-scenarios).

An OpenSpec scenario whose GIVEN step gives a state, and whose WHEN step names in backquotes a
message the protocol binds with `handled by`, is decided by running the handler, by Lean evaluation:

  - GIVEN the position: <the state, written after a colon>
  - WHEN the person sends `PlayMove` with kind place, x 1, y 0
  - THEN the server SHALL send `MovePlayed`
  - AND the position is: <the state after, written after a colon>

The project supplies, in the handler's namespace beside the handler, `scenarioState : String →
Option σ`, which reads the GIVEN step's whole text (σ may be a dependent pair `(c : C) × τ c` when the
GIVEN writes constants such as a board's size; scenario_case% opens either), and `scenarioShow : σ → List String`, which
renders a state as lines. The WHEN step's fields follow `with` as `name value` pairs split at
commas (a number is a number, anything else a string). Each THEN or AND step names at most one
message, which the handler must send, as its reply or among its outgoing messages to other roles
(sent%), or must not send when the step says NOT; at least one step names one. A THEN or AND
step with a colon gives the state after, compared word by word with scenarioShow's lines.

Like scripts/handler_check.py, it writes one Lean file under the project's .cache/scenario-check/:
the handlers' files, the protocol file, #check_handlers, a check that LeanFM's own OpenSpec reader
(OpenSpec.requirementsOf, Ears.stepsOf) reads every spec as this script did, and two #guard per
scenario (the state reads; what it sends and the state after are as stated). It elaborates it with
`lake env lean` and reports each scenario by area and name. A scenario it cannot decide is a
finding naming it, and fails the check as a mismatch does.

Usage, from the LeanFM root:
  python3 scripts/scenario_check.py <project-dir> <protocol.lean> <handler.lean>...
Paths after the project directory are relative to it and must stay inside it; so must every spec
file read and the file written.
"""
import os
import re
import subprocess
import sys

from handler_check import inside, split_imports

WHO = "scenario check"
WS = " \t\r\n\f\v"


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t").replace("\r", "\\r") + '"'


def requirements_of(text: str):
    """[(name, [(scenario, [step])])], as LeanFM.OpenSpec.requirementsOf reads a spec."""
    out, cur, scen, step_open = [], None, None, False

    def flush():
        if cur is not None and scen is not None:
            cur[1].append(scen)

    for line in text.split("\n"):
        tl = line.strip(WS)
        was_open = step_open
        step_open = (scen is not None and (tl.startswith("-") or tl.startswith("*"))) or \
            (was_open and tl != "" and (line.startswith(" ") or line.startswith("\t")))
        if tl.startswith("### Requirement:"):
            flush()
            if cur is not None:
                out.append(cur)
            cur, scen = (tl[len("### Requirement:"):].strip(WS), []), None
        elif tl.startswith("#### Scenario:"):
            flush()
            scen = (tl[len("#### Scenario:"):].strip(WS), [])
        elif tl.startswith("## ") or tl.startswith("# "):
            flush()
            if cur is not None:
                out.append(cur)
            cur, scen = None, None
        elif scen is not None:
            bs = scen[1]
            if tl.startswith("-") or tl.startswith("*"):
                bs.append(tl[1:].strip(WS))
            elif tl and (line.startswith(" ") or line.startswith("\t")) and bs and was_open:
                bs[-1] = bs[-1] + " " + tl
    flush()
    if cur is not None:
        out.append(cur)
    return out


def steps_of(steps):
    """[(kind, text)], as LeanFM.Ears.stepsOf reads a scenario's steps."""
    out, last = [], ""
    for st in steps:
        t = st.strip(WS).lstrip("- ").replace("**", "").replace("*", "").strip(WS)
        m = re.match(r"[A-Za-z]*", t)
        w = m.group(0).upper()
        rest = t[len(w):].strip(WS)
        kind = w if w in ("GIVEN", "WHEN", "THEN") else (last if w == "AND" else "")
        if kind:
            out.append((kind, rest))
            last = kind
    return out


def quoted(t: str):
    return re.findall(r"`([^`]*)`", t)


def bindings(text: str):
    """{message: handler} for every message of a protocol file that says handled by."""
    pat = re.compile(r"(\w+)\s+from\s+\w+\s+to\s+\w+[^;{}]*?\bhandled\s+by\s+([\w.']+)\s*;")
    return {m.group(1): m.group(2) for m in pat.finditer(text)}


def fields(after: str):
    """The WHEN step's fields after the message: `with name value, name value`, as Lean field
    assignments; None when they cannot be read."""
    after = after.strip(WS)
    if not after:
        return []
    if not after.lower().startswith("with "):
        return None
    out = []
    for part in re.split(r",|\band\b", after[5:]):
        ws = part.split()
        if not ws:
            continue
        if len(ws) < 2 or not re.fullmatch(r"[A-Za-z_]\w*", ws[0]):
            return None
        val = " ".join(ws[1:])
        if re.fullmatch(r"\d+", val):
            out.append(f"{ws[0]} := {val}")
        else:
            out.append(f"{ws[0]} := {lean_str(val.strip(chr(34)))}")
    return out


def decide_plan(area, req, sname, steps, binds):
    """A state scenario's plan (dict), a finding (str) when it gives a state it cannot decide, or
    None when it is no state scenario (decided by CTL alone)."""
    ss = steps_of(steps)
    given = [t for k, t in ss if k == "GIVEN"]
    when = [t for k, t in ss if k == "WHEN"]
    then = [t for k, t in ss if k == "THEN"]
    if not given:
        return None
    wmsgs = [q for t in when for q in quoted(t)]
    bound = [q for q in wmsgs if q in binds]
    if not bound:
        return None
    label = f"{area} / {req} / {sname}"
    if len(wmsgs) != 1:
        return f"{label}: its WHEN names {len(wmsgs)} messages; a state scenario names one"
    msg = wmsgs[0]
    wtext = next(t for t in when if f"`{msg}`" in t)
    fs = fields(wtext.split(f"`{msg}`", 1)[1])
    if fs is None:
        return f"{label}: its WHEN's fields after `{msg}` are not `with name value, ...`"
    sends = []
    for t in then:
        qs = quoted(t)
        if len(qs) > 1:
            return f"{label}: a THEN step names {len(qs)} messages; each step of a state scenario names at most one"
        if qs:
            sends.append((qs[0], bool(re.search(r"\bNOT\b", t))))
    if not sends:
        return f"{label}: its THEN names no message; a state scenario names what the server sends"
    after = [t.split(":", 1)[1] for t in then if ":" in t]
    if len(after) > 1:
        return f"{label}: {len(after)} THEN steps give a state after; one may"
    handler = binds[msg]
    ns = handler.rsplit(".", 1)[0] + "." if "." in handler else ""
    return {"label": label, "given": " ".join(given), "handler": handler, "ns": ns, "msg": msg,
            "fields": fs, "sends": sends, "after": after[0].split() if after else None}


def main() -> int:
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    root = os.path.realpath(sys.argv[1])
    protocol = inside(root, sys.argv[2], WHO)
    handlers = [inside(root, h, WHO) for h in sys.argv[3:]]
    binds = bindings(open(protocol, encoding="utf-8").read())
    specs_dir = os.path.join(root, "openspec", "specs")
    specs = []
    if os.path.isdir(specs_dir):
        for area in sorted(os.listdir(specs_dir)):
            rel = os.path.join("openspec", "specs", area, "spec.md")
            if os.path.lexists(os.path.join(root, rel)):
                specs.append((area, inside(root, rel, WHO)))
    plans, findings, reader = [], [], []
    for area, path in specs:
        text = open(path, encoding="utf-8").read()
        reqs = requirements_of(text)
        reader.append((area, text, reqs))
        for req, scens in reqs:
            for sname, steps in scens:
                p = decide_plan(area, req, sname, steps, binds)
                if isinstance(p, str):
                    findings.append(p)
                elif p:
                    plans.append(p)

    imports = ["import LeanFM.Session", "import LeanFM.Session.Scenario", "import LeanFM.OpenSpec"]
    parts = []
    for f in handlers + [protocol]:
        imps, body = split_imports(open(f, encoding="utf-8").read(), handlers + [protocol], root)
        imports += [i for i in imps if i not in imports]
        parts.append(f"-- from {os.path.relpath(f, root)}\n{body}")
    lines = ("\n".join(imports) + "\n\n" + "\n\n".join(parts) + "\n\n#check_handlers\n").split("\n")
    # LeanFM's own reader reads every spec as this script did
    for area, text, reqs in reader:
        want = "[" + ", ".join("[" + ", ".join(
            f"({lean_str(n)}, [" + ", ".join(f"({lean_str(k)}, {lean_str(t)})" for k, t in steps_of(st)) + "])"
            for n, st in scens) + "]" for _, scens in reqs) + "]"
        lines.append(f"-- {area}: LeanFM's OpenSpec reader agrees")
        lines.append(f"#guard ((LeanFM.OpenSpec.requirementsOf {lean_str(area)} {lean_str(text)}).map fun r => "
                     f"r.scenarios.map fun (n, st) => (n, LeanFM.Ears.stepsOf st)) == ({want} : List (List (String × List (String × String))))")
    reader_lines = (len(lines) - 2 * len(reader), len(lines))
    where = {}
    for k, p in enumerate(plans):
        st = f"{p['ns']}scenarioState {lean_str(p['given'])}"
        run = f"{p['handler']} s {{ {', '.join(p['fields'])} }}"
        after = "true" if p["after"] is None else \
            f"(({p['ns']}scenarioShow out.1).flatMap LeanFM.Session.scenarioWords) == [{', '.join(lean_str(w) for w in p['after'])}]"
        lines.append(f"-- scenario {k}: {p['label']}")
        where[len(lines) + 1] = (k, "its GIVEN gives no state scenarioState reads")
        lines.append(f"#guard ({st}).isSome")
        where[len(lines) + 1] = (k, f"what it sends or the state after differs from what it states")
        sent = " && ".join((f"!(sent% out.2 {lean_str(m)})" if neg else f"sent% out.2 {lean_str(m)}")
                           for m, neg in p["sends"])
        said = ", ".join((f"(sent% out.2 {lean_str(m)})") for m, _ in p["sends"])
        lines.append(f"#guard scenario_case% false ({st}) s => let out := {run}; "
                     f"{sent} && {after}")
        where[len(lines) + 1] = (k, f"what it sends or the state after differs from what it states")
        lines.append(f"#eval IO.println (\"scenario {k} gives \" ++ toString (scenario_case% (none : Option (List Bool × List String)) ({st}) s => "
                     f"let out := {run}; some ([{said}], {p['ns']}scenarioShow out.1)))")
    cache = os.path.join(root, ".cache")
    out_dir = os.path.realpath(os.path.join(cache, "scenario-check"))
    if os.path.commonpath([root, out_dir]) != root:
        sys.exit(f"{WHO}: {out_dir} is outside the project {root}")
    os.makedirs(out_dir, exist_ok=True)
    check = os.path.join(out_dir, "Check.lean")
    with open(check, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    run = subprocess.run(["lake", "env", "lean", check], capture_output=True, text=True)
    output = run.stdout + run.stderr
    failed, other = {}, []
    gives = {}
    for line in output.splitlines():
        m = re.match(r"scenario (\d+) gives (.*)", line)
        if m:
            gives[int(m.group(1))] = m.group(2)
            continue
        m = re.match(r".*?:(\d+):\d+: error", line)
        if m:
            ln = int(m.group(1))
            if ln in where:
                k, why = where[ln]
                said = line.split("error:", 1)[-1].strip()
                # a #guard that evaluates to false says Expression; anything else is Lean's own refusal
                failed.setdefault(k, why if said.startswith("Expression") or not said else f"Lean refuses it: {said}")
            elif reader_lines[0] < ln <= reader_lines[1]:
                other.append("LeanFM's OpenSpec reader reads a spec differently from this script: " + line)
            else:
                other.append(line)
    bad = 0
    for k, p in enumerate(plans):
        if k in failed:
            bad += 1
            print(f"FAIL {p['label']}: {failed[k]} (whether each message it names is sent, the state after: {gives.get(k, 'none')})")
        else:
            print(f"ok   {p['label']}")
    for f in findings:
        bad += 1
        print(f"UNDECIDED {f}")
    for o in other:
        print(o)
    if run.returncode != 0 and not failed and not other:
        print(output[-2000:])
    print(f"scenarios: {len(plans) + len(findings)} with a state, {len(plans) - len(failed)} decided as stated, {bad} failing")
    if bad or other or run.returncode != 0:
        print(f"scenario check failed: {os.path.relpath(check, root)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
