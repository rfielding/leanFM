#!/usr/bin/env python3
"""Throughput by load, recovered from a busy log, and the SLA checked over it as STL.

1. scripts/busy_log.py writes a busy day of uploads and their processing to logs/events.log.
2. LeanFM's reduce_run reads that log by name (IslandUploads/events) and runs spec/throughput.reduce:
   each piece of work (an upload part, a label, a celebrity check, a text extraction, a translation)
   is a row (task, load, bytes, ms) under the load it started at, and each task's total throughput,
   bytes/ms times the load, is drawn as a stacked chart over the load, in bands of 4.
3. The curve is written as samples, reports/mcp/throughput-samples.json, the evidence spec/Measured.leanfm
   gives for the SLA's signal requirements in spec/IslandUploads.leanfm; LeanFM's check_signal checks
   the same claims here, the load standing where time usually does.

Every number is a LeanFM tool's answer over MCP (leanfm-mcp --stdio, started from the LeanFM
checkout two directories up). The program runs millions of steps, past the interactive default, so
this script, as the operator, raises the tick budget with LEANFM_REDUCE_TICKS. Outputs go below this
project root: reports/mcp/throughput.png, throughput-dark.png, sla.png, sla-dark.png and
throughput.tex and throughput-samples.json.
"""
import json
import os
import subprocess
import sys

PROJECT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEANFM = os.path.dirname(os.path.dirname(PROJECT))
OUT = os.path.join(PROJECT, "reports", "mcp")
TICKS = "20000000"
# the SLA, as STL over the throughput-by-load curve (t is the load, in uploads in flight)
CLAIMS = [
    ("At any load the service moves at least 15 MB/s", "(always (above total 15000))", None),
    ("From 5 to 16 uploads in flight it moves at least 25 MB/s", "(throughout 8 (above total 25000))", 6.5),
]


def mcp(calls):
    msgs = [{"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-06-18",
            "capabilities": {}, "clientInfo": {"name": "islanduploads-throughput", "version": "1"}}},
            {"jsonrpc": "2.0", "method": "notifications/initialized"}]
    for i, (name, args) in enumerate(calls, 1):
        msgs.append({"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": name, "arguments": args}})
    p = subprocess.run([os.path.join(LEANFM, ".lake", "build", "bin", "leanfm-mcp"), "--stdio", "--root", LEANFM],
                       cwd=LEANFM, input="".join(json.dumps(m) + "\n" for m in msgs), capture_output=True, text=True,
                       timeout=900, env={**os.environ, "LEANFM_REDUCE_TICKS": TICKS})
    replies = {}
    for line in p.stdout.splitlines():
        if line.startswith("{"):
            r = json.loads(line)
            if "id" in r and r["id"]:
                replies[r["id"]] = r
    out = []
    for i, (name, _) in enumerate(calls, 1):
        res = replies.get(i, {}).get("result")
        if not res or res.get("isError"):
            text = res and "".join(c.get("text", "") for c in res.get("content", []))
            raise SystemExit(f"FAIL: {name}: {text or replies.get(i)}")
        out.append(res["structuredContent"])
    return out


def png(svg, name):
    path = os.path.join(OUT, name + ".svg")
    open(path, "w").write(svg)
    subprocess.run([sys.executable, os.path.join(LEANFM, "scripts", "svg_to_pdf.py"), path], check=True, capture_output=True)
    subprocess.run(["pdftoppm", "-png", "-r", "150", "-singlefile", path[:-4] + ".pdf", os.path.join(OUT, name)], check=True)
    for ext in (".svg", ".pdf"):
        os.unlink(path[:-4] + ext)


def main():
    subprocess.run([sys.executable, os.path.join(PROJECT, "scripts", "busy_log.py")], check=True)
    program = open(os.path.join(PROJECT, "spec", "throughput.reduce")).read()
    run = lambda theme: ("reduce_run", {"program": program, "serverLog": "IslandUploads/events", "lastLines": 100000, "theme": theme})
    light, dark = mcp([run("light"), run("dark")])
    os.makedirs(OUT, exist_ok=True)
    chart = lambda a: next(o for o in a["outputs"] if isinstance(o.get("value"), dict) and o["value"].get("kind") == "stacked")
    png(chart(light)["svg"], "throughput")
    png(chart(dark)["svg"], "throughput-dark")
    series = chart(light)["value"]["series"]
    xs = [d["x"]["value"] for d in series[0]["data"]]
    samples = []
    for i, x in enumerate(xs):
        s = {"t": x}
        for sr in series:
            s[sr["name"]] = sr["data"][i]["y"]["value"]
        s["total"] = sum(sr["data"][i]["y"]["value"] for sr in series)
        samples.append(s)
    # the samples are the evidence spec/Measured.leanfm names for the SLA's signal requirements
    open(os.path.join(OUT, "throughput-samples.json"), "w").write(json.dumps(samples, indent=1) + "\n")
    calls = []
    for _, claim, frm in CLAIMS:
        for theme in ("light", "dark"):
            args = {"claim": claim, "samples": samples, "theme": theme}
            if frm is not None:
                args["from"] = frm
            calls.append(("check_signal", args))
    answers = mcp(calls)
    lines = [f"reduce_run: {light['reading']}", ""]
    for k, (name, claim, frm) in enumerate(CLAIMS):
        a = answers[2 * k]
        lines.append(f"{name}\n  {claim}" + (f" from {frm}" if frm is not None else "") +
                     f"\n  {a['verdict']}, margin {a.get('margin')} kB/s")
        if k == 0:
            png(a["svg"], "sla")
            png(answers[2 * k + 1]["svg"], "sla-dark")
    lines.append("")
    pairs = [f"{s['t']:g}: {round(s['total'])}" for s in samples]
    lines.append("total kB/s by load:")
    lines += ["  " + ", ".join(pairs[i:i + 5]) for i in range(0, len(pairs), 5)]
    text = "\n".join(lines)
    tex = "\\begin{Verbatim}[fontsize=\\footnotesize]\n" + text + "\n\\end{Verbatim}\n"
    open(os.path.join(OUT, "throughput.tex"), "w").write(tex)
    print(text)
    bad = [CLAIMS[k][0] for k in range(len(CLAIMS)) if answers[2 * k]["verdict"] != "holds"]
    if bad:
        raise SystemExit("FAIL: the SLA fails: " + "; ".join(bad))
    print("ok: throughput by load and the SLA written to reports/mcp")


if __name__ == "__main__":
    main()
