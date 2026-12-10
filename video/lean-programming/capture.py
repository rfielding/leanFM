"""Capture the material of "Lean as a programming language", for real.

Saves to data/capture.json, and each drawing as data/*.png:
- the server's own lines, cut verbatim from Server.lean and LeanFM/MCP.lean by the definitions they
  belong to, so an edit to the server changes what the video shows or stops this capture;
- one real exchange over TCP: leanfm-server started on a port the system picks, a tools/call written
  to its socket byte for byte, and the head of what came back;
- how often each construct appears, measured over the tracked .lean files;
- what Lean prints for video/lean-programming/Constructs.lean (lake env lean --json);
- PaxosKV's requirements block, the requirements check over it, and session_ctl's answers (strong and
  weak implication over a trigger that cannot happen, and a write answered when Kv1 or Kv0 may crash),
  LeanFM served over stdio as a project's MCP configuration serves it;
- GoServer's handler binding, its exploreHandler configuration and Assume, elaborated with a tail that
  prints the exploration and the check under the assumption; and TLC run on Board.tla now.
Usage: capture.py
"""
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from capturelib import ROOT, EXE, save, scrub, mcp, png, fail  # noqa: E402

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data")
BUILD = os.path.join(D, "build")
SERVER = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-server")
REQCHECK = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-requirements-check")
GS = os.path.join(ROOT, "projects", "GoServer", "spec")
PAXOS = "projects/PaxosKV/spec/PaxosKV.leanfm"
TLA_JAR = os.path.join(ROOT, ".toolchains", "tla", "tla2tools-1.7.4.jar")
CAP = ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0"]
ANSWERED = "(stronglyImplies (on PutRequest) (inevitably (on PutResponse)))"
NEVER = "(and (on PutRequest) (on PutResponse))"


def read(rel):
    return open(os.path.join(ROOT, rel), encoding="utf-8").read()


def capped(cmd, **kw):
    """A memory-hungry command in its own capped scope where systemd-run works, plainly otherwise."""
    ok = shutil.which("systemd-run") and subprocess.run(CAP + ["true"], capture_output=True).returncode == 0
    return subprocess.run((CAP if ok else []) + cmd, capture_output=True, text=True, **kw)


def lines_from(text, start, stop=None, count=None):
    """The lines from the first starting with start (stripped of indentation) through the first line
    after it starting with stop, or count lines; the capture stops when a line is not found."""
    ls = text.splitlines()
    i = next((k for k, l in enumerate(ls) if l.strip().startswith(start)), None)
    if i is None:
        fail(f"no line starting {start!r}")
    if count:
        return ls[i:i + count]
    j = next((k for k in range(i + 1, len(ls)) if ls[k].strip().startswith(stop)), None)
    if j is None:
        fail(f"no line starting {stop!r} after {start!r}")
    return ls[i:j + 1]


def definition(text, start):
    """A definition from its first line to the line before the next blank line."""
    ls = text.splitlines()
    i = next((k for k, l in enumerate(ls) if l.startswith(start)), None)
    if i is None:
        fail(f"no line starting {start!r}")
    j = next((k for k in range(i, len(ls)) if not ls[k].strip()), len(ls))
    return ls[i:j]


def dedent(ls):
    pad = min(len(l) - len(l.lstrip()) for l in ls if l.strip())
    return [l[pad:] for l in ls]


def dispatch_lines(m):
    """dispatchJsonCore's lines on the way from a JSON-RPC method to a tool, each verbatim, … where
    lines are left out."""
    body = definition(m, "def dispatchJsonCore")
    body = m.splitlines()[m.splitlines().index(body[0]):]
    want = ["def dispatchJsonCore", "let method ← match", "match method with", '| "tools/list" =>', '| "tools/call" =>',
            'match stringField params "name" with', "| .ok name =>", "let args := (field params", "let args := LeanFM.CallLimits.rewrite"]
    out, at = [], 0
    for w in want:
        k = next((i for i in range(at, len(body)) if body[i].strip().startswith(w)), None)
        if k is None:
            fail(f"dispatchJsonCore has no line starting {w!r}")
        if out and k > at:
            out.append("…")
        out.append(body[k]); at = k + 1
    return out


def server_code():
    s, m = read("Server.lean"), read("LeanFM/MCP.lean")
    return {
        "imports": [l for l in s.splitlines() if l.startswith("import Std")],
        "abbrevs": [l for l in s.splitlines() if l.startswith("abbrev Tcp")],
        "bindAddr": definition(s, "def bindAddr"),
        "listen": dedent(lines_from(s, "let server ← Std.Async.TCP.Socket.Server.mk", count=3)),
        "serveLoop": definition(s, "partial def serveLoop"),
        "recv": dedent(lines_from(s, "let timer ← Std.Async.Selector.sleep", ".case timer")),
        "route": dedent(lines_from(s, 'else if path == "/mcp" then', "[\"MCP-Protocol-Version")),
        "toolsCall": dispatch_lines(m),
        "dispatch": dedent([l for l in m.splitlines() if 'if name == "session_ctl" then ctlCached args' in l]),
        "keptViews": lines_from(m, "initialize keptViews", count=1),
        "cached": definition(m, "def protocolViewCached")[:12],
    }


def tcp_exchange():
    """leanfm-server on a port the system picks; one tools/call over a plain socket."""
    p = subprocess.Popen([SERVER], cwd=ROOT, env={**os.environ, "LEANFM_PORT": "0"},
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    try:
        port, listening, t0 = None, None, time.time()
        while port is None and time.time() - t0 < 60:
            line = p.stdout.readline()
            if not line:
                break
            m = re.match(r"LeanFM server listening on http://127\.0\.0\.1:(\d+)", line)
            if m:
                port, listening = int(m.group(1)), line.strip()
        if port is None:
            fail("leanfm-server printed no listening line")
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                           "params": {"name": "explain_formula", "arguments": {"formula": ANSWERED}}})
        req = (f"POST /mcp HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Type: application/json\r\n"
               f"Accept: application/json, text/event-stream\r\nContent-Length: {len(body.encode())}\r\n"
               f"Connection: close\r\n\r\n{body}")
        with socket.create_connection(("127.0.0.1", port), timeout=60) as c:
            c.sendall(req.encode())
            got = b""
            while True:
                chunk = c.recv(65536)
                if not chunk:
                    break
                got += chunk
        head, _, rest = got.decode().partition("\r\n\r\n")
        answer = json.loads(rest)["result"]["structuredContent"]
        return {"listening": re.sub(r":\d+", ":<port>", listening, count=1), "request": req.replace(str(port), "<port>"),
                "head": head.splitlines(), "bytes": len(got), "notation": answer["notation"], "reading": answer["reading"]}
    finally:
        p.terminate()
        p.wait(timeout=30)


def counts():
    files = subprocess.run(["git", "ls-files", "*.lean"], cwd=ROOT, capture_output=True, text=True).stdout.split()
    files = [f for f in files if not f.startswith(("projects/", "reports/", "video/"))]
    text = "\n".join(read(f) for f in files)
    n = lambda pat: len(re.findall(pat, text, re.M))
    return {"files": len(files), "lines": text.count("\n"), "boundary": "tracked .lean files outside projects/, reports/ and video/",
            "rows": [["def", n(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|partial) )*def ")],
                     ["partial def", n(r"\bpartial def ")],
                     ["structure", n(r"^\s*structure ")],
                     ["inductive", n(r"^\s*inductive ")],
                     ["match … with", n(r"\bmatch .* with")],
                     ["← (bind in do)", n(r"←")],
                     ["Except", n(r"\bExcept\b")],
                     ["Json", n(r"\bJson\b")],
                     ["initialize … IO.Ref", n(r"^initialize \w+ : IO\.Ref")],
                     ["IO.asTask", n(r"IO\.asTask")],
                     ["#guard", n(r"^\s*#guard")],
                     ["theorem", n(r"^\s*(?:private )?theorem ")],
                     ["Fin", n(r"\bFin\b")],
                     ["by decide", n(r"\bby decide\b")],
                     ["native_decide", n(r"\bnative_decide\b")]]}


def lean_messages():
    rel = "video/lean-programming/Constructs.lean"
    r = subprocess.run(["lake", "env", "lean", "--json", rel], cwd=ROOT, capture_output=True, text=True)
    msgs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    if r.returncode != 0 or any(m["severity"] == "error" for m in msgs):
        fail(f"{rel} does not compile: {r.stdout[-1500:]}")
    return {"text": read(rel), "messages": [{"line": m["pos"]["line"], "text": m["data"]} for m in msgs]}


def mistakes():
    """Each file in mistakes/ must fail to compile; its errors as Lean printed them."""
    out = {}
    for f in sorted(os.listdir(os.path.join(D, "mistakes"))):
        rel = f"video/lean-programming/mistakes/{f}"
        r = subprocess.run(["lake", "env", "lean", "--json", rel], cwd=ROOT, capture_output=True, text=True)
        errs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
        errs = [{"line": m["pos"]["line"], "text": m["data"]} for m in errs if m["severity"] == "error"]
        if r.returncode == 0 or not errs:
            fail(f"{rel} was meant to fail and compiled")
        out[f] = {"source": read(rel).splitlines(), "errors": errs}
    return out


def requirements():
    text = read(PAXOS)
    block = text[text.index("requirements {"):].splitlines()
    block = block[:next(k for k, l in enumerate(block) if l.strip() == "}") + 1]
    r = subprocess.run([REQCHECK, "PaxosKV"], cwd=ROOT, capture_output=True, text=True, timeout=900)
    summary = [l for l in r.stdout.splitlines() + r.stderr.splitlines() if l.startswith("PaxosKV:")]
    if r.returncode != 0 or not summary or " 0 failing" not in summary[0]:
        fail(f"the PaxosKV requirements check fails:\n{r.stdout[-1500:]}{r.stderr[-1500:]}")
    return {"block": block, "summary": summary[0], "command": "leanfm-requirements-check PaxosKV"}


def ctl():
    proto = read(PAXOS).split("requirements {")[0]
    q = {"lean": proto, "protocolName": "QuorumWrite"}
    calls = [("strong", "session_ctl", dict(q, formula=f"(stronglyImplies {NEVER} (inevitably (on PutResponse)))")),
             ("weak", "session_ctl", dict(q, formula=f"(weaklyImplies {NEVER} (inevitably (on PutResponse)))")),
             ("kv1", "session_ctl", dict(q, formula=ANSWERED, allowing=["(crashed Kv1)"])),
             ("kv0", "session_ctl", dict(q, formula=ANSWERED, allowing=["(crashed Kv0)"])),
             ("diagram", "session_diagram", dict(q, theme="dark"))]
    out = mcp(calls, "video-lean-programming")
    png(DATA, out["diagram"]["body"]["svg"], "quorumwrite")
    keep = ("verdict", "notation", "reading", "states", "report", "assumptions")
    res = {k: {"formula": args["formula"], "allowing": args.get("allowing", []),
               **{f: out[k]["body"].get(f) for f in keep}} for k, _, args in calls[:4]}
    want = {"strong": "disproved", "weak": "proved", "kv1": "proved", "kv0": "disproved"}
    for k, v in want.items():
        if res[k]["verdict"] != v:
            fail(f"session_ctl {k}: {res[k]['verdict']}, the episode says {v}")
    return res


TAIL = """
namespace GoServer.Board
open LeanFM.Session
#eval let r := explore2 (· == .played)
  s!"explore2: states {r.states} steps {r.steps} failures {r.failures} MovePlayed {r.fired} complete {r.complete}"
#eval let c := model2.check event 100000 [legalOnly] alternates.formula
  s!"alternates under legalOnly: verdict {c.verdict} droppedSteps {c.droppedSteps} droppedChanging {c.droppedChanging}"
#eval let c := model2.check event 100000 [] alternates.formula
  s!"alternates with no assumption: verdict {c.verdict}"
#eval s!"checks {checks.length}, every verdict as expected {checks.all Checked.ok}"
#eval s!"centre of an empty board: {repr (onPlayMove (at3 (ofRows ["...", "...", "..."])) { kind := "place", x := 1, y := 1 }).2.1}"
#eval s!"centre already taken: {repr (onPlayMove (at3 (ofRows ["...", ".1.", "..."])) { kind := "place", x := 1, y := 1 }).2.1}"
end GoServer.Board
"""


def board():
    gs = read("projects/GoServer/spec/GoServer.leanfm")
    b = read("projects/GoServer/spec/Board.lean")
    checks = read("projects/GoServer/spec/BoardChecks.lean")
    joined = b + "\n" + "\n".join(l for l in checks.splitlines() if not l.startswith("import ")) + "\n" + TAIL
    src = os.path.join(BUILD, "BoardTail.lean")
    open(src, "w").write(joined)
    r = capped(["lake", "env", "lean", src], cwd=ROOT, timeout=900)
    printed = [json.loads(l) for l in r.stdout.splitlines() if l.startswith('"')]
    if r.returncode != 0 or len(printed) != 6:
        fail(f"spec/Board.lean and spec/BoardChecks.lean with the tail did not elaborate:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    sig = read("LeanFM/Session/HandlerExplore.lean")
    return {"binding": lines_from(gs, "protocol PlayMoveP", "handled by GoServer.Board.onPlayMove"),
            "signature": lines_from(sig, "def exploreHandler", "(bound : Nat)"),
            "model2": definition(checks, "def model2"),
            "explore2": definition(checks, "def explore2") + [""] + lines_from(checks, "-- 680 positions", count=3),
            "assume": definition(read("LeanFM/Session/HandlerCtl.lean"), "structure Assume"),
            "legalOnly": definition(checks, "def legalOnly"),
            "refines": definition(checks, "structure Refines"),
            "conjecture": definition(checks, "def MoveLawsHold"),
            "cfg": [l for l in read("projects/GoServer/spec/Board.cfg").splitlines() if not l.startswith("\\*")],
            "printed": printed,
            "types": {k: definition(b, k) for k in ("inductive Cell", "inductive Move", "structure State", "def start",
                                                    "def nextPlayer", "def legal", "instance (s : State n k)", "def decode",
                                                    "def doPlay", "def onPlayMove")},
            "laws": {k: definition(checks, k) for k in ("def Plays", "theorem occupied_has_no_result", "theorem deterministic",
                                                       "theorem not_vacuous", "theorem played_is_plays", "theorem rejected_keeps_state",
                                                       "theorem play_refines", "theorem refusing_fails")},
            "checkLaws": lines_from(checks, "#guard checkLaws 2 2", count=4),
            "library": {k: definition(read("LeanFM/Session/Handler.lean"), k) for k in ("abbrev Action", "def handler", "theorem handler_cases")}}


def tlc():
    work = os.path.join(BUILD, "tla")
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    for f in ("Board.tla", "Board.cfg"):
        shutil.copy(os.path.join(GS, f), work)
    if not os.path.exists(TLA_JAR):
        return None
    r = capped(["java", "-XX:+UseParallelGC", "-jar", TLA_JAR, "-workers", "4", "-metadir", os.path.join(work, "states"),
                "-config", "Board.cfg", "Board.tla"], cwd=work, timeout=900)
    text = r.stdout + r.stderr
    m = re.search(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue", text)
    if r.returncode != 0 or not m or "No error has been found" not in text:
        fail(f"TLC did not finish without error:\n{text[-2000:]}")
    return {"lines": [l for l in text.splitlines() if l.startswith(("TLC2 Version", "Model checking completed"))
                      or "distinct states found" in l], "generated": int(m.group(1)), "distinct": int(m.group(2))}


def main():
    for need in (EXE, SERVER, REQCHECK):
        if not os.access(need, os.X_OK):
            fail(f"{need} is not built; run make build")
    os.makedirs(DATA, exist_ok=True)
    os.makedirs(BUILD, exist_ok=True)
    out = {"server": server_code(), "tcp": tcp_exchange(), "counts": counts(), "lean": lean_messages(), "mistakes": mistakes(),
           "requirements": requirements(), "ctl": ctl(), "board": board(), "tlc": tlc()}
    save(os.path.join(DATA, "capture.json"), out)
    print(scrub(f"captured the server's code, one TCP exchange ({out['tcp']['bytes']} bytes back), "
                f"{len(out['lean']['messages'])} Lean messages, PaxosKV ({out['requirements']['summary']}), "
                f"4 CTL verdicts, the board's exploration and TLC into {DATA}"))


if __name__ == "__main__":
    main()
