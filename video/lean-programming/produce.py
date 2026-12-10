"""Lean as a programming language: LeanFM's server from the TCP socket to an MCP tool, the constructs
it is written in, CTL for the temporal requirements (PaxosKV), and the TLA-like parts written in Lean
(a handler bound to a message, exploreHandler as TLC, Assume as ASSUME), with what is not covered.
Every line of code is cut verbatim from the source by capture.py, and every answer and number is the
one capture.py saved from a real run. Writes lean-programming.mp4.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "lean-programming.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
S, TCP, CNT, LEAN, REQ, CTL, BRD, TLC = (CAP[k] for k in ("server", "tcp", "counts", "lean", "requirements", "ctl", "board", "tlc"))
SRC = LEAN["text"].splitlines()
MSG = {m["line"]: m["text"] for m in LEAN["messages"]}


def region(name):
    """A --@scene region of Constructs.lean, each #eval followed by what Lean printed for it."""
    i = SRC.index(f"--@scene {name}") + 1
    j = next(k for k in range(i, len(SRC)) if SRC[k] == "--@end")
    out, waiting = [], None
    for k in range(i, j):
        if waiting and not SRC[k][:1].isspace():
            out.append("  ⇒ " + waiting); waiting = None
        out.append(SRC[k])
        if (k + 1) in MSG:
            waiting = MSG[k + 1]
    if waiting:
        out.append("  ⇒ " + waiting)
    return out


def code(d, x, y, w, h, head, lines, size=24):
    """Source text in the double rule, one colour, with Lean's answers (⇒) in green."""
    d.rectangle([x, y, x + w, y + h], fill=CARD)
    d.rectangle([x, y, x + w, y + h], outline=(128, 128, 128), width=2)
    d.rectangle([x - 5, y - 5, x + w + 5, y + h + 5], outline=(128, 128, 128), width=2)
    d.text((x + 20, y + 14), head, font=F(M, 22), fill=BLUE)
    f = F(M, size); lh = int(size * 1.36); yy = y + 54; cw = d.textlength("M", font=f); room = int((w - 40) / cw)
    for line in lines:
        fill = GREEN if line.lstrip().startswith("⇒") else MUTED if line.lstrip().startswith(("--", "/--", "…")) else TEXT
        for k in range(0, max(1, len(line)), room):
            if yy + lh > y + h - 8:
                sys.exit(f"{head}: {len(lines)} lines do not fit at size {size}")
            d.text((x + 20 + (0 if k == 0 else 2 * cw), yy), line[k:k + room], font=f, fill=fill); yy += lh


def bullets(d, x, y, items, size=32, w=None):
    for it in items:
        d.text((x, y), "·", font=F(B, size), fill=AMBER)
        y = wrap(d, x + 34, y, it, F(R, size), (w or W - 2 * x) - 34, TEXT, 8) + 10
    return y


P = BRD["printed"]
for l in P:
    if l.startswith("explore2:"):
        f = l.split()
        EXP = {f[k]: f[k + 1] for k in range(1, len(f) - 1, 2)}
STEPS, STATES, PLAYED = int(EXP["steps"]), int(EXP["states"]), int(EXP["MovePlayed"])
OFFERED = 6  # model2 offers a pass, one place off the board and each of the 4 points: offered 2
expanded = STEPS // OFFERED
if STEPS != expanded * OFFERED:
    sys.exit("the handler's steps are not offered messages times expanded positions")
ALT = next(l for l in P if l.startswith("alternates under"))
DROPPED = int(ALT.split("droppedSteps ")[1].split()[0])
ROWS = dict((r[0], r[1]) for r in CNT["rows"])


@scene("title", "Lean as a programming language. Lean 4 is a theorem prover and a compiled language, and LeanFM's server is a Lean program: "
       "a TCP socket, HTTP, and MCP, the protocol an assistant uses to call tools. We follow one request through it, then show "
       "CTL for the temporal parts and Lean for the TLA plus like parts. Every line is cut from the source, every answer from a real run.")
def _(p):
    img, d = base("an episode", "Lean as a programming language", "a TCP socket, HTTP, and MCP, in LeanFM's own server")
    y = 280
    for k, item in enumerate(["The socket: bind, listen, accept", "Bytes into a request, a request into MCP",
                              "One real exchange over TCP", "Dispatch, caches, and the constructs used",
                              "CTL for the temporal parts: PaxosKV", "Strong and weak implication, crashes",
                              "TLA-like parts in Lean: handlers, exploreHandler, Assume", "What is not covered"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 48
    links(d, max(y + 40, 760)); img.save(p)


@scene("socket", "Server dot lean imports Std dot Async dot TCP and names its socket types with abbrev. Bind address is a pure function "
       "to 127.0.0.1, so no other machine can reach it. Main binds and listens with a backlog of 128.\n\nServe loop is a partial def: "
       "accept, dot block to wait, a task per connection with I O dot as Task, and a call to itself.", chapter="The socket")
def _(p):
    img, d = base("1 · Server.lean", "Bind, listen, accept", "Std.Async.TCP, abbrev, a pure address, a partial def loop")
    code(d, 80, 240, 740, 790, "Server.lean", S["imports"] + [""] + S["abbrevs"] + [""] + S["bindAddr"] + ["", "…  in main"] + S["listen"], 24)
    code(d, 860, 240, W - 940, 790, "Server.lean", S["serveLoop"], 20)
    img.save(p)


@scene("bytes", "Read request races the client's next 64 kilobytes against a timer, so a silent client cannot hold the connection. "
       "Then routing is an if chain: a POST to slash M C P goes to the MCP dispatcher, and the answer carries the protocol version.", chapter="Bytes into a request")
def _(p):
    img, d = base("2 · Server.lean", "Bytes, a timer, and one route", "readRequest and responseForRequest")
    code(d, 80, 240, W - 160, 300, "Server.lean: readRequest", S["recv"], 25)
    code(d, 80, 580, W - 160, 440, "Server.lean: responseForRequest", S["route"], 25)
    img.save(p)


@scene("wire", f"One exchange, made during this capture: the server on a port the system picked, and this request written to a plain socket "
       f"byte for byte. It answered {TCP['bytes']} bytes, with the MCP version in the headers.",
       chapter="One real exchange")
def _(p):
    img, d = base("3 · over TCP", "One request, as written to the socket", "leanfm-server, LEANFM_PORT=0, a plain Python socket")
    req = TCP["request"].split("\r\n")
    body = req[-1]
    req_lines = [l + "\\r\\n" for l in req[:-1]] + [body[k:k + 86] for k in range(0, len(body), 86)]
    tool_out(d, 80, 240, W - 160, 360, TCP["listening"], req_lines, 22, plain=True)
    ans = TCP["head"] + ["", "notation: " + TCP["notation"]]
    tool_out(d, 80, 640, W - 160, 400, f"the answer, {TCP['bytes']} bytes", ans, 22, plain=True)
    img.save(p)


@scene("dispatch", "In M C P dot lean, dispatch is a match on the JSON RPC method, then on the tool's name. Session C T L and protocol view go "
       "to their caches. Every other tool goes through tool result, a pure function from JSON to JSON. The effects live at the edges.",
       chapter="Dispatch")
def _(p):
    img, d = base("4 · LeanFM/MCP.lean", "From a JSON-RPC method to a tool", "match, Except, Json, and pure at the centre")
    code(d, 80, 240, W - 160, 560, "LeanFM/MCP.lean: dispatchJsonCore (lines left out as …)", S["toolsCall"], 21)
    code(d, 80, 840, W - 160, 190, "LeanFM/MCP.lean: the one line every other tool goes through", S["dispatch"], 22)
    img.save(p)


@scene("cache", "The caches are the only mutable state: I O dot Refs made once by initialize. Protocol view cached keys an answer by a hash "
       "of the arguments' JSON text, returns a hit marked kept, and keeps the last eight. The type, I O of Except String Json, says all of that.", chapter="Caches")
def _(p):
    img, d = base("5 · LeanFM/MCP.lean", "initialize, IO.Ref, and a cache key", "the server's only mutable state")
    code(d, 80, 240, W - 160, 780, "LeanFM/MCP.lean", S["keptViews"] + [""] + S["cached"], 25)
    img.save(p)


@scene("constructs", "The same constructs, small enough to run, in this episode's own Lean file; make video check compiles it, and each eval is "
       "followed by what Lean printed. Except with do and match, JSON fields parsed with their types, equal arguments hashing equally, "
       "and an I O dot Ref keeping two answers.", chapter="The constructs, run")
def _(p):
    img, d = base("6 · video/lean-programming/Constructs.lean", "The constructs, run", "lake env lean: each #eval and what Lean printed")
    code(d, 80, 240, 900, 410, "Except, do, match", region("except"), 16)
    code(d, 80, 690, 900, 340, "IO.Ref", region("ref")[1:], 17)
    code(d, 1020, 240, W - 1100, 790, "Json and hash", region("json"), 19)
    img.save(p)


@scene("counts", f"Across LeanFM's {CNT['files']} Lean files: {ROWS['def']} definitions, {ROWS['partial def']} partial, {ROWS['structure']} "
       f"structures. Only {ROWS['initialize … IO.Ref']} references made with initialize, and {ROWS['IO.asTask']} uses of as Task. "
       f"Beside them, {ROWS['#guard']} guard lines, tests run as Lean compiles, and {ROWS['theorem']} theorems.", chapter="Counted")
def _(p):
    img, d = base("7 · measured", "The constructs, counted", CNT["boundary"])
    rows = [f"{name:<22}{n:>7}" for name, n in CNT["rows"]]
    tool_out(d, 80, 250, 1000, 760, f"{CNT['files']} files, {CNT['lines']} lines", rows, 32, plain=True)
    bullets(d, 1140, 270, ["pure functions at the centre", "IO at the socket and the caches", "Except for errors a client reads",
                           "Json for every answer", "#guard: tests run at compile time", "theorem: proved for every case"], 30, 700)
    img.save(p)


REQ_SHOWN = [l for l in REQ["block"] if not l.strip().startswith("--")]


@scene("ctl", f"The temporal parts are not do blocks. They are CTL requirements over a protocol. In PaxosKV's block, every write is answered, "
       f"and three entries allow a crash: Kv1, Kv2, or Old B. Three data claims are sorry, stated but not decided. The check reports "
       f"{REQ['summary'].split(': ', 1)[1].split(';')[0]}, none failing.", chapter="CTL: PaxosKV")
def _(p):
    img, d = base("8 · projects/PaxosKV/spec/PaxosKV.leanfm", "Temporal requirements, in CTL", "the requirements block, comments left out")
    code(d, 80, 240, W - 160, 650, "PaxosKV.leanfm", REQ_SHOWN, 19)
    tool_out(d, 80, 920, W - 160, 125, REQ["command"], [REQ["summary"]], 20)
    img.save(p)


def verdict_rows(k):
    a = CTL[k]
    return [f"formula   {a['formula']}"] + ([f"allowing  {' '.join(a['allowing'])}"] if a["allowing"] else []) + \
        [f"{a['verdict']}   over {a['states']} states" + (f"   {a['report']}" if a.get("report") else ""), "", a["reading"]]


@scene("strong_weak", "The trigger here, both messages at once, can never happen. Strongly implies is disproved as vacuous: a feature that cannot "
       "trigger is no feature. Weakly implies is proved: a guarantee about nothing holds. Features are written strongly, guarantees weakly.",
       chapter="Strong and weak implication")
def _(p):
    img, d = base("9 · session_ctl on QuorumWrite", "A feature fails on an impossible trigger", "a guarantee holds on one")
    tool_out(d, 80, 250, W - 160, 300, "session_ctl  (stronglyImplies …)", verdict_rows("strong"), 23)
    tool_out(d, 80, 600, W - 160, 300, "session_ctl  (weaklyImplies …)", verdict_rows("weak"), 23)
    d.text((80, 950), "feature: stronglyImplies or leadsTo    guarantee: weaklyImplies or never", font=F(B, 32), fill=GREEN)
    img.save(p)


@scene("crash", f"A crash is an assumption named with allowing. With Kv1 down, every write is still answered, proved over {CTL['kv1']['states']} "
       "states. With Kv0 down it is disproved: Put Request, Propose, and Kv0 down for ever. Kv0 answers, so only Kv1 and Kv2 are claimed.", chapter="Crashes")
def _(p):
    img, d = base("10 · allowing (crashed R)", "Which crash a write survives", "session_ctl on QuorumWrite, with a crash allowed")
    picture(img, os.path.join(DATA, "quorumwrite.png"), (80, 240, W - 80, 640))
    tool_out(d, 80, 680, 860, 350, "session_ctl  allowing (crashed Kv1)", verdict_rows("kv1"), 19)
    tool_out(d, 980, 680, W - 1060, 350, "session_ctl  allowing (crashed Kv0)", verdict_rows("kv0"), 19)
    img.save(p)


@scene("binding", "Inside one role, one message is handled at a time, so what is left is a function, written in Lean. Play Move is bound to its "
       "handler with handled by, and the binding is type checked. exploreHandler is the TLC of that function.", chapter="Handlers in Lean")
def _(p):
    img, d = base("11 · handled by", "A message bound to a Lean handler", "GoServer.leanfm and LeanFM/Session/HandlerExplore.lean")
    code(d, 80, 240, W - 160, 300, "projects/GoServer/spec/GoServer.leanfm", BRD["binding"], 24)
    code(d, 80, 580, W - 160, 300, "LeanFM/Session/HandlerExplore.lean", BRD["signature"], 24)
    img.save(p)


@scene("tlc_map", "TLC reads INIT, NEXT, a CONSTRAINT and an INVARIANT. GoServer's model says the same in a Lean structure. On the small counter, "
       "exploration reports a failing state when the invariant breaks, and says incomplete when the bound fills first.",
       chapter="TLC's configuration in Lean")
def _(p):
    img, d = base("12 · TLC's configuration", "INIT, NEXT, CONSTRAINT, INVARIANT", "a Model in Lean, Board.cfg in TLA+")
    code(d, 80, 240, 1200, 300, "projects/GoServer/spec/BoardChecks.lean", BRD["model2"], 23)
    code(d, 1320, 240, W - 1400, 300, "Board.cfg", [l for l in BRD["cfg"] if l.strip()], 26)
    ex = region("explore")
    small = ex[ex.index(next(l for l in ex if l.startswith("def run"))):]
    code(d, 80, 580, W - 160, 450, "the same, small (Constructs.lean): (states, steps, failures, firstFailure, fired, complete)", small, 21)
    img.save(p)




@scene("explore", f"On the two by two board it reaches {STATES} positions, none invalid, complete. " + (f"TLC on Board dot t l a, run now, finds "
       f"{TLC['distinct']} distinct states, the {expanded} positions Lean expanded. Agreeing counts are evidence, not a proof." if TLC else "TLC was not run."),
       chapter="exploreHandler and TLC")
def _(p):
    img, d = base("13 · exploreHandler", "What exploring the handler found", "Lean's explorer, and TLC on Board.tla")
    code(d, 80, 240, W - 160, 300, "projects/GoServer/spec/BoardChecks.lean: the counts, fixed by #guard", BRD["explore2"], 22)
    rows = [P[0]] + ([""] + TLC["lines"] if TLC else ["TLC not run"])
    tool_out(d, 80, 580, W - 160, 290, "lake env lean (printed now)   ·   java -jar tla2tools-1.7.4.jar Board.tla", rows, 22)
    if TLC:
        d.text((80, 910), f"TLC distinct {TLC['distinct']} = Lean expanded {expanded} ({STEPS} steps / {OFFERED} messages)",
               font=F(B, 32), fill=GREEN)
        d.text((80, 960), f"Lean reached {STATES} = {expanded} + {STATES - expanded} past the constraint", font=F(B, 32), fill=GREEN)
    img.save(p)


@scene("assume", f"Assume is ASSUME as a value with a name. Without legal only, the turns do not always alternate, since a refusal keeps the turn. "
       f"Under it they do, and the answer names the assumption and the {DROPPED} steps it left out.", chapter="Assume")
def _(p):
    img, d = base("14 · Assume", "ASSUME, as a value with a name", "LeanFM/Session/HandlerCtl.lean and BoardChecks.lean")
    code(d, 80, 240, W - 160, 380, "Assume, and GoServer's legalOnly", BRD["assume"] + [""] + BRD["legalOnly"], 24)
    tool_out(d, 80, 660, W - 160, 230, "lake env lean (printed now)", P[1:], 24)
    img.save(p)


@scene("gaps", "What is not covered: no fairness conditions, so the game inevitably ends is expected false. Refines is three facts, but the Go "
       "engine is only held to it on logs. Explorations and guards are tests, one run, not every run. And PaxosKV's data claims are sorry.", chapter="What is not covered")
def _(p):
    img, d = base("15 · honest limits", "What is not covered", "what this episode does not claim")
    y = bullets(d, 80, 250, ["no WF or SF fairness: liveness over every path, so (inevitably over) is expected false",
                             "Refines is three facts in Lean; the Go engine is not proved to refine it, only held to it on logs",
                             "exploreHandler and #guard are tests (one run, EG); a theorem is every run (AG)",
                             "beyond small boards the move laws are a conjecture no theorem assumes",
                             "PaxosKV's three data claims are sorry",
                             "TLC explores a small model faster than Lean's interpreter"], 30)
    code(d, 80, max(y + 30, 600), W - 160, 430, "BoardChecks.lean: Refines, and the conjecture MoveLawsHold (no theorem assumes it)",
         BRD["refines"] + [""] + BRD["conjecture"], 24)
    img.save(p)


assemble(OUT, WORK)
