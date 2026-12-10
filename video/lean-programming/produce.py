"""Lean as a programming language: LeanFM's server from the TCP socket to an MCP tool, the constructs
it is written in, dependent types where proof code and application code meet (Constructs.lean,
GoServer's board and LeanFM's handler library), CTL for the temporal requirements (PaxosKV), and the
TLA-like parts written in Lean (a handler bound to a message, exploreHandler as TLC, Assume as
ASSUME), with what is not covered. Every line of code is cut verbatim from the source by capture.py,
and every answer and number is the one capture.py saved from a real run. Narration is plain spoken
English; the screen keeps the exact code. Writes lean-programming.mp4.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "lean-programming.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
S, TCP, CNT, LEAN, REQ, CTL, BRD, TLC, MIS = (CAP[k] for k in ("server", "tcp", "counts", "lean", "requirements", "ctl", "board",
                                                               "tlc", "mistakes"))
SRC = LEAN["text"].splitlines()
MSG, IR = {}, {}
for m in LEAN["messages"]:
    if m["text"].startswith("[Compiler.IR]"):
        IR[m["line"]] = m["text"].splitlines()[1:]
    else:
        MSG.setdefault(m["line"], []).append(m["text"])
TY, LAW, LIB = BRD["types"], BRD["laws"], BRD["library"]


def said(texts):
    """What Lean printed for one command, as lines after ⇒."""
    out = []
    for t in texts:
        ls = t.splitlines()
        out += ["  ⇒ " + ls[0]] + ["    " + l for l in ls[1:]]
    return out


def region(name, docs=True):
    """A --@scene region of Constructs.lean, each command followed by what Lean printed for it (the
    compiled code, IR, is shown apart with ir())."""
    i = SRC.index(f"--@scene {name}") + 1
    j = next(k for k in range(i, len(SRC)) if SRC[k] == "--@end")
    out, waiting = [], None
    for k in range(i, j):
        if waiting and not SRC[k][:1].isspace():
            out += said(waiting); waiting = None
        if docs or not SRC[k].lstrip().startswith(("/--", "--")):
            out.append(SRC[k])
        if (k + 1) in MSG:
            waiting = MSG[k + 1]
    if waiting:
        out += said(waiting)
    return out


def ir(defname):
    """The compiled code Lean printed for a definition of Constructs.lean, its boxed wrapper left out."""
    line = next(k + 1 for k, l in enumerate(SRC) if l.startswith(f"def {defname} "))
    body = IR[line]
    cut = next((k for k, l in enumerate(body) if "._boxed" in l), len(body))
    return [l[4:] for l in body[:cut]]


def code(d, x, y, w, h, head, lines, size=24):
    """Source text in the double rule, one colour, with Lean's answers (⇒) in green."""
    d.rectangle([x, y, x + w, y + h], fill=CARD)
    d.rectangle([x, y, x + w, y + h], outline=(128, 128, 128), width=2)
    d.rectangle([x - 5, y - 5, x + w + 5, y + h + 5], outline=(128, 128, 128), width=2)
    d.text((x + 20, y + 14), head, font=F(M, 22), fill=BLUE)
    f = F(M, size); lh = int(size * 1.36); yy = y + 54; cw = d.textlength("M", font=f); room = int((w - 40) / cw) - 2
    green = False
    for line in lines:
        if line.lstrip().startswith("⇒"):
            green = True
        elif not line.startswith("    ") or not green:
            green = False
        fill = GREEN if green else MUTED if line.lstrip().startswith(("--", "/--", "…")) else TEXT
        for k in range(0, max(1, len(line)), room):
            if yy + lh > y + h - 8:
                sys.exit(f"{head}: {len(lines)} lines do not fit at size {size}")
            d.text((x + 20 + (0 if k == 0 else 2 * cw), yy), line[k:k + room], font=f, fill=fill); yy += lh


def errors(d, x, y, w, h, name, size=20):
    """A file meant to fail, and the error Lean gave, in amber."""
    m = MIS[name]
    lines = m["source"] + [""] + [f"line {e['line']}: " + e["text"].splitlines()[0] for e in m["errors"]] + \
        ["  " + l for e in m["errors"] for l in [l for l in e["text"].splitlines()[1:]
                                                  if l.strip() and not l.lstrip().startswith(("-", "Hint"))][:3]]
    d.rectangle([x, y, x + w, y + h], fill=CARD)
    d.rectangle([x, y, x + w, y + h], outline=(128, 128, 128), width=2)
    d.rectangle([x - 5, y - 5, x + w + 5, y + h + 5], outline=(128, 128, 128), width=2)
    d.text((x + 20, y + 14), f"mistakes/{name}: fails to compile", font=F(M, 22), fill=BLUE)
    f = F(M, size); lh = int(size * 1.36); yy = y + 54; room = int((w - 40) / d.textlength("M", font=f)) - 1
    n_src = len(m["source"])
    for k, line in enumerate(lines):
        fill = MUTED if line.startswith("--") else TEXT if k < n_src else AMBER
        for c in range(0, max(1, len(line)), room):
            if yy + lh > y + h - 8:
                return
            d.text((x + 20, yy), line[c:c + room], font=f, fill=fill); yy += lh


def bullets(d, x, y, items, size=32, w=None):
    for it in items:
        d.text((x, y), "·", font=F(B, size), fill=AMBER)
        y = wrap(d, x + 34, y, it, F(R, size), (w or W - 2 * x) - 34, TEXT, 8) + 10
    return y


def split(d, left_head, left, right_head, right, size=22, y=300, h=730):
    """The meeting point: application code on the left, proof code on the right."""
    d.text((80, 244), "application code: it runs", font=F(B, 30), fill=GREEN)
    d.text((W // 2 + 20, 244), "proof code: about the same function", font=F(B, 30), fill=AMBER)
    code(d, 80, y, W // 2 - 120, h, left_head, left, size)
    code(d, W // 2 + 20, y, W // 2 - 100, h, right_head, right, size)


P = BRD["printed"]
EXP = {}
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
RUNS = [l for l in P if l.startswith("centre")]
ROWS = dict((r[0], r[1]) for r in CNT["rows"])


@scene("title", "Lean as a programming language. Lean proves theorems, and it also compiles programs, like LeanFM's server. "
       "We follow one request from a TCP socket to an MCP tool. Then we go deep into dependent types, where proofs and programs meet. "
       "Then CTL for the temporal parts, and TLA plus style checks in Lean. Every answer comes from a real run.")
def _(p):
    img, d = base("an episode", "Lean as a programming language", "a TCP socket, MCP, dependent types, CTL and TLA+-like checks")
    y = 270
    for k, item in enumerate(["The socket, HTTP, and MCP, in LeanFM's own server", "The constructs it uses, run and counted",
                              "Dependent types: types that depend on values", "Proofs inside data, erased at run time",
                              "The meeting point: a function and a theorem about it", "Proved, decided, or tested",
                              "CTL for the temporal parts: PaxosKV", "TLA-like parts in Lean, and what is not covered"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 50
    links(d, max(y + 30, 760)); img.save(p)


# ── the server ──

@scene("socket", "The server file starts with the standard library's async TCP module. "
       "A small pure function makes the address: the local machine only.\n\n"
       "The main function binds and listens. The serve loop accepts a client, starts a task for it, and calls itself. "
       "Lean marks the loop as partial, because it never ends.", chapter="The socket")
def _(p):
    img, d = base("1 · Server.lean", "Bind, listen, accept", "Std.Async.TCP, abbrev, a pure address, a partial def loop")
    code(d, 80, 240, 740, 790, "Server.lean", S["imports"] + [""] + S["abbrevs"] + [""] + S["bindAddr"] + ["", "…  in main"] + S["listen"], 24)
    code(d, 860, 240, W - 940, 790, "Server.lean", S["serveLoop"], 20)
    img.save(p)


@scene("bytes", "The server waits for the next piece of a request and for a timer at the same time, "
       "so a quiet client cannot hold the connection. "
       "A request posted to the MCP path goes to the MCP dispatcher.", chapter="Bytes into a request")
def _(p):
    img, d = base("2 · Server.lean", "Bytes, a timer, and one route", "readRequest and responseForRequest")
    code(d, 80, 240, W - 160, 300, "Server.lean: readRequest", S["recv"], 25)
    code(d, 80, 580, W - 160, 440, "Server.lean: responseForRequest", S["route"], 25)
    img.save(p)


@scene("wire", f"Here is one real exchange, captured for this video. "
       f"A plain socket wrote this request byte for byte, and the server answered with {TCP['bytes']} bytes.",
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


@scene("dispatch", "The MCP file matches on the method name, then on the tool's name. "
       "Most tools go through one pure function, from JSON in to JSON out. "
       "The only changing state is a few caches, created once at start up. Side effects stay at the edges.", chapter="Dispatch")
def _(p):
    img, d = base("4 · LeanFM/MCP.lean", "From a JSON-RPC method to a tool", "match, Except, Json, and pure at the centre")
    code(d, 80, 240, W - 160, 560, "LeanFM/MCP.lean: dispatchJsonCore (lines left out as …)", S["toolsCall"], 21)
    code(d, 80, 840, W - 160, 190, "LeanFM/MCP.lean: the one line every other tool goes through", S["dispatch"], 22)
    img.save(p)




@scene("constructs", "The same constructs, small enough to run, in this episode's own Lean file. Under each command is what Lean printed: "
       "a port that can fail with a message, JSON fields read by type, equal hashes, and a reference keeping two answers.", chapter="The constructs, run")
def _(p):
    img, d = base("5 · video/lean-programming/Constructs.lean", "The constructs, run", "lake env lean: each #eval and what Lean printed")
    code(d, 80, 240, 900, 410, "Except, do, match", region("except"), 16)
    code(d, 80, 690, 900, 340, "IO.Ref", region("ref")[1:], 17)
    code(d, 1020, 240, W - 1100, 790, "Json and hash", region("json"), 19)
    img.save(p)


@scene("counts", f"Across LeanFM's {CNT['files']} Lean files, there are {ROWS['def']} definitions and {ROWS['theorem']} theorems. "
       f"There are {ROWS['#guard']} guard lines. Guard lines are tests that run while Lean compiles. "
       f"Native decide appears {ROWS['native_decide']} times. It runs compiled code to settle a claim, so it trusts the compiler.", chapter="Counted")
def _(p):
    img, d = base("6 · measured", "The constructs, counted", CNT["boundary"])
    rows = [f"{name:<22}{n:>7}" for name, n in CNT["rows"]]
    tool_out(d, 80, 250, 1000, 790, f"{CNT['files']} files, {CNT['lines']} lines", rows, 31, plain=True)
    bullets(d, 1140, 270, ["pure functions at the centre", "IO at the socket and the caches", "Except for errors a client reads",
                           "#guard: a test run at compile time", "theorem: proved for every case",
                           "native_decide: decided by compiled code, trusting the compiler"], 30, 700)
    img.save(p)


# ── dependent types ──

@scene("dt_fin", "Now, dependent types. In Lean, a type can depend on a value. Fin three is the type of numbers below three. "
       "Lean defines it as a number, plus a proof that the number is below the bound.\n\n"
       "Asking for a fourth seat fails at compile time. The Go server's board uses this: a stone belongs to one of k players, "
       "and a move is a point on an n by n board.", chapter="Dependent types: Fin")
def _(p):
    img, d = base("7 · dependent types", "A type that depends on a value", "Fin n: a number and a proof that it is below n")
    code(d, 80, 240, 900, 790, "Constructs.lean", region("fin"), 20)
    code(d, 1020, 240, W - 1100, 790, "projects/GoServer/spec/Board.lean",
         TY["inductive Cell"] + [""] + TY["inductive Move"] + [""] + TY["structure State"], 20)
    img.save(p)


@scene("dt_index", "Reading index two of a vector of three compiles to a plain read, with no comparison. "
       "The proof is erased, shown as a black square in the compiled code. "
       "An array of unknown size must compare first. And index three of a vector of three does not compile at all.", chapter="Safe indexing")
def _(p):
    img, d = base("8 · no bounds check", "The type proved the index; the code does not check", "compiled code Lean printed (IR); ◾ is an erased proof")
    code(d, 80, 240, 880, 300, "Constructs.lean", [l for l in region("index", docs=False) if not l.startswith("set_option")], 20)
    code(d, 80, 570, 880, 460, "IR of third: a plain read", ir("third"), 20)
    code(d, 1000, 240, W - 1080, 470, "IR of thirdOr0: compare, then read", ir("thirdOr0"), 20)
    errors(d, 1000, 740, W - 1080, 290, "index_out_of_range.lean", 18)
    img.save(p)


@scene("dt_port", "A structure can hold a proof as a field. This port holds a number, and a proof that it is at most 65535. "
       "There is one check, where the number arrives, and it produces that proof.\n\n"
       "At run time the proof costs nothing. The compiled code passes a port as just its number. This is erasure.", chapter="A proof as a field")
def _(p):
    img, d = base("9 · a proof in a structure", "A field that is a proof", "checked once at the edge, erased at run time")
    code(d, 80, 240, 1040, 790, "Constructs.lean", [l for l in region("port") if not l.startswith("set_option")], 21)
    code(d, 1160, 240, W - 1240, 400, "IR of Port.next: the number alone", ir("Port.next"), 20)
    bullets(d, 1160, 690, ["the type says: at most 65535", "Port.ofNat? is the only check", "the proof field is erased"], 28, W - 1240)
    img.save(p)


@scene("dt_wire", "The Go server does this with moves from the network. The decoder checks each coordinate once, against the board size. "
       "Each check yields a proof, and the proof goes into the move. "
       "Choosing the next player works the same way, with a lemma about remainders.",
       chapter="From the wire to a proof")
def _(p):
    img, d = base("10 · GoServer", "From JSON to a proof, once", "decode: the only range check a move ever gets")
    code(d, 80, 240, W - 160, 300, "projects/GoServer/spec/Board.lean: decode", TY["def decode"], 23)
    code(d, 80, 580, W - 160, 200, "projects/GoServer/spec/Board.lean: nextPlayer", TY["def nextPlayer"], 23)
    code(d, 80, 820, W - 160, 210, "projects/GoServer/spec/Board.lean: a move", TY["inductive Move"], 23)
    img.save(p)


@scene("dt_depends", "A return type can depend on an argument. Given true, this function returns a number. Given false, a string. "
       "The board's start function does the same: its result type carries the board size and the number of players.", chapter="A return type from an argument")
def _(p):
    img, d = base("11 · dependent functions", "The return type depends on the argument", "(b : Bool) → Field b")
    code(d, 80, 240, 1000, 790, "Constructs.lean", region("depends"), 22)
    code(d, 1120, 240, W - 1200, 400, "Board.lean: start", TY["def start"], 21)
    bullets(d, 1120, 690, ["start n k : State n (k + 1)", "the size and the players are in the type"], 28, W - 1200)
    img.save(p)


@scene("dt_props", "Propositions are types, and proofs are values. A legal move is a proposition. "
       "Because it is decidable, the program can also ask it while it runs: the play action guards on it.\n\n"
       "A theorem is a value whose type is its statement. Applied to a number, it proves something about that number.",
       chapter="Propositions as types")
def _(p):
    img, d = base("12 · propositions as types", "A claim, decided while the program runs", "legal : Prop, with a Decidable instance")
    code(d, 80, 240, W - 160, 420, "projects/GoServer/spec/Board.lean",
         TY["def legal"] + [""] + TY["instance (s : State n k)"] + [""] + TY["def doPlay"], 23)
    meet = region("meet", docs=False)
    code(d, 80, 700, W - 160, 330, "Constructs.lean: a theorem is a value; its type is its statement",
         [l for l in meet[meet.index(next(l for l in meet if l.startswith("theorem"))):]], 23)
    img.save(p)


@scene("dt_meet", "This is the meeting point. On the left, application code: a function that clamps a port number, and it runs. "
       "On the right, a theorem about that same function, for every number at once. "
       "There is no second copy and no model. The proof is about the code that runs.",
       chapter="The meeting point")
def _(p):
    img, d = base("13 · the meeting point", "One function: run it, and prove it", "Constructs.lean")
    meet = region("meet")
    k = meet.index(next(l for l in meet if l.startswith("/-- Proof code")))
    split(d, "Constructs.lean: clampPort", meet[:k], "Constructs.lean: clampPort_le", meet[k:], 23)
    img.save(p)


@scene("dt_meet_lean", "LeanFM's own handler library has the same shape. A handler is ordinary code: try the action, or keep the state and refuse. "
       "Right under it, a theorem lists every way that code can answer, and every handler built from it inherits that fact.", chapter="LeanFM's handler and its theorem")
def _(p):
    img, d = base("14 · the meeting point", "LeanFM's handler, and the theorem under it", "LeanFM/Session/Handler.lean")
    split(d, "Handler.lean: Action and handler", LIB["abbrev Action"] + [""] + LIB["def handler"],
          "Handler.lean: handler_cases", LIB["theorem handler_cases"], 21)
    img.save(p)


@scene("dt_meet_go", "In the Go server, the play move handler answers real requests. Run now, it plays the empty centre and rejects the taken one. "
       "On the right, theorems about that same handler. A played answer is a legal step. A rejected answer changes nothing.", chapter="GoServer's handler and its theorems")
def _(p):
    img, d = base("15 · the meeting point", "GoServer's handler, run, and proved about", "projects/GoServer/spec/Board.lean and BoardChecks.lean")
    left = TY["def onPlayMove"] + [""] + TY["def doPlay"] + ["", "-- run now (lake env lean)"] + ["  ⇒ " + r for r in RUNS]
    right = LAW["def Plays"] + [""] + LAW["theorem played_is_plays"] + [""] + LAW["theorem rejected_keeps_state"][:2] + ["  …"]
    split(d, "Board.lean: the handler", left, "BoardChecks.lean: its laws", right, 19)
    img.save(p)


@scene("dt_decide", "Deciding is not proving. Decide computes one case. A guard line is a test of one run. "
       "Asking decide about every natural number fails, because there are infinitely many cases. "
       "For every case you need a real proof.",
       chapter="Decide versus a proof")
def _(p):
    img, d = base("16 · decide versus a proof", "One case computed, or every case proved", "Constructs.lean, and a file meant to fail")
    code(d, 80, 240, W - 160, 380, "Constructs.lean", region("decide"), 23)
    errors(d, 80, 660, W - 160, 370, "decide_every_n.lean", 22)
    img.save(p)


@scene("dt_laws", "Proved about the Go board, for every size: an occupied point is not a move, a move has exactly one result, "
       "every legal move has a result, and an engine that refuses every move fails the refinement. "
       "The capture laws are tested instead, on every position of small boards, with the cases counted.", chapter="Proved and tested on the board")
def _(p):
    img, d = base("17 · the board's laws", "Proved for every board, tested on small ones", "projects/GoServer/spec/BoardChecks.lean")
    proved = []
    for k in ("theorem occupied_has_no_result", "theorem deterministic", "theorem not_vacuous", "theorem refusing_fails"):
        proved += LAW[k] + [""]
    code(d, 80, 240, W - 160, 560, "theorems: every board size, every player count", proved[:-1], 21)
    code(d, 80, 840, W - 160, 190, "#guard: every case of a small board, counted (cases, failures)", BRD["checkLaws"], 22)
    img.save(p)


@scene("dt_where", "So here is where proving stops. A theorem covers every run: in CTL terms, all paths. A test covers one run: there exists a path. "
       "Beyond small boards, the capture laws are a conjecture. Some requirements are marked sorry. "
       "The point is to say which is which.", chapter="Proved, tested, or stated")
def _(p):
    img, d = base("18 · where proving stops", "Proved, tested, or only stated", "a theorem is AG, every run; a test is EG, one run")
    y = bullets(d, 80, 260, ["theorem: every case, checked by Lean's kernel  (AG)",
                             "#guard and exploreHandler: the cases run, counted  (EG, many times)",
                             "decide: one case computed by the kernel; native_decide: by compiled code",
                             "conjecture: a Prop no theorem assumes (MoveLawsHold)",
                             "sorry: a requirement stated, not yet decided"], 32)
    code(d, 80, max(y + 30, 600), W - 160, 180, "projects/GoServer/spec/BoardChecks.lean: the conjecture", BRD["conjecture"], 23)
    code(d, max(80, 80), max(y + 30, 600) + 220, W - 160, 200, "projects/PaxosKV/spec/PaxosKV.leanfm: entries marked sorry",
         [l.strip() for l in REQ["block"] if "sorry" in l][:3], 23)
    img.save(p)


# ── CTL ──

REQ_SHOWN = [l for l in REQ["block"] if not l.strip().startswith("--")]


@scene("ctl", f"The temporal parts are requirements in CTL, over a protocol. "
       f"In PaxosKV, every write is answered, and three entries allow a crash. Three claims about data are marked sorry. "
       f"The check reads {REQ['summary'].split(': ', 1)[1].split()[0]} entries, and none fails.", chapter="CTL: PaxosKV")
def _(p):
    img, d = base("19 · projects/PaxosKV/spec/PaxosKV.leanfm", "Temporal requirements, in CTL", "the requirements block, comments left out")
    code(d, 80, 240, W - 160, 650, "PaxosKV.leanfm", REQ_SHOWN, 19)
    tool_out(d, 80, 920, W - 160, 125, REQ["command"], [REQ["summary"]], 20)
    img.save(p)


def verdict_rows(k):
    a = CTL[k]
    return [f"formula   {a['formula']}"] + ([f"allowing  {' '.join(a['allowing'])}"] if a["allowing"] else []) + \
        [f"{a['verdict']}   over {a['states']} states" + (f"   {a['report']}" if a.get("report") else ""), "", a["reading"]]


@scene("strong_weak", "Here the trigger, two messages at once, can never happen. "
       "The strong version is disproved: a feature that can never trigger is not a feature. "
       "The weak version is proved: a guarantee about the impossible holds. So features are strong, and guarantees weak.", chapter="Strong and weak implication")
def _(p):
    img, d = base("20 · session_ctl on QuorumWrite", "A feature fails on an impossible trigger", "a guarantee holds on one")
    tool_out(d, 80, 250, W - 160, 300, "session_ctl  (stronglyImplies …)", verdict_rows("strong"), 23)
    tool_out(d, 80, 600, W - 160, 300, "session_ctl  (weaklyImplies …)", verdict_rows("weak"), 23)
    d.text((80, 950), "feature: stronglyImplies or leadsTo    guarantee: weaklyImplies or never", font=F(B, 32), fill=GREEN)
    img.save(p)


@scene("crash", f"A crash is a named assumption. If Kv1 may crash, every write is still answered, proved over {CTL['kv1']['states']} states. "
       f"If Kv0 may crash, it is disproved: a request, a proposal, then Kv0 is down for good. Kv0 is the one that answers.", chapter="Crashes")
def _(p):
    img, d = base("21 · allowing (crashed R)", "Which crash a write survives", "session_ctl on QuorumWrite, with a crash allowed")
    picture(img, os.path.join(DATA, "quorumwrite.png"), (80, 240, W - 80, 640))
    tool_out(d, 80, 680, 860, 350, "session_ctl  allowing (crashed Kv1)", verdict_rows("kv1"), 19)
    tool_out(d, 980, 680, W - 1060, 350, "session_ctl  allowing (crashed Kv0)", verdict_rows("kv0"), 19)
    img.save(p)


# ── TLA-like parts in Lean ──



@scene("tlc_map", "Inside one role, one message is handled at a time, so what is left is a Lean function, bound to its message. "
       "The explorer is Lean's answer to TLC. The Go server's model gives it TLC's four things: start, next, constraint and invariant. "
       "On a small counter, it names the first bad state, or says the search was incomplete.", chapter="TLC's configuration in Lean")
def _(p):
    img, d = base("22 · TLC's configuration", "INIT, NEXT, CONSTRAINT, INVARIANT", "a Model in Lean, Board.cfg in TLA+")
    code(d, 80, 225, W - 160, 165, "projects/GoServer/spec/GoServer.leanfm: the message bound to its Lean function", BRD["binding"], 22)
    code(d, 80, 405, 1200, 215, "projects/GoServer/spec/BoardChecks.lean", BRD["model2"], 21)
    code(d, 1320, 405, W - 1400, 215, "Board.cfg", [l for l in BRD["cfg"] if l.strip()], 20)
    ex = region("explore")
    small = ex[ex.index(next(l for l in ex if l.startswith("def run"))):]
    code(d, 80, 635, W - 160, 410, "the same, small (Constructs.lean): (states, steps, failures, firstFailure, fired, complete)", small, 21)
    img.save(p)


@scene("explore", f"On the two by two board, the explorer reaches {STATES} positions, none invalid, and complete. " + (f"TLC, run now on the "
       f"TLA plus file, finds {TLC['distinct']} distinct states: the positions Lean expanded. That is evidence, not a proof." if TLC else "TLC was not run."),
       chapter="exploreHandler and TLC")
def _(p):
    img, d = base("23 · exploreHandler", "What exploring the handler found", "Lean's explorer, and TLC on Board.tla")
    code(d, 80, 240, W - 160, 300, "projects/GoServer/spec/BoardChecks.lean: the counts, fixed by #guard", BRD["explore2"], 22)
    rows = [P[0]] + ([""] + TLC["lines"] if TLC else ["TLC not run"])
    tool_out(d, 80, 580, W - 160, 290, "lake env lean (printed now)   ·   java -jar tla2tools-1.7.4.jar Board.tla", rows, 22)
    if TLC:
        d.text((80, 910), f"TLC distinct {TLC['distinct']} = Lean expanded {expanded} ({STEPS} steps / {OFFERED} messages)",
               font=F(B, 32), fill=GREEN)
        d.text((80, 960), f"Lean reached {STATES} = {expanded} + {STATES - expanded} past the constraint", font=F(B, 32), fill=GREEN)
    img.save(p)


@scene("assume", f"An assumption is a value with a name. Without the legal moves assumption, the turns do not always alternate. "
       f"With it, they do, and the answer counts the {DROPPED} steps it left out.", chapter="Assume")
def _(p):
    img, d = base("24 · Assume", "ASSUME, as a value with a name", "LeanFM/Session/HandlerCtl.lean and BoardChecks.lean")
    code(d, 80, 240, W - 160, 380, "Assume, and GoServer's legalOnly", BRD["assume"] + [""] + BRD["legalOnly"], 24)
    tool_out(d, 80, 660, W - 160, 230, "lake env lean (printed now)", P[1:4], 24)
    img.save(p)


@scene("gaps", "Finally, what is not covered. There are no fairness conditions, so the game always ending is expected to be false. "
       "The Go engine is held to the refinement on its logs, not proved. And TLC still explores small models faster.", chapter="What is not covered")
def _(p):
    img, d = base("25 · honest limits", "What is not covered", "what this episode does not claim")
    y = bullets(d, 80, 250, ["no WF or SF fairness: liveness over every path, so (inevitably over) is expected false",
                             "Refines is three facts in Lean; the Go engine is not proved to refine it, only held to it on logs",
                             "TLC explores a small model faster than Lean's interpreter"], 30)
    code(d, 80, max(y + 30, 520), W - 160, 470, "BoardChecks.lean: Refines, and the theorem that a refusing engine fails it",
         BRD["refines"] + [""] + LAW["theorem refusing_fails"], 24)
    img.save(p)


assemble(OUT, WORK)
