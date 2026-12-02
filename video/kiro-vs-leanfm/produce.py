"""Vibecoding to Kiro, and to LeanFM: the same shop both ways, with CTL slipped underneath Kiro (clause
selfhost.video.kiro-vs-leanfm). Every answer, drawing and line of output is the one capture.py saved from
the real tools and commands. Writes kiro-vs-leanfm.mp4 and its YouTube metadata.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "kiro-vs-leanfm.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
SHOP = CAP["shop"]["body"]
CRIT = {c["id"]: c for c in SHOP["specs"][0]["criteria"]}
def shot(k): return os.path.join(DATA, f"{k}.png")

def panel(d, x, y, w, h, head, colour=EDGE):
    d.rounded_rectangle([x, y, x + w, y + h], radius=14, fill=CARD, outline=colour, width=3)
    d.text((x + 22, y + 16), head, font=F(B, 28), fill=colour)

def side_by_side(p, tag, title, sub, cid, drawing):
    """Three panels: Kiro's sentence, the formula under it, and the protocol with the criterion drawn on it."""
    c = CRIT[cid]
    img, d = base(tag, title, sub)
    verdict = c["verdict"]
    colour = GREEN if verdict == "proved" else AMBER
    panel(d, 80, 250, 520, 330, f"Kiro: criterion {cid}", BLUE)
    wrap(d, 104, 310, c["text"].replace("`", ""), F(R, 30), 470, TEXT, 10)
    panel(d, 80, 610, 520, 400, "LeanFM: the formula under it", colour)
    y = wrap(d, 104, 670, c["formula"] or "no formula", F(M, 27), 470, colour, 10)
    y = wrap(d, 104, y + 20, f"{verdict}: {c['report']}", F(R, 26), 470, TEXT, 8)
    if drawing:
        picture(img, shot(drawing), (640, 250, W - 80, H - 50))
    img.save(p)

@scene("title", "Vibecoding to Kiro, and vibecoding to LeanFM. The same shop, prompted both ways.\n\n"
       "Kiro writes acceptance criteria in a careful English. LeanFM slips C T L underneath them: each criterion becomes a "
       "formula, decided over a protocol, and drawn on its diagram. Every answer here is the real one. The source is on "
       "GitHub, and the book is linked below.")
def _(p):
    img, d = base("a side-by-side", "Vibecoding to Kiro, and to LeanFM", "the same shop, with CTL slipped underneath Kiro")
    y = 280
    for k, item in enumerate(["A LeanFM checkout, and its MCP server", "The agent pointed at it", "A new project",
                              "The same feature, both ways", "A criterion that holds", "A criterion that fails, and why",
                              "A guarantee, and a criterion that names nothing", "What each one catches", "Kiro, EARS, Spectra, TLA+ and LeanFM"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 48
    links(d, max(y + 30, 760)); img.save(p)

S = CAP["server"]
@scene("checkout", f"Start from a LeanFM checkout. Set it up, build it, and run make serve.\n\n"
       f"The server says where it listens, answers its health check, and lists {S['tools']} tools over M C P.",
       chapter="A LeanFM checkout")
def _(p):
    img, d = base("1 · the checkout", "Clone, build, serve", "leanfm-server's own startup line, health answer and tool count")
    tool_out(d, 80, 250, W - 160, 700, "a terminal, in the checkout", [
        "$ git clone https://github.com/rfielding/leanFM && cd leanFM", "$ ./setup.sh && make build", "$ make serve",
        S["listening"], "", "$ curl http://127.0.0.1:8080/health", S["health"], "",
        f"tools/list over http://127.0.0.1:8080/mcp: {S['tools']} tools"], plain=True)
    img.save(p)

@scene("mcp", "Point the agent at it. A project's M C P configuration names the server, and the agent finds its tools there.\n\n"
       "Claude Code reads this file. Kiro reads its own copy, which project init writes into the new project.",
       chapter="The agent pointed at it")
def _(p):
    img, d = base("2 · the agent", "Point the agent at LeanFM", ".mcp.json in the checkout")
    tool_out(d, 80, 250, W - 160, 640, ".mcp.json", CAP["mcpjson"].splitlines(), plain=True)
    img.save(p)

INIT = CAP["init"]
made = [hide_root(l) for l in INIT["made"].splitlines() if l.startswith("wrote")][:9]
check = [hide_root(l) for l in INIT["check"].splitlines() if l.strip() and not l.startswith(("python3 ", "make[", "lake "))][-5:]
@scene("init", "Start a project. project init writes a project root with its own spec, steering for Kiro, and an M C P "
       "configuration.\n\nThe new project's make check passes before a line of code is written.",
       chapter="A new project")
def _(p):
    img, d = base("3 · a new project", "project_init, for Kiro", "the files it writes, and the new project's make check")
    tool_out(d, 80, 250, W - 160, 380, "project_init {name: Fresh, agents: [kiro]}", made, plain=True)
    tool_out(d, 80, 670, W - 160, 340, "make check, in the new project", check)
    img.save(p)

kiro_lines = [l for l in CAP["kiro"].splitlines() if l[:2].strip() and l[0].isdigit()]
proto_lines = [l for l in CAP["protocol"].splitlines() if l.strip() and not l.strip().startswith("--")][:22]
@scene("both", "The same feature, both ways. Vibecode to Kiro, and it writes requirements in EARS: when this happens, the "
       "system shall do that. Each one is a sentence.\n\n"
       "Vibecode to LeanFM, and the agent writes the protocol between the client, the shop and the bank. The same "
       "sentences are now claims about it.", chapter="The same feature, both ways")
def _(p):
    img, d = base("4 · both ways", "The same shop, both ways", "left: what Kiro writes · right: what LeanFM checks it against")
    tool_out(d, 80, 250, 860, 760, "Kiro: .kiro/specs/checkout/requirements.md", [l.replace("`", "") for l in kiro_lines], size=24, plain=True)
    tool_out(d, 980, 250, W - 1060, 760, "LeanFM: examples/sessions/PlaceOrder.leanfm", proto_lines, size=22, plain=True)
    img.save(p)

@scene("holds", "A criterion that holds. When the client pays, the system shall charge the bank.\n\n"
       "Underneath, it is leads to: pay can happen, and on every path a charge follows. LeanFM proves it over the protocol, "
       "and the diagram tags it where it starts and where it is answered.", chapter="A criterion that holds")
def _(p):
    side_by_side(p, "5 · it holds", "When the client pays, charge the bank", "a feature: leads to, proved", "1.2", "holds")

@scene("fails", "A criterion that fails. When the client pays, the system shall send a receipt.\n\n"
       "Kiro accepts the sentence. Underneath, leads to is disproved, and LeanFM boxes the run that breaks it, one message at "
       "a time: the bank declines, the client gets payment declined, and no receipt ever follows.",
       chapter="A criterion that fails")
def _(p):
    side_by_side(p, "6 · it fails", "When the client pays, send a receipt", "disproved: the bank may decline", "2.1", "fails")

@scene("guarantee", "An if criterion is a guarantee, so it is weak implication: a trigger that never happens is fine.\n\n"
       "Here, if the shop says sold out, the system shall charge the bank. That is backwards, and LeanFM finds the run where "
       "sold out is never followed by a charge.", chapter="A guarantee")
def _(p):
    side_by_side(p, "7 · a guarantee", "If sold out, charge the bank", "an IF guarantee: weak implication, disproved", "3.1", "guarantee")

@scene("nothing", "And a criterion that names nothing. If the client asks for a refund, the system shall send a receipt.\n\n"
       "The protocol has no refund. Kiro would write tasks for it anyway. LeanFM says the trigger names no message of the "
       "protocol, so there is nothing to check until the protocol has one.", chapter="A criterion that names nothing")
def _(p):
    side_by_side(p, "7 · names nothing", "If a refund is asked for, send a receipt", "no formula: Refund is no message of PlaceOrder", "3.2", None)

tasks = [l for l in CAP["kiro"].splitlines()]  # requirements, for the left; tasks come from the findings
@scene("catches", f"What each one catches. Vibecoding to Kiro leaves you five criteria and the tasks the agent ticked off, "
       f"all of it text.\n\nVibecoding to LeanFM gives back {len(SHOP['findings'])} findings, each with the run that "
       f"proves it: criteria that fail, a message the protocol does not have, and tasks ticked over criteria that do not hold.",
       chapter="What each one catches")
def _(p):
    img, d = base("8 · what each catches", "Text, or checked claims", "left: Kiro's criteria as written · right: kiro_check's findings")
    tool_out(d, 80, 250, 760, 760, "Kiro: 5 criteria, as text", [l.replace("`", "") for l in kiro_lines], size=24, plain=True)
    tool_out(d, 880, 250, W - 960, 760, f"LeanFM: {len(SHOP['findings'])} findings", ["- " + f.split(": ", 1)[-1] for f in SHOP["findings"]], size=22)
    img.save(p)

ROWS = [("EARS", "requirement sentences in a template", "nothing: it is a way to write", "readable requirements"),
        ("Kiro", "prompts; it writes EARS, a design, tasks, code", "the agent's own reading", "spec files and code"),
        ("Spectra", "assumptions and guarantees, GR(1)", "realizability, by synthesis", "a controller, or unrealizable"),
        ("TLA+", "a state machine in TLA+, properties", "TLC explores its states", "counterexample traces"),
        ("LeanFM", "a protocol between roles; Kiro's EARS too", "CTL over the protocol, logs, the game", "verdicts, runs, diagrams")]
@scene("table", "Where each one sits. EARS is a way to write requirements. Kiro writes them, and code, from prompts. "
       "Spectra asks whether any controller can meet assumptions and guarantees. T L A plus checks a state machine you write "
       "in its own mathematics.\n\nLeanFM takes a protocol between roles, and requirements, Kiro's included, and checks them "
       "with C T L, on the protocol and on the running system's logs, and draws every answer.",
       chapter="Kiro, EARS, Spectra, TLA+ and LeanFM")
def _(p):
    img, d = base("9 · where each sits", "Kiro, EARS, Spectra, TLA+ and LeanFM", "what you write · what is checked · what you get back")
    xs = [80, 330, 900, 1430]
    for x, h in zip(xs, ["", "you write", "it checks", "you get back"]):
        d.text((x, 250), h, font=F(B, 30), fill=AMBER)
    y = 310
    for name, a, b, c in ROWS:
        d.rounded_rectangle([70, y - 12, W - 70, y + 118], radius=12, fill=CARD, outline=GREEN if name == "LeanFM" else EDGE, width=2)
        d.text((xs[0] + 10, y + 30), name, font=F(B, 34), fill=GREEN if name == "LeanFM" else TEXT)
        for x, t, wd in zip(xs[1:], [a, b, c], [540, 500, 410]):
            wrap(d, x, y + 14, t, F(R, 28), wd, TEXT, 6)
        y += 145
    img.save(p)

@scene("close", "Kiro's sentences, with C T L underneath: a claim you can see, and a run that breaks it when it is wrong.\n\n"
       "Start from the checkout, point your agent at the server, and argue with it in diagrams.", chapter="Closing")
def _(p):
    img, d = base("closing", "CTL underneath Kiro", "a claim you can see, and the run that breaks it")
    wrap(d, 80, 300, "Start from the checkout, point the agent at LeanFM's MCP server, write the protocol, and let every "
         "criterion come back as a verdict, a run and a diagram.", F(R, 36), W - 160, TEXT, 16)
    links(d, 760); img.save(p)

assemble(OUT, WORK)
