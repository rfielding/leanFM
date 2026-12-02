"""Arguing in Diagrams: the protocol view, its numbered diagrams, a simulated run and the diagram tool
(clause selfhost.video.arguing). Every screen, number and answer is the one capture.py saved from the real
view and tool. Writes arguing.mp4 and its YouTube metadata.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "arguing.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
def shot(k): return os.path.join(DATA, f"{k}.png")
def num(k): return CAP[k].split()[-1]
def crumbs(k): return " > ".join(p.strip() for p in CAP[k + "Crumbs"].split("›") if p.strip())

def screen(p, tag, title, sub, k):
    img, d = base(tag, title, sub)
    picture(img, shot(k), (80, 240, W - 80, H - 40))
    img.save(p)

@scene("title", "Arguing in diagrams. A specification is settled in an argument: the agent proposes a protocol, you point "
       "at a part of it and say what is wrong, and the agent changes it.\n\n"
       "Pointing needs pictures, and the pictures need names you can say back. Every screen here is LeanFM's real view. "
       "The source is on GitHub, and the book is linked below.")
def _(p):
    img, d = base("an episode", "Arguing in Diagrams", "numbered pictures of a protocol, and its runs")
    y = 280
    for k, item in enumerate(["The protocol view", "Moving through it with the keyboard", "A choice, and one branch",
                              "A run under service times, and its deadlines", "Go back to diagram N"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 48
    links(d, max(y + 30, 760)); img.save(p)

@scene("whole", f"The protocol view puts the protocol's text on the left and LeanFM's sequence diagram on the right. "
       f"This is a ride: a rider, a platform and drivers.\n\n"
       f"The drawing has a number, diagram {num('whole')}. It is above the drawing, and in the text the agent reads.",
       chapter="The protocol view")
def _(p):
    screen(p, "1 · the view", "Text on the left, the drawing on the right", f"{CAP['whole']}: the ride, whole", "whole")

@scene("choice", f"The keyboard moves through the protocol's structure. Right goes into a part, down to the next one, left "
       f"back out.\n\nInto the loop, down to the driver's choice. Only that choice is drawn, with only the roles it uses, "
       f"and its lines are highlighted. This is diagram {num('choice')}.", chapter="Moving with the keyboard")
def _(p):
    screen(p, "2 · a choice", "Right, down, right, down", f"{CAP['choice']}: {crumbs('choice')}", "choice")

@scene("branch", f"Right again, into the choice's first branch: the driver accepts. Diagram {num('branch')}.\n\n"
       f"The breadcrumb names the path down to it. That path, not a position, is how the number finds its part again "
       f"after the text is edited.", chapter="One branch")
def _(p):
    screen(p, "3 · a branch", "Into the first branch", f"{CAP['branch']}: {crumbs('branch')}", "branch")

@scene("run", "Switch from possible to simulated, and give each message a service time. The view runs a hundred "
       "conversations through queues.\n\n"
       "It says the capacity and the role that limits it, and draws the run's timeline: a row per role, a bar for each "
       "message it serves. Every message that names a cause is an eventually, and every "
       "eventually gets a deadline. Here none is declared, so each is proposed from the run itself, and a run is never late "
       "by its own measure. Declare an obligation, or check the running system's log, and the occurrences past it are "
       "listed in red.", chapter="A run, and its deadlines")
def _(p):
    screen(p, "4 · simulated", "A run under service times", "capacity, utilization, and every eventually's proposed deadline", "run")

LIST = [l for l in CAP["list"]["text"].splitlines() if l.strip()][:9]
LOOK = CAP["lookup"]["text"].splitlines()[0]
@scene("back", f"Now the argument. You say: go back to diagram {num('choice')}, the driver needs a way to time out.\n\n"
       f"The diagram tool lists every diagram so far, and looks one up: its file, its path, its lines then and now, and "
       f"whether the text changed since. The agent edits exactly those lines, checks, and draws it again.",
       chapter="Go back to diagram N")
def _(p):
    img, d = base("5 · the argument", f"Go back to diagram {num('choice')}", "the diagram tool's own answers")
    tool_out(d, 80, 240, W - 160, 470, "diagram {}", [hide_root(l) for l in LIST], size=24)
    tool_out(d, 80, 740, W - 160, 290, f"diagram {{n: {num('choice')}}}", [hide_root(LOOK)], size=24)
    img.save(p)

@scene("close", "A protocol you can point at, numbers you can say back, and runs with deadlines beside them.\n\n"
       "Start from the checkout, point your agent at LeanFM, and argue with it in diagrams.", chapter="Closing")
def _(p):
    img, d = base("closing", "Argue in diagrams", "point, say the number, and let the agent change exactly that")
    wrap(d, 80, 300, "Open a protocol with protocol_view or /leanfm view, move with the keyboard, and say the number of the "
         "drawing you mean.", F(R, 36), W - 160, TEXT, 16)
    links(d, 760); img.save(p)

assemble(OUT, WORK)
