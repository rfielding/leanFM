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
LIMITING = CAP["capacity"].split(" limited by ")[-1].strip()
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
    for k, item in enumerate(["The protocol view", "A click on a line, and the keyboard", "A question, not a guess",
                              "A run under service times, and its deadlines", "Go back to diagram N"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 48
    links(d, max(y + 30, 760)); img.save(p)

@scene("whole", f"The protocol view puts the protocol's text on the left and LeanFM's sequence diagram on the right. "
       f"This is LeanFM's own protocol: the agent, the host, the view, the M C P server and the disk.\n\n"
       f"The drawing has a number, diagram {num('whole')}. It is above the drawing, and in the text the agent reads.",
       chapter="The protocol view")
def _(p):
    screen(p, "1 · the view", "Text on the left, the drawing on the right", f"{CAP['whole']}: LeanFM's own protocol, whole", "whole")

@scene("choice", f"Click a line, and the smallest part that holds it is selected. A click on this choice line selects the "
       f"view's choice, deep inside the protocol: page through a project, load a protocol, or close.\n\n"
       f"Only that choice is drawn, with only the roles it uses, and its lines are highlighted. The breadcrumb names the "
       f"path down to it. This is diagram {num('choice')}. The small circles in the margin mark messages no requirement "
       f"names yet: possible, but not yet said to be handled.", chapter="A click on a line")
def _(p):
    screen(p, "2 · a choice", "A click on its line", f"{CAP['choice']}: the view's choice in Browse", "choice")

@scene("branch", f"The keyboard moves through the structure: right goes into a part, down to the next one, left back "
       f"out. Right, into the first branch, then down to the second: the view loads a protocol, and the server reads the "
       f"file and the log from the disk. Diagram {num('branch')}.\n\n"
       f"The path of labels down to a part, not its position, is how its number finds it again after the text is edited.",
       chapter="Moving with the keyboard")
def _(p):
    screen(p, "3 · a branch", "Right, then down", f"{CAP['branch']}: the view loads a protocol", "branch")

@scene("question", f"The small circles are where the argument starts. Click one: the view closes its browsing. No "
       f"requirement says what follows it, and the view says so, as a question to put to the person: what must follow "
       f"Close? Diagram {num('unhandled')}.\n\nThe agent asks, and does not guess an answer.", chapter="A question, not a guess")
def _(p):
    img, d = base("4 · a question", "What must follow Close?", f"{CAP['unhandled']}: a message no requirement names")
    picture(img, shot("unhandled"), (80, 240, W - 80, H - 150))
    wrap(d, 100, H - 120, CAP["question"], F(R, 30), W - 200, AMBER, 8)
    img.save(p)

@scene("run", f"Switch from possible to simulated, with service times measured from LeanFM's own log, at {CAP['rate']} "
       f"sessions a second. The view runs a hundred conversations through queues.\n\n"
       f"It says the capacity and the role that limits it, here the {LIMITING}. It draws the load curve: the same sessions at 20 "
       f"to 120 percent of the capacity, where latency climbs past the knee. And it draws the run's timeline: a row per role, a "
       f"bar for each message it serves.\n\nEvery message that names a cause is an eventually, and every "
       f"eventually gets a deadline. Here none is declared, so each is proposed from the run itself, and a run is never late "
       f"by its own measure. Declare an obligation, or check the running system's log, and the occurrences past it are "
       f"listed in red.", chapter="A run, and its deadlines")
def _(p):
    screen(p, "5 · simulated", f"Measured service times, {CAP['rate']} sessions a second", "capacity, the load curve, and every eventually's proposed deadline", "run")

LIST = [l for l in CAP["list"]["text"].splitlines() if l.strip()][:9]
LOOK = CAP["lookup"]["text"].splitlines()[0]
@scene("back", f"Now the argument. You say: go back to diagram {num('choice')}, the view needs a way to cancel a load.\n\n"
       f"The diagram tool lists every diagram so far, and looks one up: its file, its path, its lines then and now, and "
       f"whether the text changed since. The agent edits exactly those lines, checks, and draws it again.",
       chapter="Go back to diagram N")
def _(p):
    img, d = base("6 · the argument", f"Go back to diagram {num('choice')}", "the diagram tool's own answers")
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
