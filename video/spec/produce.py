"""A spec video of one protocol file, from capture.py's capture only (clause selfhost.video.spec): the
protocol whole, its blocks, its requirements with their verdicts, the messages no requirement names
with their questions, and a simulated run. Written beside its capture, under the project's root.
Usage: produce.py FILE [PROJECT]   (ONLY=<scene>)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403
from capture import out_dir  # noqa: E402

FILE = sys.argv[1]
PROJECT = sys.argv[2] if len(sys.argv) > 2 else "LeanFM"
D = out_dir(FILE, PROJECT)
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
CAP = json.load(open(os.path.join(DATA, "capture.json")))
NAME = CAP["name"]
OUT = os.path.join(D, f"{NAME}.mp4")
def shot(k): return os.path.join(DATA, f"{k}.png")
def num(d): return d["diagram"].split()[-1]
def spoken(s): return s.replace("->", "to").replace(">", ",")

def screen(p, tag, title, sub, k):
    img, d = base(tag, title, sub)
    picture(img, shot(k), (80, 240, W - 80, H - 40))
    img.save(p)

REQS = CAP["requirements"]
met = [r for r in REQS if r["met"]]; failing = [r for r in REQS if r["failing"]]; sorry = [r for r in REQS if r["kind"] == "sorry"]
QS = CAP["unhandled"].get("questions", [])
BLOCKS = CAP["blocks"]

@scene("title", f"A spec video of {NAME}, made from its specification before any code is written. It is a prompt: "
       f"what the code must do, drawn and checked.\n\nThe protocol, its parts, its requirements and their verdicts, the "
       f"messages nothing yet says are handled, and a simulated run.")
def _(p):
    img, d = base("a spec video", NAME, f"{CAP['file']} · project {PROJECT}")
    y = 280
    for k, item in enumerate(["The protocol whole", f"Its {len(BLOCKS)} blocks", f"{len(REQS)} requirements, decided",
                              f"{len(QS)} messages no requirement names", "A simulated run"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 48
    links(d, max(y + 30, 760)); img.save(p)

@scene("whole", f"{NAME} whole: its text on the left, LeanFM's drawing on the right. This is diagram {num(CAP['whole'])}.",
       chapter="The protocol whole")
def _(p):
    screen(p, "the protocol", NAME, f"{CAP['whole']['diagram']}: the whole protocol", "whole")

for k, b in enumerate(BLOCKS):
    def draw(p, k=k, b=b):
        screen(p, f"block {k + 1} of {len(BLOCKS)}", b["label"], f"{b['diagram']}: {b['crumbs']}", f"block{k}")
    # the drawing's own reading: "loop Ask: 31 messages across 5 lifelines (lines 74 to 127)"
    said = spoken(b.get("reading") or f"{b['label']}, lines {b['first']} to {b['last']}").replace("(", "").replace(")", "")
    scenes.append((f"block{k}", f"{said}. Diagram {num(b)}.", draw))
    if k == 0: chapter_names[f"block{k}"] = "Its blocks"

@scene("requirements", (f"{len(REQS)} requirements of the file, decided by LeanFM: {len(met)} met, {len(failing)} failing, "
       f"and {len(sorry)} still sorry, Lean's word for not shown yet.") if REQS else
       f"The file has no requirements yet. Until it does, nothing says what {NAME} must do beyond what it allows.", chapter="Its requirements")
def _(p):
    img, d = base("requirements", f"{len(met)} met · {len(failing)} failing · {len(sorry)} sorry", "as LeanFM decides them")
    say = lambda r: ("met     " if r["met"] else "FAILING " if r["failing"] else "sorry   ") + (f"{r['short']}: " if r.get("short") else "") + (r["id"] or "")
    lines = [say(r) for r in REQS]
    # too many to read on one screen: the met ones as a count, every failing and sorry one in full
    if len(lines) > 36:
        lines = [f"met     {len(met)} requirements"] + [say(r) for r in REQS if not r["met"]]
    # every entry shown: the text shrinks with the list, never cut
    size = 22 if len(lines) <= 16 else 18 if len(lines) <= 24 else 15
    tool_out(d, 80, 240, W - 160, H - 270, f"project_view requirements of {CAP['file']}", lines, size=size)
    img.save(p)

@scene("gaps", (f"{len(QS)} messages the protocol allows that no requirement names. Each is a question to put to the person "
       f"before the code is written: what must follow it?") if QS else
       ("Every message of the protocol is named by a requirement." if REQS else
        "With no requirements, every message the protocol allows is still a question: what must follow it?"),
       chapter="What nothing says is handled")
def _(p):
    img, d = base("gaps", f"{len(QS)} messages no requirement names" if REQS else "No requirements yet", "each a question, not a guess")
    tool_out(d, 80, 240, W - 160, H - 300, "protocol_view unhandled", [f"line {q.get('line')}: {q['question']}" for q in QS]
             or (["none: every message is named"] if REQS else ["no requirement speaks of this protocol yet"]), size=22)
    img.save(p)

CAPACITY = CAP["capacity"].replace("capacity: ", "")
@scene("run", f"A simulated run of a hundred sessions" + (f", with the expected service times {CAP['service'].replace(',', ', ').replace(':', ' ')}" if CAP.get("service") else "") + f". Capacity: {spoken(CAPACITY)}. "
       + ("Give the messages service times, or measure them from a running system, and the timeline shows where the time goes."
          if "nothing takes time" in CAPACITY else "The load curve shows where latency climbs as the offered rate nears the capacity.")
       + (f" And the money: {spoken(CAP['money'])}." if CAP.get("money") else ""), chapter="A simulated run")
def _(p):
    screen(p, "simulated", "A hundred sessions", CAP["capacity"], "run")

@scene("close", f"That is {NAME} before its code: the parts to build, the claims they must meet, and the questions still open. "
       "Hand it to the agent as the prompt.", chapter="Closing")
def _(p):
    img, d = base("closing", "The specification, as a prompt", f"{NAME}: parts, claims, open questions")
    wrap(d, 80, 300, f"make spec-video FILE={CAP['file']}" + (f" PROJECT={PROJECT}" if PROJECT != "LeanFM" else ""), F(M, 34), W - 160, TEXT, 16)
    links(d, 760); img.save(p)

assemble(OUT, WORK)
