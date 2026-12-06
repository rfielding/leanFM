"""OpenSpec, checked by LeanFM: structure from the files alone, scenarios decided over a protocol, the
drawings, the requirements judged as a game, LeanFM checking its own openspec/, a fresh project passing
make check, and the measured evidence that checking is linear (clause selfhost.video.openspec). Every
answer, drawing and number is the one capture.py saved from LeanFM's real tools; the narration says
the numbers it read. Narration: local Piper voice. Writes openspec-checked.mp4.
Usage: produce.py [out.mp4]   (ONLY=<scene> renders one scene's picture)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403  (cards, links, scene, assemble)

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "openspec-checked.mp4")

CAP = json.load(open(os.path.join(DATA, "capture.json")))
def text(k): return CAP[k]["text"]
def body(k): return CAP[k]["body"]

shop_lines = text("shop").splitlines()
orders_lines = text("orders").splitlines()
game_lines = text("game").splitlines()
own_lines = text("own").splitlines()
nshop = len([l for l in shop_lines if l.startswith("- ")])
ratio = body("ratio")
orders_ = {o["order"]: o for o in ratio["orders"]}
sp = lambda k: float(orders_[k]["slope"])
pts = ratio["points"]
check_lines = [l for l in CAP["init"]["check"].splitlines() if not l.startswith("python3 ")]

@scene("title", "OpenSpec, checked by LeanFM. Requirements written in OpenSpec's Markdown, decided by temporal logic over a "
       "protocol, and drawn. No model judges anything, and every answer in this video is LeanFM's real one. The source is on "
       "GitHub, at r fielding slash lean F M, and the book is linked below.")
def _(p):
    img, d = base("a walkthrough", "OpenSpec, checked by LeanFM", "deterministic: no model judges anything")
    y = wrap(d, 80, 300, "1. Structure, from the files alone.   2. Scenarios decided over a protocol.   3. The drawings.   "
         "4. Requirements as a game.   5. LeanFM checks its own OpenSpec.   6. A new project, consistent from its first minute.   "
         "7. The evidence that checking is linear.", F(R, 34), W - 160, TEXT, 18)
    links(d, max(y + 40, 760))
    img.save(p)

@scene("structure", f"OpenSpec's own checks are a model reading prose, so they are probable, not certain. openspec check reads "
       f"the same files and decides what they settle. Over a small shop example with problems planted in it, it finds all "
       f"{nshop}: a requirement with no modal word and no scenario, a change that modifies what does not exist, two changes "
       f"colliding, and a task ticked with nothing behind it.")
def _(p):
    img, d = base("1 · structure", "From the files alone", "openspec_check on examples/openspec-shop")
    tool_out(d, 80, 250, W - 160, 760, "tools/call openspec_check", shop_lines)
    img.save(p)

@scene("scenarios", "Given the protocol the scenarios speak of, every scenario is decided. When T, then R, becomes leads to: a "
       "feature, whose trigger must be able to happen. A then that says not, or never, becomes a guarantee, with weak implication. "
       "Here, a receipt for every payment is disproved, with the path that breaks it, and the sold out guarantee holds.")
def _(p):
    img, d = base("2 · scenarios decided", "Over the protocol PlaceOrder", "WHEN `T` … THEN `R`  →  (leadsTo (on T) (on R))")
    tool_out(d, 80, 250, W - 160, 760, "tools/call openspec_check  {dir: openspec-orders, file: PlaceOrder.leanfm}", orders_lines)
    img.save(p)

@scene("cx", "The same answer, drawn. Each scenario is tagged on the protocol's own sequence diagram, when at its trigger and then "
       "at its response, coloured by its verdict, and written in words in the legend. The counterexample to scenario four point one "
       "is boxed and numbered: after a payment the bank may decline, so no receipt follows.")
def _(p):
    img, d = base("3 · drawn", "Scenarios on the protocol", "openspec_diagram, criterion 4.1: its counterexample boxed")
    picture(img, os.path.join(DATA, "cx.png"), (80, 240, W - 80, H - 50))
    img.save(p)

@scene("change", "An open change is decided before it is archived. Its modified receipts scenario is proved. Its refund scenario "
       "names a message the protocol does not have, and the ticked task over it is drawn as a dashed finding.")
def _(p):
    img, d = base("3 · drawn", "An open change, traced", "requirements, their scenarios, and the tasks that cite them")
    picture(img, os.path.join(DATA, "change.png"), (80, 240, W - 80, H - 50))
    img.save(p)

@scene("game", "Name the roles that are the system, and the requirements are judged as a game. The Shop may choose which of its "
       "messages it keeps. Quoting every order is fixable: struck through is the one message the Shop would drop, sold out. A "
       "receipt for every payment is defeated by the environment: the bank may decline whatever the Shop does.")
def _(p):
    img, d = base("4 · a game", "The Shop as the system", "who could fix it, and who defeats it")
    picture(img, os.path.join(DATA, "fix.png"), (80, 240, 1180, H - 50))
    tool_out(d, 1220, 260, W - 1300, 760, "the game", [l.strip() for l in game_lines if "game:" in l or l.startswith("  ") or "cannot be made" in l], 24)
    img.save(p)

@scene("own", "LeanFM eats its own dog food. Its own OpenSpec states this feature over its MCP protocol, and openspec check "
       "decides it. Its one finding is honest: a ticked task rests on a scenario about how the translation works, which tests "
       "show and temporal logic cannot.")
def _(p):
    img, d = base("5 · dog food", "LeanFM checks its own openspec/", "over McpCall: a Call, answered")
    tool_out(d, 80, 250, W - 160, 760, "tools/call openspec_check  {file: LeanFM.leanfm, protocolName: McpCall}", own_lines)
    img.save(p)

@scene("init", "A new project starts consistent. project init writes a script, never runs it, and the script writes a Makefile, "
       "a protocol, a Kiro spec and an OpenSpec spec. The new project's make check decides both, and both pass.")
def _(p):
    img, d = base("6 · a new project", "Consistent from its first minute", "project_init, then make check in the new project")
    made = [l for l in CAP["init"]["made"].splitlines() if l.startswith("wrote")]
    tool_out(d, 80, 250, 760, 760, "bash leanfm-init.sh Fresh", made, 25)
    tool_out(d, 900, 250, W - 980, 760, "make check", check_lines, 24)
    img.save(p)

@scene("linear", f"Finally, the evidence that checking scales. Random formulas, from about {pts[0]['size']} to {pts[-1]['size']} "
       f"distinct subformulas, were checked during this capture, on this machine. Divide each time by a guess at the order. The "
       f"guess that grows too slowly climbs, one that grows too fast falls, and the one that stays flat wins: linear, drifting "
       f"{sp('n'):.2f}, against {sp('n lg n'):.2f} for n log n, and {sp('n^2'):.1f} for n squared.")
def _(p):
    img, d = base("7 · evidence", "Checking is linear in the formula", "the ratio test, measured during this capture")
    picture(img, os.path.join(DATA, "ctl-ratio-scatter.png"), (80, 240, 760, 700))
    picture(img, os.path.join(DATA, "ctl-ratio-test.png"), (800, 240, W - 80, 700))
    rows = [f"{o['order']:>7}   drift {float(o['slope']):6.2f}   {o['reading']}" for o in ratio["orders"]]
    tool_out(d, 80, 740, W - 160, 290, f"leanfm-ctl-ratio: order found {ratio['found']}", rows, 26)
    img.save(p)

@scene("close", "OpenSpec writes the requirements. LeanFM decides them over a protocol, draws them, judges them as a game, and "
       "checks itself the same way, in time linear in what it checks. The source and the book are linked on this card.")
def _(p):
    img, d = base("summary", "OpenSpec, checked by LeanFM")
    wrap(d, 80, 260, "openspec_check: structure, and every scenario decided over the protocol.   openspec_diagram: scenarios on "
         "the protocol, counterexamples boxed, changes traced.   system: conflicts and blame, as a game.   project_init: a new "
         "project consistent from its first minute.   make ctl-ratio: the linear cost, measured.", F(R, 34), W - 160, TEXT, 18)
    links(d, 760)
    img.save(p)

# the chapters the description lists (selfhost.video.channel)
chapter_names.update({"structure": "From the files alone", "scenarios": "Scenarios over the protocol", "cx": "Scenarios on the protocol",
    "change": "An open change, traced", "game": "The Shop as the system", "own": "LeanFM checks its own openspec/",
    "init": "A new project", "linear": "Checking is linear", "close": "Summary"})
assemble(OUT, WORK)
