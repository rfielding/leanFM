"""Kiro, checked by LeanFM, and requirements as a game: EARS criteria translated by their pattern and
decided over a protocol, the drawings, the game with the Shop as the system and its drawings, LeanFM's
own Kiro spec as a game, what project_init sets up for Kiro, and the measured evidence that checking is
linear (clause selfhost.video.kiro). Every answer, drawing and number is the one capture.py saved from
LeanFM's real tools. Writes kiro-and-the-game.mp4. Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "kiro-and-the-game.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
def lines(k): return hide_root(CAP[k]["text"]).splitlines()
def shot(k): return os.path.join(DATA, f"{k}.png")

shop = lines("shop"); game = lines("game"); own = lines("owngame")
init = CAP["init"]; files = init["files"]
made = [l for l in init["made"].splitlines() if l.startswith("wrote")]
check = [hide_root(l) for l in init["check"].splitlines() if not l.startswith("python3 ")]
nfind = len([l for l in shop if l.startswith("- ")])

@scene("title", "Kiro, checked by LeanFM, and requirements as a game. Kiro writes acceptance criteria in a constrained English. "
       "LeanFM translates each one by its pattern alone, decides it over a protocol, draws it, and asks whether the system could "
       "satisfy them at all. Every answer here is LeanFM's real one. The source is on GitHub, at r fielding slash lean F M, and "
       "the book is linked below.")
def _(p):
    img, d = base("a walkthrough", "Kiro, checked by LeanFM", "and requirements as a game")
    # the contents, one item to a line
    y = 280
    for k, item in enumerate(["EARS criteria translated by their pattern", "Decided over a protocol, and drawn",
                              "Requirements, criteria and tasks", "The game: who could fix it, who defeats it", "The game, drawn",
                              "LeanFM's own spec", "Kiro set up in a new project", "The evidence that checking is linear"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 48
    links(d, max(y + 40, 760)); img.save(p)

@scene("ears", f"A WHEN criterion is a feature, so it becomes leads to: strong implication, its trigger must be able to happen. "
       f"An IF criterion is a guarantee, so it becomes weak implication: a trigger that never happens is fine. Messages are named "
       f"in backquotes, and nothing else is translated. Over a shop example with failures planted in it, kiro check reports "
       f"{nfind} findings, each disproved criterion with the path that breaks it.")
def _(p):
    img, d = base("1 · EARS, translated", "WHEN is a feature, IF is a guarantee", "WHEN `T` … SHALL `R`  →  (leadsTo (on T) (on R))")
    tool_out(d, 80, 250, W - 160, 760, "tools/call kiro_check  {dir: kiro-shop, file: PlaceOrder.leanfm}", shop)
    img.save(p)

@scene("criteria", "The same answer, drawn on the protocol's own sequence diagram. Each criterion is tagged at its trigger and at "
       "its response, coloured by its verdict, and the legend writes every verdict and formula in words.")
def _(p):
    img, d = base("2 · drawn", "Criteria on the protocol", "kiro_diagram")
    picture(img, shot("criteria"), (80, 240, W - 80, H - 50)); img.save(p)

@scene("cx", "Named with a disproved criterion, the drawing boxes the counterexample, one message at a time, in order. A receipt "
       "for every payment fails because the bank may decline.")
def _(p):
    img, d = base("2 · drawn", "A counterexample, boxed", "criterion 2.1: after a payment, the bank may decline")
    picture(img, shot("cx"), (80, 240, W - 80, H - 50)); img.save(p)

@scene("trace", "Requirements hold their criteria, written inside them. Tasks are separate: each cites the criteria it answers. "
       "A ticked task over a criterion that is not proved is a dashed finding, and a criterion a task cites that does not exist "
       "is a dashed box.")
def _(p):
    img, d = base("3 · nesting and citing", "Requirements, criteria and tasks", "criteria inside their requirement; tasks cite criteria")
    picture(img, shot("trace"), (80, 240, W - 80, H - 50)); img.save(p)

@scene("game", "Name the roles that are the system, and the criteria become a game. The Shop chooses which of its messages it keeps; "
       "the client and the bank keep all of theirs. Each choice is checked by the same linear checker. Here, quote every order and "
       "answer every order as sold out could each be met alone, but a receipt for every payment is defeated by the bank, and a "
       "conflict appears that nobody planted: always sold out makes payment impossible.")
def _(p):
    img, d = base("4 · a game", "The Shop as the system", "cores: the smallest sets no choice of the Shop satisfies")
    tool_out(d, 80, 250, W - 160, 760, "tools/call kiro_check  {dir: kiro-game, system: [Shop]}", game, 25)
    img.save(p)

@scene("fix", "Drawn, a criterion's fix is struck through beside its counterexample. To quote every order alone, the Shop would "
       "never send sold out.")
def _(p):
    img, d = base("5 · the game, drawn", "The failure and its fix, in one picture", "struck through: what the Shop would drop")
    picture(img, shot("fix"), (80, 240, W - 80, H - 50)); img.save(p)

@scene("gtrace", "The trace badges each conflict's criteria with their core, and the criterion the environment defeats with that "
       "word. Every badge is written out in the legend too.")
def _(p):
    img, d = base("5 · the game, drawn", "Cores and blame, badged", "core 1: always sold out makes payment impossible")
    picture(img, shot("gtrace"), (80, 240, W - 80, H - 50)); img.save(p)

@scene("own", "LeanFM eats its own dog food. Its own Kiro spec states kiro check's behavior over its MCP protocol. Judged as a game "
       "with the server as the system, it is won by dropping nothing. Its one finding is honest: a ticked task rests on a "
       "criterion about how the translation works, which tests show and temporal logic cannot.")
def _(p):
    img, d = base("6 · dog food", "LeanFM's own Kiro spec, as a game", "over McpCall, with the Server as the system")
    tool_out(d, 80, 250, W - 160, 760, "tools/call kiro_check  {file: LeanFM.leanfm, protocolName: McpCall, system: [Server]}", own)
    img.save(p)

@scene("setup", "For Kiro, project init writes the MCP configuration that starts LeanFM for the project, and steering that tells "
       "Kiro's agent to name messages in backquotes and never tick a task kiro check has not proved. The new project's make check "
       "passes from its first minute.")
def _(p):
    img, d = base("7 · Kiro, set up", "A new project, for Kiro", "project_init writes .kiro/settings/mcp.json and .kiro/steering")
    steer = files.get(".kiro/steering/leanfm.md", "").splitlines()
    tool_out(d, 80, 250, 860, 760, ".kiro/steering/leanfm.md (written by project_init)", steer, 16, plain=True)
    tool_out(d, 990, 250, W - 1070, 360, ".kiro/settings/mcp.json", hide_root(files.get(".kiro/settings/mcp.json", "")).splitlines(), 19, plain=True)
    tool_out(d, 990, 650, W - 1070, 360, "make check", check, 18)
    img.save(p)

@scene("linear", linear_words(CAP["ratio"]["body"]))
def _(p): linear_card(p, DATA, CAP["ratio"]["body"])

@scene("close", "Kiro writes the criteria. LeanFM translates them by their pattern, decides them over a protocol, draws them, and "
       "judges them as a game, naming what conflicts and who is to blame, in time linear in what it checks. The source and the "
       "book are linked on this card.")
def _(p):
    img, d = base("summary", "Kiro, checked by LeanFM")
    wrap(d, 80, 260, "kiro_check: every EARS criterion translated by its pattern and decided over the protocol.   kiro_diagram: "
         "criteria on the protocol, counterexamples boxed, tasks traced.   system: conflict cores and blame, struck and badged.   "
         "project_init: Kiro set up, consistent from the first minute.   make ctl-ratio: the linear cost, measured.", F(R, 34), W - 160, TEXT, 18)
    links(d, 760); img.save(p)

# the chapters the description lists (selfhost.video.channel)
chapter_names.update({"ears": "EARS, translated", "criteria": "Criteria on the protocol", "cx": "A counterexample, boxed",
    "trace": "Requirements, criteria and tasks", "game": "Requirements as a game", "fix": "Who could fix it",
    "gtrace": "The game, drawn", "own": "LeanFM's own spec as a game", "setup": "Kiro in a new project",
    "linear": "Checking is linear", "close": "Closing"})
assemble(OUT, WORK)
