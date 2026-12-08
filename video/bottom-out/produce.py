"""Bottoming out: interaction diagrams reduce to CTL, checked in linear time; under the protocol the
handler is a function, stepped on the board as spec/Board.lean computes it; TLC beside Lean's
exploration; a real game; and what is left, base cases and induction (clause selfhost.video.bottom-out).
Every number, board and drawing is the one capture.py saved from a real run. Writes bottom-out.mp4 and
its YouTube metadata.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, os, re, sys
from PIL import Image, ImageDraw
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "bottom-out.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
GAME = json.load(open(os.path.join(DATA, "game.json")))
SCEN = {s["key"]: s["result"] for s in CAP["board"]["scenarios"]}
EX, TLC, G = CAP["board"]["explore"], CAP["tlc"], CAP["game"]
EXPANDED = CAP["expanded"]
CTL_STATES = CAP["ctl"]["body"]["states"]
def shot(k): return os.path.join(DATA, f"{k}.png")
WORDS = ["no", "one", "two", "three", "four", "five", "six"]
STEPS = WORDS[sum(1 for l in CAP["place"] if re.match(r"\s*-- \d\.", l))]  # place's numbered steps
N5 = len(CAP["board"]["scenarios"][0]["result"]["steps"][0]["rows"])  # the side of the steps' board
EN, EK = map(int, re.search(r"State (\d+) (\d+)", CAP["lean"]["explore2"][0]).groups())  # explore2's board and players
BOUND = int(re.search(r"<= (\d+)", CAP["tla"]["LossesBounded"][0]).group(1))  # the constraint's loss bound

# the stones: player 0 black, 1 white, 2 red, 3 blue, each with its number printed in a contrasting ink
STONE = [(10, 10, 11), (243, 241, 236), (229, 57, 53), (30, 136, 229)]
INK = [(255, 255, 255), (0, 0, 0), (255, 255, 255), (255, 255, 255)]
WOOD, LINE, PINK, GOLD = (217, 178, 106), (58, 42, 16), (255, 0, 200), (255, 201, 77)


def board(img, rows, x0, y0, size, marked=(), temp=None, ring=None, last=None):
    """A Go board of rows (`.` empty, a digit a player's stone, `*` the temporary stone of player temp):
    marked points in pink rings, ring a gold ring on an empty point, last a gold dot on a stone."""
    n = len(rows); cell = size / n; d = ImageDraw.Draw(img)
    d.rounded_rectangle([x0, y0, x0 + size, y0 + size], radius=12, fill=WOOD)
    for k in range(n):
        c = x0 + cell / 2 + k * cell
        d.line([x0 + cell / 2, c - x0 + y0, x0 + size - cell / 2, c - x0 + y0], fill=LINE, width=3)
        d.line([c, y0 + cell / 2, c, y0 + size - cell / 2], fill=LINE, width=3)
    r = cell * 0.44; font = F(B, int(cell * 0.42))
    over = Image.new("RGBA", img.size, (0, 0, 0, 0)); od = ImageDraw.Draw(over)
    def centre(x, y): return x0 + cell / 2 + x * cell, y0 + cell / 2 + y * cell
    for y, row in enumerate(rows):
        for x, ch in enumerate(row):
            cx, cy = centre(x, y)
            if ch.isdigit():
                p = int(ch)
                d.ellipse([cx - r, cy - r, cx + r, cy + r], fill=STONE[p], outline=(0, 0, 0), width=2)
                d.text((cx, cy), ch, font=font, fill=INK[p], anchor="mm")
            elif ch == "*":
                # see-through: the mover's colour at part strength, its number faint, a dashed gold edge
                od.ellipse([cx - r, cy - r, cx + r, cy + r], fill=STONE[temp] + (120,))
                od.text((cx, cy), str(temp), font=font, fill=INK[temp] + (140,), anchor="mm")
                for a in range(0, 360, 30):
                    od.arc([cx - r, cy - r, cx + r, cy + r], a, a + 18, fill=GOLD + (255,), width=5)
    img.paste(Image.alpha_composite(img.convert("RGBA"), over).convert("RGB"))
    d = ImageDraw.Draw(img)
    for x, y in marked:
        cx, cy = centre(x, y); rr = r + 7
        d.ellipse([cx - rr, cy - rr, cx + rr, cy + rr], outline=PINK, width=9)
    if ring:
        cx, cy = centre(*ring); rr = r * 0.8
        d.ellipse([cx - rr, cy - rr, cx + rr, cy + rr], outline=GOLD, width=8)
    if last:
        cx, cy = centre(*last); rr = r + 6
        d.ellipse([cx - rr, cy - rr, cx + rr, cy + rr], outline=GOLD, width=7)


def losses_row(d, x, y, losses, label="losses"):
    d.text((x, y), label, font=F(B, 36), fill=AMBER)
    xx = x + d.textlength(label, font=F(B, 36)) + 30
    for p, v in enumerate(losses):
        d.ellipse([xx, y - 4, xx + 48, y + 44], fill=STONE[p], outline=(128, 128, 128), width=2)
        d.text((xx + 24, y + 20), str(p), font=F(B, 28), fill=INK[p], anchor="mm")
        d.text((xx + 60, y), str(v), font=F(B, 40), fill=TEXT); xx += 150


def step_text(r, st):
    """What one step of place does, in words, from the step Lean kept and the move's own counts."""
    p = r["player"]; x, y = r["move"]
    gone = sum(st["losses"]) - sum(r["steps"][0]["losses"])
    return {"before": f"Player {p} will play column {x}, row {y}",
            "temporary": f"1. The stone goes down see-through: not yet player {p}'s",
            "marked": ("2. Other players' groups with no liberty are marked, all on this board" if st["marked"]
                       else "2. Every other player's group beside it still has a liberty"),
            "wiped": (f"3. Only then are the marked groups removed: {gone} stones" if r["dead"] else "3. Nothing to remove"),
            "written": f"4. The stone is written in, player {p}'s",
            "stays": "5. Its group has a liberty: it stays",
            "captured": "5. It captured, so it has a liberty: it stays",
            "suicide": "5. Nothing captured, and its group has no liberty: suicide",
            "removed": f"6. The group is removed into player {p}'s losses"}[st["step"]]


def board_frames(key, p, tag, title, sub, paragraph_of):
    """One frame per step of the move, each given to the paragraph that speaks of it."""
    r = SCEN[key]; frames = []
    for k, st in enumerate(r["steps"]):
        img, d = base(tag, title, sub)
        board(img, st["rows"], 80, 245, 790, marked=[tuple(m) for m in st["marked"]], temp=r["player"],
              ring=tuple(r["move"]) if st["step"] == "before" else None)
        y = 250
        for j, other in enumerate(r["steps"]):
            colour = AMBER if j == k else MUTED
            y = wrap(d, 940, y, step_text(r, other), F(B if j == k else R, 34 if j == k else 28), 900, colour, 8) + 12
        losses_row(d, 940, 960, st["losses"])
        path = f"{os.path.splitext(p)[0]}-{k}.png"; img.save(path)
        frames.append((path, paragraph_of[st["step"]]))
    return frames


def lost(key):
    """Each player's stones lost in the move: final losses less the losses before."""
    r = SCEN[key]
    return [a - b for a, b in zip(r["steps"][-1]["losses"], r["steps"][0]["losses"])]


@scene("title", "Bottoming out. Interaction diagrams reduce to C T L, and checking C T L is measured to be linear.\n\n"
       "Under the protocol there are no more interaction diagrams, only a function: one move on a Go board. There we do what "
       "T L A plus does, without its blow up, and what is left is base cases and induction. Every number shown comes from a "
       "real run.")
def _(p):
    img, d = base("bottoming out", "Bottoming out", "interaction diagrams, CTL, one move on the board, TLA+, induction")
    y = 270
    for k, item in enumerate(["An interaction diagram and its state machine", "A requirement decided in CTL", "Checking is linear",
                              "Bottoming out: the handler is a function", "One move, step by step, on the board",
                              "TLA+ beside Lean", "Why not TLC's blow-up", "A real game", "Base cases and induction"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 34), fill=AMBER); d.text((150, y), item, font=F(R, 34), fill=TEXT); y += 52
    links(d, max(y + 30, 780)); img.save(p)


@scene("diagram", "Start with GoServer's protocol for one move, Play Move P. A person sends Play Move, and the server answers "
       "Move Played or Request Rejected.\n\nLeanFM draws it two ways from the same text: as an interaction diagram, and as the "
       "server's state machine. They are one thing, seen twice.", chapter="An interaction diagram and its state machine")
def _(p):
    img, d = base("1 · the protocol", "PlayMoveP, drawn two ways", "left: session_diagram · right: session_explore, the Server's states")
    picture(img, shot("diagram"), (80, 240, 1010, 1020))
    body = CAP["machine"]["body"]; lay = body["layout"]; s = 760 / lay["width"]; x0, y0 = 1070, 470
    d.text((x0, 250), "the Server's state machine", font=F(B, 32), fill=AMBER)
    for nd in lay["nodes"]:
        cx, cy, w, h = x0 + nd["x"] * s, y0 + nd["y"] * s, nd["w"] * s, nd["h"] * s
        d.rounded_rectangle([cx - w / 2, cy - h / 2, cx + w / 2, cy + h / 2], radius=14, fill=CARD, outline=TEXT, width=3)
        if nd["ends"]:
            d.rounded_rectangle([cx - w / 2 + 6, cy - h / 2 + 6, cx + w / 2 - 6, cy + h / 2 - 6], radius=10, outline=TEXT, width=2)
        size = 26
        while size > 12 and d.textlength(nd["label"], font=F(B, size)) > w - 24: size -= 1
        d.text((cx, cy), nd["label"], font=F(B, size), fill=TEXT, anchor="mm")
    seen = {}
    for e, edge in zip(lay["edges"], body["edges"]):
        pts = [(x0 + a * s, y0 + b * s) for a, b in e["points"]]
        # edges LeanFM routes along the same line are drawn bent apart, one above and one below
        k = seen.setdefault(tuple(map(tuple, e["points"])), []); k.append(1); dup = len(k) - 1
        colour = BLUE if edge["kind"] == "receive" else GREEN
        if dup or any(tuple(map(tuple, o["points"])) == tuple(map(tuple, e["points"])) for o in lay["edges"] if o is not e):
            off = -80 if dup == 0 else 80
            (ax, ay), (bx, by) = pts[0], pts[-1]
            pts = [(ax, ay), (ax + 20, ay + off), (bx - 20, by + off), (bx, by)]
        d.line(pts, fill=colour, width=4)
        (ax, ay), (bx, by) = pts[-2], pts[-1]
        import math
        a = math.atan2(by - ay, bx - ax)
        d.polygon([(bx, by), (bx - 18 * math.cos(a) + 9 * math.sin(a), by - 18 * math.sin(a) - 9 * math.cos(a)),
                   (bx - 18 * math.cos(a) - 9 * math.sin(a), by - 18 * math.sin(a) + 9 * math.cos(a))], fill=colour)
        mx = (pts[1][0] + pts[-2][0]) / 2 if len(pts) > 2 else (pts[0][0] + pts[1][0]) / 2
        half = lay["nodes"][0]["h"] * s / 2
        my = (min(pt[1] for pt in pts) - half - 36 if len(pts) == 2 else min(pt[1] for pt in pts) - 36) \
            if (len(pts) == 2 or pts[1][1] < pts[0][1]) else max(pt[1] for pt in pts) + 12
        d.text((mx, my), edge["label"], font=F(R, 24), fill=colour, anchor="ma")
    tool_out(d, 1070, 720, 770, 250, "its typestate", CAP["machine"]["body"]["typestate"].splitlines(), size=22, plain=True)
    img.save(p)


CTL = CAP["ctl"]["body"]
OS_LINE = next(l for l in CAP["openspec"]["text"].splitlines() if l.startswith("play-move-p 1.1"))
@scene("ctl", f"A requirement over it: every move is played or refused. In C T L that is leads to: Play Move can happen, and "
       f"on every path an answer follows.\n\nsession_ctl decides it over the session's {CTL_STATES} states: {CTL['verdict']}. "
       f"The OpenSpec requirement, a move is played or refused, becomes the same formula, and openspec_check proves it too.",
       chapter="A requirement decided in CTL")
def _(p):
    img, d = base("2 · CTL", "Every move is played or refused", "decided over PlayMoveP's own states")
    tool_out(d, 80, 250, W - 160, 400, f"session_ctl, over PlayMoveP: {CTL_STATES} states",
             [CTL["formula"] if isinstance(CTL["formula"], str) else json.dumps(CTL["formula"]), ""] +
             CAP["ctl"]["text"].splitlines()[:3], size=27)
    tool_out(d, 80, 700, W - 160, 300, "openspec_check, GoServer's openspec over PlayMoveP",
             [CAP["openspec"]["text"].splitlines()[0], "", OS_LINE], size=25)
    img.save(p)


RATIO = CAP["ratio"]["body"]
ORD = {o["order"]: o for o in RATIO["orders"]}
PTS = RATIO["points"]
@scene("linear", f"And checking C T L is linear in the formula. That is measured, not argued. Random formulas, from about "
       f"{PTS[0]['size']} to {PTS[-1]['size']} distinct subformulas, were checked during this capture.\n\nDivide each time by a "
       f"guess at the order. A guess that grows too slowly climbs, one that grows too fast falls, and the one that stays flat "
       f"wins: linear, drifting {float(ORD['n']['slope']):.2f}, against {float(ORD['n^2']['slope']):.1f} for n squared.",
       chapter="Checking is linear")
def _(p):
    linear_card(p, DATA, RATIO)


@scene("bottom", "Now look inside the server. The protocol names who handles Play Move: handled by GoServer dot Board dot on "
       "Play Move.\n\nInside the server one message is handled at a time, so nothing interleaves. There are no more interaction "
       "diagrams: this is where they bottom out. What is left is a function from a position and a move to the next position, "
       f"and place computes it in {STEPS} steps.", chapter="Bottoming out: the handler is a function")
def _(p):
    frames = []
    for k, (head, lines, size) in enumerate([("PlayMoveP, in spec/Session.lean", CAP["protocol"], 30),
                                             ("place, in spec/Board.lean", CAP["place"], 25)]):
        img, d = base("3 · bottoming out", "Below the protocol, a function", "spec/Session.lean, then place in spec/Board.lean")
        tool_out(d, 80, 240, W - 160, 800, head, lines, size=size, plain=True)
        path = f"{os.path.splitext(p)[0]}-{k}.png"; img.save(path); frames.append((path, k))
    return frames


# One move, step by step: eight positions on a 5 by 5 board, players 0, 1 and 2.
def para(*groups):
    return {s: k for k, g in enumerate(groups) for s in g}

def sides(key):
    """How many of the play point's four neighbours are stones of the marked groups."""
    r = SCEN[key]; x, y = r["move"]; m = next(st for st in r["steps"] if st["step"] == "marked")["marked"]
    return sum(1 for q in ([x - 1, y], [x + 1, y], [x, y - 1], [x, y + 1]) if q in m)

SIDES = WORDS[sides("three-sides")]

A = lost("last-liberty"); B2 = lost("two-groups"); T = lost("touching"); TS = lost("three-sides")
S1, SF = lost("suicide"), lost("suicide-frees")

@scene("liberties", f"Now the board itself, as Board dot lean computes it. {N5} by {N5}, players 0, 1 and 2. Player "
       f"{SCEN['liberties']['player']} plays beside player 1.\n\nStep one: the stone goes down see-through. It is on the board, "
       f"but it is no one's yet, so it can take liberties without having any.\n\nStep two looks west, east, north and south for "
       f"other players' groups with no liberty. Here every group still touches an empty point, so nothing is marked and "
       f"nothing is removed.\n\nThen the stone is written in at its colour. Its group has a liberty, so it stays.",
       chapter="One move, step by step")
def _(p):
    return board_frames("liberties", p, "4 · the board", "Every group has liberties", f"players 0, 1 and 2 · {N5} by {N5}",
                        para(["before"], ["temporary"], ["marked", "wiped"], ["written", "stays"]))

@scene("last_liberty", f"One group short its last liberty. Player 1's stone has one liberty left, and player 0 fills it.\n\n"
       f"Its group has no liberty, so it is marked with a pink ring. Only then is it removed: {A[1]} stone, into player 1's "
       f"losses.\n\nThe stone is written in. It captured, so it has a liberty where the captured stone was.",
       chapter="One group short its last liberty")
def _(p):
    return board_frames("last-liberty", p, "4 · the board", "One group short its last liberty", "a capture",
                        para(["before", "temporary"], ["marked", "wiped"], ["written", "captured"]))

@scene("two_groups", f"Two distinct groups. Player 1's stone and player 2's stone each have their last liberty at the same "
       f"point.\n\nBoth are marked on the same board, and both are removed: {B2[1]} for player 1 and {B2[2]} for player 2.\n\n"
       f"Then player 0's stone is written in.", chapter="Two groups, one move")
def _(p):
    return board_frames("two-groups", p, "4 · the board", "Two distinct groups, one move", "both marked, then both removed",
                        para(["before", "temporary"], ["marked", "wiped"], ["written", "captured"]))

@scene("touching", f"Two dying groups that touch. Player 1's group and player 2's stone lie side by side, and the play point is "
       f"the last liberty of both.\n\nBoth are searched on the board as it stands, so both are marked before either is removed. "
       f"Removing one first would give the other a liberty, and it would live.\n\nThen both go: {T[1]} stones of player 1 and "
       f"{T[2]} of player 2.", chapter="Two dying groups touching")
def _(p):
    return board_frames("touching", p, "4 · the board", "Two dying groups touching", "marked before either is removed",
                        para(["before", "temporary"], ["marked"], ["wiped", "written", "captured"]))

@scene("three_sides", f"The same group on {SIDES} sides. Player 1's group touches the play point to the west, north and east.\n\n"
       f"The search marks each stone it visits on a scratch board, so when the other two sides are reached they are already "
       f"seen. The group is marked once.\n\nAnd it is removed once: {TS[1]} stones, not {3 * TS[1]}.",
       chapter=f"The same group on {SIDES} sides")
def _(p):
    return board_frames("three-sides", p, "4 · the board", f"The same group on {SIDES} sides", "marked once, removed once",
                        para(["before", "temporary"], ["marked"], ["wiped", "written", "captured"]))

@scene("suicide", f"Suicide. Player 0 plays where its stone has no liberty, among player 1's stones.\n\nNo group of player 1 "
       f"dies: each still has liberties. The stone is written in.\n\nNothing was captured, and its group has no liberty. That "
       f"is suicide, and it is legal: the group is removed, {S1[0]} stone into player 0's own losses.", chapter="Suicide")
def _(p):
    return board_frames("suicide", p, "4 · the board", "Suicide", "legal, and it costs the mover",
                        para(["before", "temporary"], ["marked", "wiped", "written"], ["suicide", "removed"]))

@scene("suicide_frees", f"Suicide can free space. Player 0's two stones sit inside player 1's wall with one liberty left, and "
       f"player 0 fills it.\n\nNothing is captured, so the whole group has no liberty and is removed: {SF[0]} stones to player "
       f"0's losses.", chapter="Suicide that frees space")
def _(p):
    return board_frames("suicide-frees", p, "4 · the board", "Suicide that frees space", "for a neighbour",
                        para(["before", "temporary", "marked", "wiped"], ["written", "suicide", "removed"]))

@scene("two_eyes", f"That leaves player {SCEN['two-eyes']['player']} room, and it is player {SCEN['two-eyes']['player']}'s turn. "
       f"It plays the middle point.\n\nNow its group has two separate eyes: two empty points no other player can fill without "
       f"suicide. It can never be captured.", chapter="Two eyes")
def _(p):
    return board_frames("two-eyes", p, "4 · the board", "And two eyes", "the position the suicide left, played on",
                        para(["before", "temporary", "marked", "wiped"], ["written", "stays"]))


@scene("tla", "From here we mimic T L A plus. Board dot T L A says the same move in T L A plus, beside Board dot lean. Init is "
       "start, and Next is the handler: a pass, or a place at some point.\n\nThe difference is what Next is. In T L A plus it is "
       "a relation between states. In Lean it is a function, so its result is pinned down, and that is proved.",
       chapter="TLA+ beside Lean")
def _(p):
    img, d = base("5 · TLA+ beside Lean", "Init and Next, start and the handler", "above: spec/Board.tla · below: spec/Board.lean")
    tla = CAP["tla"]["Init"] + [""] + CAP["tla"]["Next"] + [""] + CAP["tla"]["LossesBounded"]
    lean = CAP["lean"]["start"] + [""] + CAP["lean"]["onPlayMove"]
    tool_out(d, 80, 240, W - 160, 380, "spec/Board.tla", tla, size=25, plain=True)
    tool_out(d, 80, 660, W - 160, 380, "spec/Board.lean", lean, size=25, plain=True)
    img.save(p)


@scene("explore", f"Both explore every position reachable on a {EN} by {EN} board with {EK} players. T L C finds {TLC['distinct']} "
       f"distinct states and generates {TLC['generated']}: the first state and {TLC['generated'] - 1} moves. No error.\n\n"
       f"Lean's explorer runs on Play Move from the empty board, offering {EX['offered']} messages in every position. It reaches "
       f"{EX['states']} positions and expands {EXPANDED}, the same {TLC['distinct']} T L C finds. The other "
       f"{EX['states'] - EXPANDED} have a loss over {BOUND}: T L C drops them at its constraint, and Lean checks them without "
       f"expanding.\n\nMove Played answers {EX['movePlayed']} steps, as many as T L C's moves, and Request Rejected answers "
       f"{EX['requestRejected']}.", chapter="TLC and Lean's exploration")
def _(p):
    img, d = base("5 · two explorations", "TLC and exploreHandler, the same space", f"{EN} by {EN} board, {EK} players, losses over {BOUND} not expanded")
    tool_out(d, 80, 250, W - 160, 300, "java -jar tla2tools-1.7.4.jar -workers 4 -config Board.cfg Board.tla",
             [l for l in TLC["lines"] if not l.startswith("Finished computing")], size=24)
    rows = [f"reached {EX['states']}   expanded {EXPANDED} ({EX['steps']} steps / {EX['offered']} messages)",
            f"MovePlayed {EX['movePlayed']}   RequestRejected {EX['requestRejected']}   invalid positions {EX['failures']}",
            f"complete: {str(EX['complete']).lower()}"]
    tool_out(d, 80, 590, W - 160, 230, "lake env lean: explore2, exploreHandler over onPlayMove", rows, size=26)
    y = 860
    for line in [f"TLC distinct {TLC['distinct']} = Lean expanded {EXPANDED}",
                 f"TLC generated {TLC['generated']} = 1 initial + {EX['movePlayed']} MovePlayed",
                 f"Lean reached {EX['states']} = {EXPANDED} + {EX['states'] - EXPANDED} past the constraint, checked, not expanded"]:
        d.text((80, y), line, font=F(B, 32), fill=GREEN); y += 50
    img.save(p)


@scene("blowup", f"Why not use T L C for everything? T L A plus writes Next as one disjunction over every thread's steps, "
       f"interleaved over shared variables. The states multiply, thread by thread.\n\nShare memory by communicating keeps the "
       f"interleaving in the protocol, where C T L checking is linear. A handler handles one message at a time, so it costs only "
       f"its own reachable states. Here, the protocol's {CTL_STATES} states and the handler's {EXPANDED} positions are checked "
       f"apart.", chapter="Why not TLC's blow-up")
def _(p):
    img, d = base("6 · the blow-up", "Interleave in the protocol, not in the handler", "share memory by communicating")
    for x, head, colour, lines in [
            (80, "TLA+: one Next", AMBER, ["Next is a disjunction over every thread's steps", "The threads interleave over shared variables",
                                           "The states multiply, thread by thread"]),
            (980, "LeanFM: two layers", GREEN, ["Interleaving stays in the protocol: CTL, linear",
                                                "A handler takes one message at a time", "It costs only its own reachable states"])]:
        d.rounded_rectangle([x, 250, x + 860, 700], radius=16, fill=CARD, outline=colour, width=3)
        d.text((x + 30, 275), head, font=F(B, 40), fill=colour)
        y = 360
        for l in lines:
            y = wrap(d, x + 30, y, l, F(R, 34), 800, TEXT, 8) + 26
    d.text((80, 760), f"PlayMoveP: {CTL_STATES} states (session_ctl)", font=F(B, 36), fill=TEXT)
    d.text((80, 820), f"onPlayMove: {EXPANDED} positions expanded (exploreHandler, {EN} by {EN}, {EK} players)", font=F(B, 36), fill=TEXT)
    d.text((80, 880), "checked apart", font=F(B, 36), fill=GREEN)
    img.save(p)


@scene("game", f"Real boards are bigger. Here is one game on a {G['n']} by {G['n']} board: {G['players']} of GoServer's own bots, "
       f"players 0 to {G['players'] - 1}, {G['budgetMs']} milliseconds a move, {G['moves']} moves, sped up.\n\nIt was played during "
       f"this capture. {G['captures']} moves captured something, {G['captured']} stones in all.", chapter="A real game")
def _(p):
    frames, fs = [], GAME["frames"]; n = GAME["n"]
    for k, f in enumerate(fs):
        img, dd = base("7 · a real game", f"{n} by {n}, {GAME['players']} players", f"GoServer's own bots, {GAME['budgetMs']} ms a move, played during the capture")
        rows = ["".join("." if c == 0 else str(c - 1) for c in f["cells"][y * n:(y + 1) * n]) for y in range(n)]
        board(img, rows, 80, 240, 820, last=tuple(f["move"]) if f["move"] else None)
        dd.text((960, 260), f"move {k} of {len(fs) - 1}", font=F(B, 48), fill=TEXT)
        if k:
            what = f"player {f['seat'] - 1} " + (f"played column {f['move'][0]}, row {f['move'][1]}" if f["move"] else "passed")
            dd.text((960, 340), what, font=F(R, 36), fill=AMBER)
            if f["captured"]:
                dd.text((960, 400), f"captured {f['captured']}", font=F(B, 36), fill=PINK)
        losses_row(dd, 960, 960, f["losses"])
        path = f"{os.path.splitext(p)[0]}-{k}.png"; img.save(path)
        frames.append((path, 0 if k < len(fs) // 2 else 1, 30 if k == len(fs) - 1 else 1))
    return frames


C = CAP["colourings"]
CASES = sum(l["cases"] for l in CAP["board"]["laws"])
THM = {t["name"]: t["says"] for t in CAP["theorems"]}
@scene("induction", f"Exhaustion is hopeless there. {C['points']} points, each empty or one of {C['values'] - 1} players, is "
       f"{C['values']} to the {C['points']}, about 10 to the {int(C['log10'])} colourings.\n\nWhat remains is proof. Board dot lean "
       f"proves its laws for every size: placing on an occupied point is no move, passing keeps the board, the result is "
       f"deterministic, and every legal move has one. For the handler, Move Played is a step of the specification, and Request "
       f"Rejected changes nothing.\n\nOn small boards the move laws are checked in every case, {CASES} cases, none broken. Beyond "
       f"them they are a conjecture, Move Laws Hold. Its proof is base cases and induction over the search, still to write.",
       chapter="Base cases and induction")
def _(p):
    img, d = base("8 · base cases and induction", "Proved for every size", "spec/Board.lean")
    d.text((80, 240), f"{C['values']}^{C['points']} ≈ 10^{C['log10']}  ({C['digits']} digits): colourings of {C['points']} points",
           font=F(B, 38), fill=AMBER)
    y = 320
    d.text((80, y), "theorems", font=F(B, 32), fill=GREEN); y += 50
    for name in ["occupied_has_no_result", "pass_keeps_board", "deterministic", "not_vacuous", "played_is_plays", "rejected_keeps_state", "play_refines"]:
        if name in THM:
            d.text((100, y), name, font=F(M, 28), fill=TEXT)
            y = wrap(d, 640, y + 2, THM[name].split(". ")[0].rstrip(".").replace("`", ""), F(R, 26), 1180, MUTED, 4) + 10
    y += 10
    laws = "   ".join(f"{l['n']}×{l['n']}, {l['k']} players: {l['cases']}" for l in CAP["board"]["laws"])
    d.text((80, y), "checked in every case (tested)", font=F(B, 32), fill=GREEN); y += 48
    d.text((100, y), laws + "   broken: 0", font=F(M, 24), fill=TEXT); y += 56
    tool_out(d, 80, y, W - 160, 1040 - y, "the conjecture: no proof yet", CAP["conjecture"], size=24, plain=True)
    img.save(p)


CHECK = CAP["scenarioCheck"]
@scene("layers", f"So the layers. OpenSpec says it in words and positions: {CHECK[-1].split(':')[1].split(',')[0].strip()}, each "
       f"decided by running the handler, and none failing.\n\nInteraction diagrams for the protocols, step pictures for the "
       f"handlers, and Lean underneath, deciding they agree.", chapter="The layers")
def _(p):
    img, d = base("closing", "The layers", "OpenSpec · diagrams · step pictures · Lean")
    tool_out(d, 80, 240, W - 160, 470, "python3 scripts/scenario_check.py projects/GoServer spec/Session.lean spec/Board.lean",
             [l.replace("play-move-p / ", "") for l in CHECK], size=27)
    y = 750
    for head, what in [("OpenSpec", "words and positions"), ("interaction diagrams", "the protocols, decided in CTL"),
                       ("step pictures", "the handlers, one message at a time"), ("Lean", "underneath, deciding they agree")]:
        d.text((80, y), head, font=F(B, 36), fill=AMBER); d.text((560, y), what, font=F(R, 36), fill=TEXT); y += 62
    img.save(p)


assemble(OUT, WORK)
