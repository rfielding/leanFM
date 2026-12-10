"""The book in an hour: LeanFM's book summarized chapter by chapter, in the book's order, each chapter
a group of scenes under its own title. What is on screen is the book's own: its figures as LeanFM
generated them (book/generated), the answers it prints, and passages cropped from the dark PDF
(book/main-dark.pdf), found by their words so a rebuilt book still crops the right lines. Beside them,
where the book shows a tool's answer, is LeanFM's answer to the same question asked during the capture
(data/capture.json, by capture.py). The narration summarizes the book in new, plain words; the screen
quotes it only in headings. Writes book-summary.mp4.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import html
import json
import os
import re
import subprocess
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "book-summary.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
BOOK = os.path.join(ROOT, "book")
GEN = os.path.join(BOOK, "generated")
PDF = os.path.join(BOOK, "main-dark.pdf")
BOX = (80, 240, W - 80, H - 40)


# ---------------------------------------------------------------- the book's own material

def detex(s):
    """A line of LaTeX as plain text: commands dropped, their arguments kept."""
    s = s.replace("\\allowbreak{}", "").replace("\\_", "_").replace("\\&", "&").replace("\\%", "%").replace("\\#", "#")
    s = s.replace("\\,", " ").replace("\\textdegree", "°").replace("~", " ").replace("\\ldots", "…").replace("\\{", "{").replace("\\}", "}")
    s = s.replace("$\\times$", "×").replace("\\times", "×").replace("$", "")
    for _ in range(3):
        s = re.sub(r"\\[a-zA-Z]+\*?(\[[^\]]*\])?\{([^{}]*)\}", r"\2", s)
    s = re.sub(r"\\[a-zA-Z]+\*?", "", s)
    return s.replace("{", "").replace("}", "").strip()


def gen_lines(name):
    """One of the book's generated listings or tables (book/generated/<name>.tex) as lines of text."""
    t = open(os.path.join(GEN, name + ".tex"), encoding="utf-8").read()
    m = re.search(r"\\begin\{lstlisting\}(?:\[[^\]]*\])?\n(.*?)\\end\{lstlisting\}", t, re.S)
    if m:
        return m.group(1).rstrip("\n").splitlines()
    rows = []
    body = t.split("\\midrule", 1)
    head = [detex(c) for c in re.split(r"(?<!\\)&", body[0].rsplit("\\toprule", 1)[-1].split("\\\\")[0])] if len(body) > 1 else []
    for r in (body[1] if len(body) > 1 else t).split("\\\\"):
        r = r.replace("\\bottomrule", "").replace("\\midrule", "")
        r = re.sub(r"\\end\{tabular\}.*", "", r, flags=re.S)
        cells = [detex(c) for c in re.split(r"(?<!\\)&", r)]
        if any(cells):
            rows.append(cells)
    if not rows:
        sys.exit(f"book/generated/{name}.tex: neither a listing nor a table")
    table = ([head] if head and any(head) else []) + rows
    widths = [max(len(r[k]) if k < len(r) else 0 for r in table) for k in range(max(len(r) for r in table))]
    out = []
    for i, r in enumerate(table):
        out.append("  ".join(c.ljust(widths[k]) for k, c in enumerate(r)).rstrip())
        if i == 0 and head:
            out.append("─" * min(sum(widths) + 2 * len(widths), 160))
    return out


def figure(name):
    """A figure the book prints, as a PNG in build/: its dark PDF rendered, or its PNG."""
    png = os.path.join(WORK, f"fig-{name}.png")
    if not os.path.exists(png):
        pdf, raw = os.path.join(GEN, f"{name}-dark.pdf"), os.path.join(GEN, f"{name}.png")
        if os.path.exists(pdf):
            run(["pdftoppm", "-r", "200", "-png", "-singlefile", pdf, png[:-4]])
        elif os.path.exists(raw):
            return raw
        else:
            sys.exit(f"the book has no figure {name}")
    return png


_words = None
def book_words():
    """Every word of the dark PDF with its page and box, read once with pdftotext -bbox-layout."""
    global _words
    if _words is None:
        cache = os.path.join(WORK, "book-bbox.html")
        if not os.path.exists(cache) or os.path.getmtime(cache) < os.path.getmtime(PDF):
            run(["pdftotext", "-bbox-layout", PDF, cache])
        _words = []
        for k, page in enumerate(open(cache, encoding="utf-8").read().split("<page ")[1:], 1):
            for m in re.finditer(r'<word xMin="([\d.]+)" yMin="([\d.]+)" xMax="([\d.]+)" yMax="([\d.]+)">([^<]*)</word>', page):
                x0, y0, x1, y1 = map(float, m.groups()[:4])
                _words.append((k, x0, y0, x1, y1, html.unescape(m.group(5))))
    return _words


def find(phrase, after=1, tall=0.0):
    """The page and top of the first place the book says phrase (words in order), past page after;
    tall asks for heading-sized words."""
    norm = lambda w: w.replace("\u2019", "'").strip(".,;:")
    ws = book_words(); want = [norm(w) for w in phrase.split()]
    for i in range(len(ws) - len(want)):
        if ws[i][0] < after:
            continue
        if all(norm(ws[i + j][5]) == w for j, w in enumerate(want)) and ws[i][4] - ws[i][2] >= tall:
            return ws[i][0], ws[i][2]
    sys.exit(f"the book does not say {phrase!r} after page {after}")


def crop(phrase, height=300, above=24, after=11, tall=0.0, key=None):
    """A passage of the book: the dark PDF from just above where it says phrase, height points tall."""
    page, y = find(phrase, after, tall)
    key = key or re.sub(r"[^a-z0-9]+", "-", phrase.lower())[:40]
    png = os.path.join(WORK, f"crop-{key}.png")
    if not os.path.exists(png):
        r = 220; s = r / 72
        top = max(0, y - above)
        run(["pdftoppm", "-r", str(r), "-f", str(page), "-l", str(page), "-x", str(int(40 * s)), "-y", str(int(top * s)),
             "-W", str(int(532 * s)), "-H", str(int(height * s)), "-png", "-singlefile", PDF, png[:-4]])
    return png


def headings(chapter_file):
    """A chapter's section titles, as the book writes them."""
    t = open(os.path.join(BOOK, "chapters", chapter_file + ".tex"), encoding="utf-8").read()
    return [detex(h) for h in re.findall(r"\\section\*?\{([^}]*)\}", t)]


# ---------------------------------------------------------------- live answers

def ans(key):
    return CAP[key]


def live_lines(key):
    a = ans(key)
    out = [a["verdict"] + ": " + a.get("notation", a.get("reading", ""))]
    if a.get("report"):
        out.append(a["report"])
    return out


# ---------------------------------------------------------------- drawing

def text_box(d, box, head, lines, rule="tool"):
    """Text in the book's rules: a single blue rule for a source, a double gray rule for what a tool
    answered. The type size is the largest that fits, long lines wrapped."""
    x0, y0, x1, y1 = box
    d.rectangle(box, fill=CARD)
    if rule == "tool":
        d.rectangle(box, outline=(128, 128, 128), width=2)
        d.rectangle([x0 - 5, y0 - 5, x1 + 5, y1 + 5], outline=(128, 128, 128), width=2)
    else:
        d.rectangle(box, outline=BLUE, width=3)
    d.text((x0 + 20, y0 + 12), head, font=F(M, 22), fill=BLUE)
    for size in range(30, 13, -1):
        f = F(M, size); lh = int(size * 1.34); cw = d.textlength("M", font=f)
        room = max(10, int((x1 - x0 - 40) / cw))
        rows = []
        for l in lines:
            l = l.rstrip()
            rows += [(l[k:k + room], l) for k in range(0, max(1, len(l)), room)]
        if 54 + len(rows) * lh <= y1 - y0 - 10:
            break
    else:
        # the head of a long answer, saying how much is left out
        fit = (y1 - y0 - 64) // lh - 1
        rows = rows[:fit] + [(f"… {len(rows) - fit} more lines, in the book",) * 2]
    y = y0 + 54
    for r, whole in rows:
        low = whole.lower()
        fill = TEXT if rule != "tool" else (AMBER if ("disproved" in low or "fails" in low or "violat" in low or low.startswith("- "))
                                            else GREEN if (" proved" in " " + low or "conforms" in low or "-> ok" in low or "holds" in low) else TEXT)
        d.text((x0 + 20, y), r, font=f, fill=fill); y += lh


def draw_panel(img, d, box, p):
    kind = p[0]
    if kind == "fig":
        picture(img, figure(p[1]), (box[0] + 10, box[1] + 10, box[2] - 10, box[3] - 10))
    elif kind == "crop":
        picture(img, crop(*p[1:2], **(p[2] if len(p) > 2 else {})), (box[0] + 10, box[1] + 10, box[2] - 10, box[3] - 10))
    elif kind in ("src", "out"):
        text_box(d, box, p[2] if len(p) > 2 else f"the book: {p[1]}", gen_lines(p[1]), "source" if kind == "src" else "tool")
    elif kind == "live":
        lines = []
        for k in p[1]:
            lines += live_lines(k)
        text_box(d, box, p[2], lines)
    elif kind == "lines":
        text_box(d, box, p[1], p[2], p[3] if len(p) > 3 else "tool")
    else:
        sys.exit(f"unknown panel {kind}")


def layout(n, split=None):
    x0, y0, x1, y1 = BOX
    if n == 1:
        return [BOX]
    if n == 2:
        a = split or 0.5; mid = int(x0 + (x1 - x0) * a)
        return [(x0, y0, mid - 20, y1), (mid + 20, y0, x1, y1)]
    a = split or 0.55; mid = int(x0 + (x1 - x0) * a); ym = (y0 + y1) // 2
    return [(x0, y0, mid - 20, y1), (mid + 20, y0, x1, ym - 15), (mid + 20, ym + 15, x1, y1)]


def make_scene(id, chapter, tag, title, sub, narration, panels, split=None, boxes=None):
    def draw(path):
        img, d = base(tag, title, sub)
        for box, p in zip(boxes or layout(len(panels), split), panels):
            draw_panel(img, d, box, p)
        img.save(path)
    scene(id, narration, chapter=chapter)(draw)


def opener(id, chapter, tag, number, title, file, narration, sub=None):
    """A chapter's first page, cropped at its heading, beside the chapter's section titles."""
    make_scene(id, chapter, tag, title, sub or "the chapter's sections, as the book titles them", narration,
               [("crop", f"{'Appendix' if number == 'A' else 'Chapter'} {number}", {"height": 330, "above": 30, "tall": 14, "key": f"ch{number}"}),
                ("lines", "sections", headings(file), "source")], split=0.58)


# ---------------------------------------------------------------- the episode

@scene("title", "This is the book Requirements Logic, summarized in about an hour. The book describes LeanFM, a tool that checks what "
       "a system must do, precisely enough that a machine can decide it.\n\nWe go chapter by chapter, in the book's order. Every "
       "figure on screen is the book's own, generated by LeanFM. Where the book shows a tool's answer, we ask the same question "
       "again, and show the answer we got today.", chapter="Introduction")
def _(p):
    img, d = base("the book in an hour", "Requirements Logic", "LeanFM's book, summarized chapter by chapter")
    picture(img, figure("cover-preview"), (80, 240, 760, 900))
    d.text((820, 300), "Four parts, seventeen chapters and a reference.", font=F(R, 34), fill=TEXT)
    y = 380
    for part in ["Start: TicTacToe, Kiro and OpenSpec", "I. The Protocol Language", "II. From Protocols to Claims",
                 "III. Requirements and Implementations", "IV. The LeanFM MCP Server"]:
        d.text((840, y), "· " + part, font=F(R, 32), fill=MUTED); y += 56
    links(d, 880); img.save(p)


PRE = "Preface"
make_scene("pre_halves", PRE, "Preface", "Two halves", "a protocol, and a claim",
           "The book is about Requirements Logic. Think of it as a temporal Lean. Lean checks that a proof proves what it claims. "
           "Requirements Logic checks claims about behaviour over time: what may happen next, what must happen eventually, and what "
           "must never happen.\n\nIt has two halves. A protocol says who sends what to whom, in what order, and where the conversation "
           "branches. The textbooks call it a session type. A claim says what may or must happen from any moment of the conversation. "
           "The textbooks call that C T L, a logic of the future.",
           [("crop", "It has two halves, and each has a plain job.", {"height": 250, "after": 1, "key": "pre-halves"})])
make_scene("pre_words", PRE, "Preface", "One function, a handful of words", "every or some, chosen once",
           "The claims come down to a few everyday words. Possibly: in some future, it happens. Inevitably: in every future, it happens. "
           "Always: it holds at every moment of every future. Never: it holds at no moment. And some always: in some future it holds "
           "forever.\n\nAll of them are made from one function. It says this holds until that comes, and it is asked about every future "
           "or about some future. That one choice, every or some, is all the logic adds to and, or and not.",
           [("crop", "The claims come down to a handful of everyday words", {"height": 330, "after": 1, "key": "pre-words"})])
make_scene("pre_impl", PRE, "Preface", "Two implications", "features strongly, guarantees weakly",
           "The book's most important rule is in a box. Features need strong implication. Security guarantees need weak implication.\n\n"
           "A feature is written as strongly implies. Its trigger must be able to happen. A request can be made, and every request is "
           "answered. A system that never lets anyone make the request fails, instead of passing for free.\n\n"
           "A guarantee is written as weakly implies. Whenever someone logs in, they gave the right password. A system where nobody can "
           "ever log in passes, as it should. A door that never opens lets no one in.",
           [("crop", "Features need strong implication. Security guarantees need weak implication.", {"height": 420, "after": 1, "above": 14, "key": "pre-impl"})])
make_scene("pre_possibly", PRE, "Preface", "Why CTL and not LTL", "possibly is a claim about branching futures",
           "The difference between the two is the word possibly: some future reaches the trigger. That is a claim about branching "
           "futures. L T L speaks only of every path, so it cannot say it. That is why requirements need C T L.\n\n"
           "A plain always implies is neither kind. When its trigger can never happen, LeanFM reports it as vacuous, not as proved.\n\n"
           "The book also has two kinds of box. A single blue rule holds a source, something a person or an agent wrote. A double gray "
           "rule holds what a tool answered. Nothing inside a double rule was typed by hand. This video keeps the same rule.",
           [("crop", "Reading the boxes.", {"height": 230, "after": 1, "key": "pre-boxes"})])
make_scene("pre_one", PRE, "Preface", "One language for both", "a protocol is a short list of claims",
           "The central result joins the halves. A protocol is a short list of claims, one for each moment the conversation can be in. "
           "A system obeys the claims exactly when it behaves as the protocol says. So one language does both jobs. People write and "
           "look at the protocol. The machine checks the claims.\n\nThe approach models only what can be observed: the messages, as a "
           "log records them. No variable of any implementation appears in a claim. The state does not disappear. It moves into the "
           "protocol, and the messages show it.",
           [("crop", "The book's central result joins the halves", {"height": 300, "after": 1, "key": "pre-one"})])
make_scene("pre_port", PRE, "Preface", "Indistinguishable systems", "port through the specification",
           "It follows that two systems with the same observable behaviour cannot be told apart. Same here means the same messages, and "
           "the same choices still open at every moment. A system that decides early differs from one that decides late, even when their "
           "logs could be the same.\n\nThat is what makes a port safe. To move a program from Rust to Zig, go through the specification. "
           "Check the protocol against the Rust program's logs, then check the Zig program against the same claims. When both pass, "
           "nothing observable can tell the two apart, though they share no code.",
           [("crop", "It follows that systems with identical observable behaviour", {"height": 300, "after": 1, "key": "pre-port"})])
make_scene("pre_costs", PRE, "Preface", "Two costs", "share memory by communicating",
           "A second box is about cost. A program has two costs: running it, and checking it. Fast code can be impossible to check.\n\n"
           "When processes own their memory and only send messages, they interleave only at the messages, and the protocol names them. "
           "Each conversation is checked on its own, and the costs add. When threads write shared memory, every step can interleave with "
           "every other. The costs multiply. N threads of k states make k to the n combinations.\n\n"
           "So shared memory belongs only where its size is known, small and stated, behind one owner. Where that cannot be checked, the "
           "claim stands as a conjecture, never as proved.",
           [("crop", "Share memory by communicating. It is not a style; it is the cost of checking.", {"height": 440, "after": 1, "above": 14, "key": "pre-costs"})])
make_scene("pre_evidence", PRE, "Preface", "Evidence, LLMs and this book", "a requirement unstated is sorry",
           "The parallel with Lean goes further. A requirement is a statement. An implementation is evidence that it holds, such as a "
           "log that follows the protocol. A requirement nobody can state precisely yet is sorry: admitted, counted and shown, never "
           "silently assumed.\n\nThe logic is meant to be driven by language models. A person argues about what the system should do. "
           "The model writes the protocols, the claims and the code. LeanFM checks every step, so nothing the model writes has to be "
           "trusted. Every listing, diagram and answer in the book comes from LeanFM itself.",
           [("crop", "The parallel with Lean goes further.", {"height": 300, "after": 1, "key": "pre-evidence"})])

C1 = "1 · Start here"
opener("c1_open", C1, "Chapter 1", 1, "Start here", "start",
       "Chapter one goes once around the whole loop. You get LeanFM, connect Claude to it, and design a small system. The rest of the "
       "book explains what happened.\n\nSetup is one script, safe to run again. It installs only what is missing. One make target "
       "starts the LeanFM server on your own machine, and Claude connects to it through the folder's configuration. Ask Claude to find "
       "the server, and it lists LeanFM's tools.")
make_scene("c1_draft", C1, "Chapter 1", "Design TicTacToe", "the first draft, as LeanFM draws it",
           "Then ask Claude to design TicTacToe with LeanFM. Claude writes the game as a protocol. Two players and a referee. X starts "
           "a game. The referee tells O it has joined. The players take turns through the referee until it announces the result.\n\n"
           "LeanFM checks the text and draws it. The drawing is an interaction diagram: one lifeline per role, one arrow per message, "
           "and boxes for the loop and the choices.",
           [("src", "ctl-tictactoe-draft", "the first draft (a source)"), ("fig", "ctl-tictactoe")], split=0.48)
make_scene("c1_ends", C1, "Chapter 1", "Does it always end?", "LeanFM says no, and shows the run",
           "Then Claude asks the question every game must answer. Does it always end? LeanFM says no, and shows the run that does not. "
           "The players can trade moves forever. Nothing in the draft says the board fills up.\n\nWe asked the same question today. "
           "The answer is the same: disproved, with a run that goes from X's move to O's turn and back, repeating.",
           [("out", "ctl-tictactoe-draft-ends", "in the book"),
            ("live", ["ttt_draft"], "asked again during this capture")], boxes=[(80, 240, W - 80, 600), (80, 660, W - 80, H - 40)])
make_scene("c1_fixed", C1, "Chapter 1", "Nine squares, at most five rounds", "one phrase fixes it",
           "But the board does fill up. Nine squares, X first, so X moves at most five times. One phrase says that: the loop runs at "
           "most five times. One more block says what happens when a fifth round would go on.\n\nNow every requirement Claude wrote "
           "down is decided. Every game ends with a result. O moves only after the game starts, and only when told it is its turn. "
           "Every move by X is answered. A game can always still end. All five are proved, in the book and again today.",
           [("src", "ctl-tictactoe", "the fixed protocol (a source)"), ("out", "ctl-tictactoe-checks", "in the book"),
            ("lines", "asked again during this capture", [f"{ans(f'ttt_{k}')['verdict']}: {s}" for k, s in enumerate(ans('ttt_says'))])])
make_scene("c1_threads", C1, "Chapter 1", "Every thread runs its own copy of the protocol", "two threads of three steps are not nine",
           "The chapter then asks you to read one section even if you skip the rest. A protocol is not one machine that every "
           "conversation shares. Each thread runs its own copy, with its own place in it. Two browsers asking the same server for images "
           "are two copies of the protocol, not one copy with two cursors.\n\nA log shows this. Every message names the message before it "
           "in the same thread. Following those pointers back walks one thread alone. So interleaving never matters. Two threads of three "
           "steps are two machines of three states, not nine combinations. That is why checking grows with the protocol and the formula, "
           "not with the number of threads.",
           [("crop", "Every thread runs its own copy of the protocol", {"height": 360, "key": "c1-threads", "tall": 9})])
make_scene("c1_shared", C1, "Chapter 1", "The hard case is not a protocol", "shared state lives in the implementation",
           "A service does not change this. Whatever it holds inside, it can only change how often each choice is taken, and how long "
           "the next message takes. Those are probabilities and delays, kept beside the protocol.\n\nThe hard case is different: one piece "
           "of state inside an actor that many threads touch at once, such as a lock or a counter. That belongs to the implementation, "
           "which names it and is checked where it lives. Keep the requirements per thread, and the shared state where it lives, and both "
           "stay small.",
           [("crop", "A service does not change this.", {"height": 300, "key": "c1-shared"})])

C2 = "2 · TicTacToe, from a prompt to a checked game"
opener("c2_open", C2, "Chapter 2", 2, "TicTacToe, from a prompt to a checked game", "walkthrough",
       "Chapter two walks through the same game as a Claude Desktop session, in pictures. The chat frames are re-enacted, but every tool "
       "answer in them is LeanFM's real one, and every screenshot of LeanFM's viewer is the real viewer.\n\nThe first call is the "
       "introduction tool. It says what LeanFM is, the rule for writing requirements, and the calls to make next.")
make_scene("c2_chat", C2, "Chapter 2", "Ask for TicTacToe, and see its source", "a re-enacted chat; the tool's answer is real",
           "Asked for the game, Claude writes it as a protocol with its requirements, in one file. The check tool answers that it is "
           "playable. In the chat, LeanFM's viewer comes up inline, right under the tool call that drew it, with the requirements list "
           "ready to browse.",
           [("fig", "walk-chat-prompt"), ("fig", "walk-chat-inline")])
make_scene("c2_generated", C2, "Chapter 2", "Here come the generated diagrams", "the requirements, the diagram, simulated games",
           "Everything in this part is generated from the protocol. The requirements list names each requirement with its standing. "
           "Picking a row draws its protocol and opens the C T L it reduces to. The interaction diagram shows the rounds as one loop, at "
           "most five, and each choice names the role that decides.\n\nThen the simulator plays games from the protocol alone, and animates "
           "their events. No implementation exists yet. These are runs the specification allows.",
           [("fig", "walk-tree"), ("fig", "walk-diagram"), ("fig", "walk-animate")],
           boxes=[(80, 240, W - 80, 430), (80, 450, 950, H - 40), (970, 450, W - 80, H - 40)])
make_scene("c2_game", C2, "Chapter 2", "A small implementation, checked", "the referee's log against the protocol",
           "Then comes the code, kept small: TicTacToe in TypeScript, where the referee writes every protocol message to a log. O plays "
           "at random from a seed, so a game can be replayed. Played in a browser, X wins along the diagonal.\n\nLeanFM checks the "
           "referee's log against the protocol. Thirteen events, in one session, follow the protocol. Last, Claude is asked for a video "
           "of the whole walkthrough, made from the specification before any code exists.",
           [("fig", "walk-game"), ("out", "walk-conform", "in the book")], boxes=[(80, 240, W - 80, 820), (80, 860, W - 80, H - 40)])

C3 = "3 · Kiro and OpenSpec, checked"
opener("c3_open", C3, "Chapter 3", 3, "Kiro and OpenSpec, checked", "specs",
       "Chapter three meets teams where they already are. Kiro writes acceptance criteria in EARS, a constrained English. OpenSpec "
       "writes requirements and their changes in Markdown. Both lean on a model to review the prose, so their checks are probable, not "
       "certain.\n\nLeanFM reads the same files and decides what they settle, with no model involved. A wrong requirement comes back "
       "with the path that breaks it. The workflow runs from chat, to the book, to OpenSpec, to EARS, to LeanFM, to C T L, and only then "
       "to the implementation and the code.")
make_scene("c3_init", C3, "Chapter 3", "Starting a project", "like git init: one step, safe to repeat",
           "Adding LeanFM to a project is like starting a git repository. One tool answers a script, and never runs it. The script "
           "writes the files of a fresh project only where nothing is yet. Running it again keeps every file.\n\nThe project starts "
           "consistent. Its starter protocol is a request answered by a reply. Its OpenSpec has one scenario over that protocol, and its "
           "Kiro spec is exactly that scenario in EARS. Every project answers the same make targets, and each target names any program "
           "it needs before its first step.",
           [("out", "project-init", "in the book")])
make_scene("c3_kiro", C3, "Chapter 3", "Kiro specs", "WHEN is a feature, IF is a guarantee",
           "EARS has two sentence shapes. When a trigger, the system shall respond. If an unwanted event, then the system shall respond. "
           "That split is the preface's own rule. A when criterion is a feature, so it becomes strong implication. An if criterion is a "
           "guarantee, so it becomes weak implication.\n\nNothing in the translation is a model's judgement. A shall not is a "
           "prohibition. A criterion with a deadline, or one that names no message, stays sorry, and says why. A name that is no message "
           "of the protocol is a finding, and so is a ticked task whose criteria are not proved.",
           [("out", "kiro-check-shop", "in the book: the checkout example, with failures planted")])
make_scene("c3_seeing", C3, "Chapter 3", "Seeing a spec", "the counterexample, boxed on the diagram",
           "A stakeholder reads a picture faster than a log. So LeanFM draws what it decided. The protocol's own sequence diagram is "
           "tagged with each criterion on the messages it names, coloured by verdict, with the verdict also written in words.\n\n"
           "For a disproved criterion, the drawing boxes the rows of its counterexample and numbers them in order. The path is the one "
           "the checker found. A second drawing follows the work, from requirements, to criteria, to the tasks that name them.",
           [("fig", "req-kiro-cx"), ("fig", "req-kiro-trace")], split=0.55)
make_scene("c3_game", C3, "Chapter 3", "Requirements as a game", "could the system fix it, or does the world defeat it?",
           "A failing requirement raises a question: could the system fix it, or does the world defeat it? Name the roles that are the "
           "system, and LeanFM judges the criteria as a game. The system may choose which of its own messages it keeps. The other roles "
           "keep all of theirs.\n\nWhen the criteria cannot all hold, the answer names a smallest conflicting set. Here, if the shop "
           "always answers sold out, the customer can never pay, so the payment feature fails. A receipt for every payment is a conflict "
           "of one: the bank may decline whatever the shop does.",
           [("out", "kiro-game", "in the book"), ("fig", "req-game-fix")], split=0.5)
make_scene("c3_spectra", C3, "Chapter 3", "Spectra, for comparison", "a controller from boolean variables",
           "The chapter compares this with Spectra, which asks a similar question of a different kind of specification. In Spectra the "
           "system and environment are boolean variables changing in steps, and Spectra builds a controller when one exists.\n\nIn LeanFM "
           "the system is roles of a protocol choosing among their own messages. LeanFM names the conflict, says who defeats each "
           "criterion, draws the game on the protocol, and checks the running system's logs. Spectra synthesizes the controller, which "
           "LeanFM does not.",
           [("crop", "Spectra, for comparison", {"height": 330, "key": "c3-spectra", "tall": 8})])
make_scene("c3_openspec", C3, "Chapter 3", "OpenSpec projects", "what the files alone settle",
           "OpenSpec files have requirement headings, scenarios in given, when and then bullets, and changes that add, modify and remove "
           "requirements. LeanFM reports a requirement with no shall or must, one with no scenario, a change to a requirement that does "
           "not exist, two open changes touching the same requirement, and a ticked task with nothing behind it.\n\nGiven a protocol, it "
           "also decides every scenario. When T, then R, becomes leads to. A then that says not becomes a guarantee. The scenarios of open "
           "changes are decided too, so a proposal that contradicts the protocol is caught before it is archived.",
           [("out", "openspec-check", "in the book: six problems planted"), ("out", "openspec-scenarios", "in the book")])
make_scene("c3_ears", C3, "Chapter 3", "From OpenSpec to EARS, and terms", "the EARS a person reads is what LeanFM decides",
           "A response can be one of several messages, can have to come next, or can have to have come already. The chapter's table "
           "gives each shape its formula. And or should is never guessed. It stays sorry.\n\nBinding words to messages is the "
           "conversation the book asks for. A term file binds a phrase to a message. A step whose words name no message becomes a "
           "question, quoting the step. Finally, LeanFM writes the EARS from the OpenSpec itself, so the EARS a person reads is exactly "
           "what LeanFM decides, and every project keeps it current.",
           [("crop", "More than one message", {"height": 470, "key": "c3-more", "tall": 8})])

C4 = "4 · Global Types"
opener("c4_open", C4, "Part I · Chapter 4", 4, "Global Types", "global-types",
       "Part one is the protocol language. Chapter four introduces global types: one description of a conversation among named roles, "
       "written from no participant's point of view. Two protocols recur through the book, and each construct comes with the question it "
       "raises for the reduction to C T L.")
make_scene("c4_images", C4, "Chapter 4", "A request with two answers", "the Images protocol",
           "The smallest interesting protocol is a request with two possible answers. A browser asks for an image. The server returns it, "
           "or says it is not there.\n\nThe roles are declared first. A role is a part in the conversation, not a machine. Each message "
           "has a label, a sender and a receiver, and names a structure that says what it carries. The route and status say how it "
           "travels over HTTP. Cause says the answer answers that request. Choice offers alternatives, and the role that sends first in "
           "a branch makes the choice. A where clause says the image returned is the one asked for.",
           [("src", "ctl-images", "Images (a source)"), ("fig", "ctl-images")], split=0.45)
make_scene("c4_openapi", C4, "Chapter 4", "It is already an HTTP API", "OpenAPI, from the protocol",
           "The route and status lines make Images an HTTP interface, and LeanFM writes it in the standard everyone already reads: an "
           "Open A P I document for the server. Load it into any generator and you have stubs and a client.\n\nThe point of the book is "
           "what that document cannot say: that every request is answered, by exactly one of the two responses, and nothing else. The "
           "Open A P I document is the protocol's interface. The protocol is the interface plus the order. What a schema cannot say, "
           "such as a header telling the truth about the size, LeanFM still checks on every log.",
           [("out", "ctl-images-openapi", "in the book: the Server's OpenAPI document"), ("out", "ctl-images-size", "in the book: a lying Content-Length")], split=0.55)
make_scene("c4_placeorder", C4, "Chapter 4", "Three roles, nested choices, a secret", "PlaceOrder",
           "A purchase involves a client, a shop and a bank, and it can go wrong in two places. A choice sits inside a branch of another "
           "choice. A field whose name ends in secret marks a secret, so LeanFM can ask where secrets travel, for example whether a card "
           "number ever reaches a log. And a where clause relates two messages of one run: what the client pays is what the shop quoted.\n\n"
           "Not every message is HTTP. The shop's charge to the bank has no route. For those, LeanFM writes the message types as "
           "protobuf, with an envelope every log can carry.",
           [("fig", "ctl-placeorder")])
make_scene("c4_constructs", C4, "Chapter 4", "The constructs", "loops, bounded loops, parallel, sessions",
           "The rest of the language adds repetition, concurrency and composition. A loop repeats a body until a branch leaves it. A "
           "bounded loop repeats at most a number of times and then takes its otherwise block. LeanFM unrolls it as soon as it is read, "
           "so the counter becomes copies of the body: cheap to write, and, as a later chapter shows, expensive to name in C T L.\n\n"
           "Parallel runs branches whose messages interleave in any order. Sessions marks a block that may run any number of times beside "
           "the rest, like a lobby with many games at once.",
           [("fig", "pd-global-types-Poll"), ("fig", "pd-global-types-Retry"), ("fig", "pd-global-types-Both")], split=0.5)
make_scene("c4_include", C4, "Chapter 4", "Including one protocol in another", "a definition and a call",
           "Include assembles a protocol from smaller ones. Read it as a function definition and a call. The included protocol names "
           "its roles and the data it is given. The call passes roles by position, and passes data by naming a field of an earlier "
           "message, such as the session id a login minted.\n\nIt means exactly: paste the other protocol's body here, with those names "
           "replaced. LeanFM checks that claim by comparing the two, and checks the call the way a type checker checks a function call. "
           "Inside sessions, include is how one login places any number of orders, each its own session.",
           [("src", "ctl-include", "Site (a source)"), ("fig", "ctl-include"), ("out", "ctl-include-faithful", "in the book")], split=0.5)
make_scene("c4_runs", C4, "Chapter 4", "A protocol is a set of runs", "events, extensions, and the semantics",
           "An event is something one role does that no other role receives. It orders the conversation like a message. A protocol may "
           "also say what drives a choice, give branch probabilities, say how long a message takes, or promise deadlines. Those change "
           "the questions one can ask, not the order, and this book, which is about order, sets them aside.\n\nFormally, a global type "
           "is the set of its runs. A state is the part of the protocol still to be played. A step plays one message the rest allows "
           "next, and the session may stop where the rest can be empty.",
           [("crop", "A protocol is a set of runs", {"height": 260, "key": "c4-runs", "tall": 8})])

C5 = "5 · Projection and Well-Formedness"
opener("c5_open", C5, "Part I · Chapter 5", 5, "Projection and Well-Formedness", "projection",
       "Chapter five asks whether the roles can play a protocol at all. A global type is written from nobody's point of view, but each "
       "role sees only its own messages. Projection computes what each role must do. Well-formedness asks whether the roles, acting only "
       "on what they see, can together produce exactly the runs the global type allows.")
make_scene("c5_locals", C5, "Chapter 5", "Local types", "what each role sees of PlaceOrder",
           "Projecting PlaceOrder onto each role keeps that role's sends and receives. Each choice becomes a select, where the role "
           "decides, or an offer, where the role is told.\n\nThe bank's projection shows what projection is for. The bank takes no part in "
           "the sold out branch, so from its point of view the session may end without a word. The shop's projection is the only one "
           "with a select. We asked again today, and the check still reports nothing to fix.",
           [("out", "ctl-placeorder-locals", "in the book"),
            ("lines", "asked again during this capture: the Bank's projection",
             [ans("po_check")["verdict"] + ": " + ans("po_check")["reading"], ""] + ans("po_check")["projections"]["Bank"]["local"].splitlines())], split=0.55)
make_scene("c5_unplayable", C5, "Chapter 5", "What makes a protocol unplayable", "no one decides; someone cannot tell",
           "LeanFM refuses two kinds of protocol, and names the problem. In the first, no one decides. Two different roles start the "
           "branches of a choice, so both may act at once. They race, and the run may be in neither branch.\n\nIn the second, someone "
           "cannot tell. A role behaves differently in two branches but receives nothing that says which branch was taken, so it must "
           "guess. These are the knowledge of choice conditions of multiparty session types. A protocol that breaks them has no faithful "
           "implementation, so there is no point reducing it to C T L.",
           [("fig", "pd-projection-Race"), ("out", "ctl-race-issues", "in the book: a race"), ("out", "ctl-blind-issues", "in the book: a blind choice")], split=0.45)

C6 = "6 · Where Clauses, Identity and Logs"
opener("c6_open", C6, "Part I · Chapter 6", 6, "Where Clauses, Identity and Logs", "where-clauses",
       "Chapter six bridges the abstract protocol and the bytes a real system sends. Where clauses state the relations between field "
       "values that make a sequence of messages one conversation, and not a coincidence of labels. They do three jobs: data conditions, "
       "identity and correlation.")
make_scene("c6_data", C6, "Chapter 6", "Conditions on data", "the order is allowed; the data is not",
           "PlaceOrder requires that the payment equals the quote. Given a log, LeanFM replays it against the protocol and evaluates every "
           "where clause on the values the log carries. Here the client pays twelve against a quote of ten.\n\nThe order of the three "
           "messages is one the protocol allows. The data is not. So a where clause is a second, independent check on a run. The first asks "
           "whether the labels form a path of the protocol. The second asks whether the values along that path satisfy its conditions.",
           [("src", "ctl-where-log", "a log (a source)"), ("out", "ctl-where", "in the book")])
make_scene("c6_dependent", C6, "Chapter 6", "A bound from an earlier message", "a dependent bound, as a Lean type",
           "A where clause can bound one message by another. LeanFM's own viewer pages through a section the server just showed it. The "
           "page it asks for may not start past the end of what it was shown.\n\nLeanFM turns that into a Lean type indexed by the earlier "
           "message. Its constructor is private, so the only way to get one is the checking constructor beside it. A value of that type "
           "carries the proof of the bound, for every count. And because the wire carries raw pages, the server must be able to refuse a "
           "bad one, so the check demands a refusal branch. That rule found a forged callback in the OAuth example.",
           [("out", "dependent-types", "in the book: the generated Lean type"), ("out", "dependent-issues", "in the book")], split=0.6)
make_scene("c6_identity", C6, "Chapter 6", "Identity: telling sessions apart", "causes and marks, never coincidence",
           "A real log interleaves many sessions, and most logs do not say which session an event belongs to. LeanFM derives sessions "
           "from the protocol. A cause joins an answer to its request. Fields the protocol marks as identities join the events that carry "
           "the same value. Two events are never joined because their payloads happen to be equal.\n\nA field's type says what it does: "
           "fresh mints a new session id, link names an existing one, and header, path and query say where it travels on the wire.",
           [("src", "ctl-interleaved-log", "two requests interleaved (a source)"), ("out", "ctl-interleaved", "in the book")])
make_scene("c6_forkjoin", C6, "Chapter 6", "Sessions that fork and join", "GoServer: a person, a game, a seat",
           "GoServer is a multiplayer Go server in the repository. A person signs in, which mints a session. A game runs as a session of "
           "its own, a child of the person who made it. A seat belongs to both the person and the game, so it is a join.\n\nLeanFM reads "
           "that shape from the text alone, and checks a real log of two people playing. The log carries no session ids. LeanFM still "
           "finds the people's sessions, the game as a child, and every seat and move as a join.",
           [("fig", "pd-where-clauses-SeatP"), ("out", "ctl-goserver-conform", "in the book")], split=0.45)
make_scene("c6_labour", C6, "Chapter 6", "The division of labour", "CTL decides order; where clauses decide values",
           "Where clauses also carry the pointers a diagram draws. A message's previous message in its thread, and the request an answer "
           "repeats, are what put it in its place on the wire. With that pointer, where a message is in the protocol is read off the "
           "chain, never inferred from what happens later, and that turns checking from quadratic to linear.\n\nSo the labour divides. "
           "C T L decides the order of messages. Where clauses decide the values that implement that order. A run conforms when its "
           "labels form a path, and its values keep every condition along it.",
           [("crop", "The division of labour", {"height": 330, "key": "c6-labour", "tall": 8})])

C7 = "7 · Worked Example: Signing In over HTTP"
make_scene("c7_signin", C7, "Part I · Chapter 7", "Worked Example: Signing In over HTTP", "OAuth 2.0 with PKCE, as a session type",
           "Chapter seven writes a real flow: signing in with an identity provider, the OAuth authorization code flow with P K C E. In "
           "practice it is plain HTTP: three parties, a few routes, redirects the browser follows, and values that must come back "
           "unchanged.\n\nOne sign in is one session, keyed by the state value, because the start and the callback are separate requests. "
           "The password, the verifier and the token are secrets, so no condition reads them and no log carries them. Every failing "
           "request is answered over HTTP too, so no branch ends in silence.",
           [("fig", "oauth-signin")])
make_scene("c7_forged", C7, "Chapter 7", "A forged callback", "the forgery the state exists to stop",
           "A callback whose state is not the one the app sent is forged or replayed. That is the cross site request forgery the state "
           "exists to stop. Logged by the services, it does not conform.\n\nThe same check names a log that files the sign in under any "
           "other session, and an exchange of a code other than the one the callback brought.",
           [("src", "oauth-forged-log", "a forged callback, logged (a source)"), ("out", "oauth-forged", "in the book")])
make_scene("c7_generates", C7, "Chapter 7", "What it generates", "OpenAPI per actor, protobuf, and a Lean state machine",
           "From the one session type, LeanFM writes an Open A P I document for each actor that serves HTTP, the message types as "
           "protobuf, and a Lean module with every role's states. The app's callback shows HTTP as it is normally used: a get carries its "
           "fields as query parameters, two messages share one operation, and a redirect carries its message in the location URL.\n\n"
           "Some choices are not requirements: that every route is HTTPS, or how pending sign ins are kept. They go in a hand written "
           "implementation file, with their reasons.",
           [("out", "oauth-files", "in the book: what it writes"), ("out", "oauth-callback-openapi", "in the book: the callback")], split=0.45)

C8 = "8 · CTL, a Logic of the Future"
opener("c8_open", C8, "Part II · Chapter 8", 8, "CTL, a Logic of the Future", "checker-model",
       "Part two turns protocols into claims. Chapter eight explains C T L. Stand at one moment of a conversation. From here it can go on "
       "in several ways, and each of those in several more. A formula is a claim about that tree of futures, checked the way a regular "
       "expression is matched against text.\n\nAlmost all of it is two choices made together: some futures or all of them, and whether "
       "something eventually holds or always holds. Each pair is one word.")
make_scene("c8_states", C8, "Chapter 8", "Start from the protocol", "states, labels, merge",
           "LeanFM compiles a protocol in three steps. First, states. A protocol is a grammar, and like a parser LeanFM tracks what is "
           "left to play. The state machine falls out of the grammar. Second, labels. Each state remembers only the message that led to "
           "it, and whether the conversation may stop there. Those are the only two facts a formula can read. Third, merge. States nobody "
           "could tell apart become one typestate.\n\nFor Images that leaves four typestates, and LeanFM writes them out as a transition "
           "table, one rule per typestate.",
           [("fig", "ctl-images-ts"), ("out", "ctl-images-rules", "in the book: the transition table")], split=0.45)
make_scene("c8_table", C8, "Chapter 8", "Reading the table", "a pattern matcher, and more",
           "Read the table like code. It starts before any message. From the start, the request comes next and nothing else. After the "
           "request, an image or a not found comes next, and after either the conversation may stop.\n\nRead this way, the table is a "
           "pattern matcher over the event stream. Feed it a log one message at a time, and a message the row does not list is caught the "
           "moment it arrives. But it says more than a matcher can check. It says an image can come and a not found can come, which no "
           "single log shows. So the table is a behaviour: everything a system may do, with the choices open at every moment.",
           [("crop", "Reading the table", {"height": 400, "key": "c8-reading", "tall": 8})])
make_scene("c8_function", C8, "Chapter 8", "The whole language in one function", "until, under every or some",
           "The whole language is one recursive function under one of two quantifiers. A holds until b, and b does come, on every path or "
           "on some path. Over a finite list, every is the and of the mapped list, and some is the or. So the quantifier is a reducer, and "
           "the definition fits in a page of Lean.\n\nEvery other word is a short definition on top. Always p is: no future ever finds p "
           "false. Some always p is: not every future reaches not p. A tool unfolds any formula this way, all the way down.",
           [("crop", "The whole language in one function", {"height": 420, "key": "c8-function", "tall": 8})])
make_scene("c8_truth", C8, "Chapter 8", "Checking is filling in a truth table", "states down the side, formulas across the top",
           "To check formulas, write the protocol's states down the side and the formulas across the top, and fill in each cell. Each "
           "column follows from columns already filled in. The recursive columns need a loop. It starts with no states and grows: a "
           "state joins only when b holds there, or a holds and its steps lead into states that joined earlier. So every accepted state "
           "reaches b in finitely many steps.\n\nThe forevers need no loop of their own. They are untils under a negation.",
           [("out", "ctl-images-truth", "in the book: Images with six formulas")])
make_scene("c8_paths", C8, "Chapter 8", "Every check is a search for a path", "reach, and lasso",
           "Under the table, every question is a search for one path. A some claim holds when a witness exists. An every claim holds "
           "when no counterexample exists. Negation turns every every into a some.\n\nThe searches come in two shapes. Reach finds a "
           "finite path to a target state. Lasso finds a path into a loop that stays inside a set forever. So a checker is two searches "
           "run backwards over the state graph, plus negation. LeanFM's answers have the same shape: proved or disproved, with the witness "
           "or the counterexample as a path of messages.",
           [("crop", "Every check is a search for a path", {"height": 430, "key": "c8-paths", "tall": 8})])
make_scene("c8_realize", C8, "Chapter 8", "What a check means", "traces, inboxes, and deadlocks a buffer allows",
           "A log conforms when every trace in it is one the protocol allows. The same inclusion applies to a design. In a deployment, "
           "each actor has an inbox of a stated size. A size of zero means a send waits until it is taken. LeanFM explores every state a "
           "deployment can reach, and checks that every order of deliveries is one the protocol allows, and that nothing gets stuck.\n\n"
           "A buffer can make deadlocks a rendezvous rules out. Here one sender fills a one slot inbox first, and two roles wait for each "
           "other forever.",
           [("src", "ctl-realizable-jam", "Jam (a source)"), ("fig", "pd-checker-model-Jam"), ("out", "ctl-realizable-jam-answer", "in the book")], split=0.45)
make_scene("c8_bisim", C8, "Chapter 8", "Faithful implementations", "bisimilar systems satisfy the same formulas",
           "An implementation is faithful when it allows exactly what the protocol allows at every state, no move more and no move less. "
           "The textbook word is bisimilar. A theorem by Browne, Clarke and Grumberg says bisimilar states satisfy the same C T L "
           "formulas, and on finite systems the converse holds too.\n\nSo no formula can tell two bisimilar systems apart, and the best a "
           "translation into C T L can do is pin a protocol down up to bisimilarity. The transition table does exactly that, as the next "
           "chapter proves.",
           [("crop", "An implementation is faithful when it allows exactly", {"height": 330, "key": "c8-bisim"})])
make_scene("c8_signals", C8, "Chapter 8", "Claims over measurements", "the guinea pig cage",
           "Some requirements are about amounts, not messages. The author's guinea pigs stay home while the family travels. An Arduino "
           "reads the water bottle, the food bowl and the temperature, a dispenser says when it runs, and a webcam reports how much they "
           "move. The devices are a protocol like any other.\n\nTwo new kinds of word compare a reading with a number, and ask about a "
           "window of time. Each claim gets a margin at every reading: how far it is from failing, in the readings' own units.",
           [("fig", "sig-temp"), ("fig", "sig-food"), ("fig", "sig-water")], split=0.5)
make_scene("c8_signal_results", C8, "Chapter 8", "What the cage says", "margins, and a log that ends too soon",
           "The answers say what happened. The afternoon sun on day two took the cage over the limit by one point one degrees. The "
           "dispenser stuck once on day three. The bottle held, with seventy one millilitres to spare. The webcam claim fails only at the "
           "very last reading, and that is the log's fault: its window runs past the end, so the tool counts those moments rather than "
           "guess.\n\nChecking stays linear. Each word is one pass over the readings. These are the requirements signal temporal logic "
           "writes, in the same plain words.",
           [("out", "sig-results", "in the book"), ("fig", "sig-motion")], boxes=[(80, 240, W - 80, 560), (80, 600, W - 80, H - 40)])

C9 = "9 · Faithful CTL"
opener("c9_open", C9, "Part II · Chapter 9", 9, "Faithful CTL", "faithful-ctl",
       "Chapter nine turns a protocol into C T L formulas that say exactly what it allows. In each state, each next state is possible, "
       "and nothing else is. It proves that a system satisfies those formulas if and only if it is bisimilar to the protocol, which is the "
       "most any C T L can say.")
make_scene("c9_idea", C9, "Chapter 9", "The idea, on one request", "three lines of CTL after GetImage",
           "Stand just after the image request. Three things are true there. An image can come next, and then the conversation may stop. "
           "A not found can come next, and then it may stop. And whatever comes next is one of those two.\n\nThe first two rule out a "
           "server that cannot send one of the answers. The third rules out a server that sends anything else. Wrap that in an always, "
           "guarded by being just after the request, write one such rule per moment, add where it starts, and the rules say everything "
           "the protocol says.",
           [("crop", "The idea, on one request", {"height": 470, "key": "c9-idea", "tall": 8})])
make_scene("c9_typestates", C9, "Chapter 9", "Typestates and lookahead", "the bits a message would carry",
           "The hard part is naming a moment when the same message can be heard at two points that behave differently. A typestate is a "
           "state as far as anyone can tell. LeanFM finds them by splitting groups of states until nothing splits. The number of rounds "
           "that split something is the lookahead.\n\nAnother reading: a typestate is the message, plus the bits it would have to carry "
           "to say what may come next. In the retry protocol, ask and busy each need two bits: the try counter. Images needs none. Its "
           "names are its states.",
           [("fig", "ctl-retry-ts"), ("out", "ctl-retry-bits", "in the book")], split=0.62)
make_scene("c9_theorem", C9, "Chapter 9", "Faithful means the same moves", "the theorem, and nothing in CTL does better",
           "Each typestate gets a name: a formula true exactly at its states, built round by round like the groups. Every state satisfies "
           "its own name, and no state satisfies two names. The rules are then the transition table.\n\nThe theorem: a system satisfies "
           "the rules exactly when it has the protocol's moves at every state. And nothing in C T L does better. Every property of "
           "the protocol holds of every system that satisfies them. Today, LeanFM gave Images the same answer as the book: four typestates, "
           "lookahead zero, five rules.",
           [("crop", "Faithful means the same moves", {"height": 300, "above": 14, "key": "c9-theorem", "tall": 8}),
            ("lines", "asked again during this capture", [ans("images_rules")["reading"]] + [r["formula"] for r in ans("images_rules")["rules"]])], split=0.55)
make_scene("c9_buy", C9, "Chapter 9", "What the rules buy", "a property you never have to state",
           "PlaceOrder has ten typestates, computed rather than drawn. Because nothing does better than its rules, every property of the "
           "protocol is a consequence of eleven formulas. Every request is answered with a receipt, a decline or sold out. It holds of the "
           "protocol, so it holds of every system bisimilar to it, and need not be stated.\n\nRules a project adds, such as no refund "
           "before a charge, are stated in the same logic and checked against the same model.",
           [("fig", "ctl-placeorder-ts")])

C10 = "10 · Construct by Construct"
opener("c10_open", C10, "Part II · Chapter 10", 10, "Construct by Construct", "constructs",
       "Chapter ten takes the constructs one at a time. Every protocol has faithful rules, but what they cost depends on what the protocol "
       "is built from. One number tells: the lookahead. At zero, the last message says where the conversation is, and every rule is one "
       "transition row.")
make_scene("c10_table", C10, "Chapter 10", "What each construct adds", "measured by LeanFM",
           "A sequence adds one typestate per message. A choice adds one per branch, and a row naming every branch. A loop adds nothing "
           "beyond its body: the next round reuses the same typestates. A group adds nothing at all: brackets for people. A where clause "
           "adds nothing to the control.\n\nProperties are consequences, not extra axioms. If every request is answered in the protocol, it "
           "is answered in every system that obeys its rules. Nobody has to state it, test it or remember it.",
           [("out", "ctl-constructs", "in the book: each construct's smallest protocol")])
make_scene("c10_bounded", C10, "Chapter 10", "Bounded loops: a hidden counter", "paid for in lookahead",
           "A bounded loop is unrolled into one copy of its body per try, so it carries a counter the messages do not show. In retry, "
           "three typestates are reached by ask, one per try, and they differ only in what comes next. So retry has lookahead four.\n\n"
           "Written out as a tree, a name roughly doubles with each step. Written with shared parts, it grows by a few lines. The rule of "
           "thumb: a counter that counts to c costs a lookahead of about c. Putting the counter in the message makes the lookahead zero.",
           [("out", "ctl-retry-sizes", "in the book"), ("out", "ctl-retry-start-english", "in the book: a name, read out")], split=0.4)
make_scene("c10_parallel", C10, "Chapter 10", "Parallel composition", "a machine per thread, never the product",
           "Parallel starts threads. Each branch runs its own copy, and no branch can change what another may do next. So LeanFM gives "
           "each thread its own machine, and never builds one machine of every thread's position.\n\nTwo independent requests are three "
           "threads of two, three and three typestates. Played as one machine, the same protocol has thirteen, and lookahead one. GoServer "
           "played as one machine has thousands of typestates. As threads, it is fourteen machines, with eighty "
           "one in all.",
           [("fig", "ctl-parallel-ts"), ("crop", "Both is three threads of 2, 3 and 3 typestates", {"height": 250, "key": "c10-both"})], split=0.45)
make_scene("c10_theorem", C10, "Chapter 10", "From b branches to b plus one", "a theorem in Lean, and why shared state is different",
           "Can a protocol of several threads always end? Asked of the product, it costs t to the b states. Asked of each thread, it costs "
           "b times t, and the answer is the same: threads that share no state can always end together exactly when each can alone. LeanFM "
           "proves this in Lean, for any number of threads, by induction. GoServer's threads take seventy five milliseconds this way.\n\n"
           "The theorem says nothing about shared state. With a pool of b connections, b sessions are fine, and the next one waits forever. "
           "No check of b threads shows that, which is why shared state belongs in the implementation layer.",
           [("crop", "Can a protocol of several threads always end?", {"height": 420, "key": "c10-theorem"})])
make_scene("c10_sessions", C10, "Chapter 10", "Sessions, groups, determinism and prev", "a log splits back into runs",
           "A log of independent sessions follows their composition exactly when each session, pulled out by its identity, follows its own "
           "protocol. So the cost is the sum of the sessions, not their product.\n\nWhen typestates are deterministic, one message leads "
           "to one typestate, and that is what a previous message pointer provides on the wire. Then faithfulness is a single walk: pair "
           "each state of the candidate with the typestate it should be, and check each pair has the same label and moves. Each step is "
           "looked at once.",
           [("fig", "pd-constructs-Upload"), ("crop", "Sessions decompose a product", {"height": 300, "key": "c10-sessions", "tall": 8})], split=0.45)

C11 = "11 · Deciding It"
opener("c11_open", C11, "Part II · Chapter 11", 11, "Deciding It", "deciding",
       "Chapter eleven says how to check fast enough to use interactively on real protocols, and what it costs. There are two questions. "
       "Is a candidate faithful to a protocol? That never needs the formulas. And does a model satisfy a formula, including the large "
       "formulas faithful rules can be?")
make_scene("c11_refine", C11, "Chapter 11", "Faithfulness without formulas", "refinement, and the path to the difference",
           "LeanFM runs the splitting rounds over the protocol and the candidate side by side, as one graph. The candidate is faithful "
           "exactly when the two starts end in one group. Each round is one pass over the steps, so with a small lookahead it is a few "
           "linear passes.\n\nWhen they differ, LeanFM reports the path to the first difference. Here, a server that never answers not "
           "found. And the classic pair no comparison of traces can separate: choosing early, or choosing after the first message. Both "
           "produce the same traces, and C T L still tells them apart.",
           [("out", "ctl-images-no404", "in the book: never a 404"), ("out", "ctl-branching", "in the book: early or late")])
make_scene("c11_dag", C11, "Chapter 11", "Evaluating a CTL formula", "a DAG of distinct subformulas",
           "A formula is evaluated over a graph of its distinct parts, not a tree. Each distinct subformula is stored once, found through "
           "a hash table. Every word is rewritten into three temporal steps, some next, some until and all until, with not and and.\n\n"
           "Each truth set is a packed bit set. Some until works backwards from its target with a work list. All until counts, per state, "
           "the steps not yet known to lead in. Each subformula is evaluated once, in one pass over the model. Lean proves every one of the "
           "fourteen words exact through these six constructors.",
           [("crop", "Evaluating a CTL formula", {"height": 470, "key": "c11-eval", "tall": 8})])
make_scene("c11_atl", C11, "Chapter 11", "What a role can force, know, and must do", "strategies, knowledge, and breach",
           "A protocol is also a game. Can the shop make sure no card is charged, whatever the others do? We asked today: proved, by "
           "answering sold out. Can the shop make sure of a receipt? Disproved, because the bank may decline. With the bank on its side, "
           "proved.\n\nA role also acts on what it has seen. After a charge, the shop knows it: proved. And a protocol may mark a step as "
           "a breach, so permitted, forbidden and obliged say what honest runs may and must do. Each operator stays one pass, linear in the "
           "model times the formula.",
           [("crop", "What a role can force", {"height": 300, "key": "c11-atl", "tall": 8}),
            ("live", ["po_can_never", "po_can_receipt", "po_can_both", "po_knows"], "asked again during this capture")], split=0.48)
make_scene("c11_ratio", C11, "Chapter 11", "Linear, measured", "the ratio test",
           "The cost is an argument. This section is a measurement. Random formulas are checked over a fixed random model, across two "
           "orders of magnitude. Then comes the ratio test. Guess an order and divide each time by it. A guess that grows too slowly "
           "climbs. One that grows too fast falls. The right one stays flat.\n\nThe drift keeps its sign, so it says which side of the "
           "truth a wrong guess is on. The order found is n: linear. The same test holds with strategies and knowledge, for building the "
           "model, and for reading long protocols.",
           [("fig", "ctl-ratio-scatter"), ("fig", "ctl-ratio-test")], split=0.45)
make_scene("c11_corpus", C11, "Chapter 11", "The protocols LeanFM carries", "most have lookahead zero",
           "Across the protocols in the repository, most have lookahead zero: the last message names the typestate, and every rule has the "
           "one step shape. A bounded ride that counts dispatch attempts has lookahead six. Each thread counts as its own machine, and the "
           "last column is what the interleaved product would have. GoServer shows the difference most clearly.",
           [("out", "ctl-corpus", "in the book")])

C12 = "12 · Requirements and Implementations"
opener("c12_open", C12, "Part III · Chapter 12", 12, "Requirements and Implementations", "requirement-lists",
       "Part three puts the logic to work. A project has an actual list of requirements, and a similar list for each implementation. "
       "Both are lists of things that convert to C T L. An entry that does not convert yet says so, the way sorry does in a Lean proof. "
       "The chapter follows one small shop from requirements to an implementation.")
make_scene("c12_map", C12, "Chapter 12", "What is required", "a protocol, then a map of named requirements",
           "A requirements file says what is required in two ways. First by a protocol, message by message. Then by a map at the end that "
           "names every requirement and points at what it means: a protocol, a formula the protocol satisfies, a claim about measured "
           "values, or sorry.\n\nEach entry converts to C T L and is decided. Refunds within thirty days cannot convert: there is no refund "
           "message. Writing it as sorry keeps it on the list. A sorry is neither true nor false. In strict mode each one is an error.",
           [("src", "req-orders-map", "the requirements map (a source)"), ("out", "req-orders-explained", "in the book")], split=0.42)
make_scene("c12_reqcheck", C12, "Chapter 12", "The gate", "the requirements check, run during this capture",
           "One make target converts and decides every entry. A failing entry fails it. Each sorry is a warning. Possible should mean "
           "handled, so the gate also lists messages the protocol allows that no requirement names. For each, it offers the next step the "
           "protocol already proves, as EARS, ready to accept or correct. Nothing enters the map without the person.",
           [("lines", "the requirements check over examples/orders, run during this capture", ans("reqcheck")["lines"])])
make_scene("c12_assume", C12, "Chapter 12", "What every answer assumes", "dropping an assumption, and a plan",
           "Every answer begins by saying what it assumed: no message is lost, and no role crashes. An entry may drop one, for example by "
           "allowing the bank to crash. LeanFM then adds the crash steps to the model.\n\nSo the guarantee that a payment is answered is "
           "disproved once the bank may crash. We asked today, and the run is the same: the order, the quote, the payment, the charge, and "
           "the bank goes down for good. A plan of the shop's own, answering unknown after a deadline, makes it hold again.",
           [("crop", "What every answer assumes", {"height": 360, "key": "c12-assume", "tall": 8}),
            ("live", ["po_crash"], "asked again during this capture")], split=0.55)
make_scene("c12_sla", C12, "Chapter 12", "Service levels", "claims about measured values",
           "Most service levels are claims about measured values, not message order: throughput stays above a floor. A requirement may be "
           "such a claim. Alone it is sorry. An implementation answers it with samples, and the claim is decided over them. It can be "
           "tested, never proved, since one recorded run tests a claim but cannot prove it.\n\nAn implementation may instead name the "
           "program and the log it reads, so the derivation runs again with every check. LeanFM states its own throughput that way, over "
           "a fitted scalability curve rather than one noisy point.",
           [("crop", "Service levels", {"height": 380, "key": "c12-sla", "tall": 8})])
make_scene("c12_impl", C12, "Chapter 12", "An implementation", "evidence, its own CTL, and hints",
           "Some things belong in a specification but not in its requirements: behaviour no client can observe, and choices that are not "
           "behaviour at all, like the language or the database. They go in an implementation, which names the requirements it implements.\n\n"
           "The Go shop puts an A P I in front of a database the client never sees. Its block holds evidence for each requirement, a log "
           "that conforms or a test, its own C T L about the database, and hints for whoever writes the code. Refines decides every "
           "required formula again over the implementation's protocol.",
           [("fig", "req-shopimpl"), ("out", "req-orders-impl-explained", "in the book")], split=0.45)
make_scene("c12_deploy", C12, "Chapter 12", "Where it runs", "islands, datacenters, machines and interfaces",
           "Where each role runs is a fact about the implementation too. A deployment block places each role in a tree of islands, "
           "datacenters and machines, with the interfaces messages arrive on. Each interface has a scope, who may call it, and a kind, the "
           "stack it speaks.\n\nLean checks the block when the file compiles. A hostile link and a partition are not errors. They are what "
           "the implementation meets, reported for it to handle. A message no interface lets through is an error. Nothing in the protocol "
           "changes.",
           [("fig", "req-deployment"), ("out", "req-deployment-links", "in the book")], split=0.5)
make_scene("c12_standing", C12, "Chapter 12", "Proved, tested, conjectured, sorry, failing", "a test is some-always, a proof is always",
           "Every requirement has one of five standings. Proved, tested, conjectured, sorry and failing. A unit test is a run of a "
           "protocol between the test and the component, so the same test judges every implementation.\n\nThe two strongest standings are "
           "two C T L claims. A test of p shows some always p: there is a run where p held throughout. A Lean proof shows always p: on every "
           "run. That is the whole difference. A conjecture names the assumption it rests on, such as a hash that cannot be forged.",
           [("crop", "Every requirement has one of five standings, strongest first:", {"height": 300, "key": "c12-standing"}),
            ("out", "run-judgements", "in the book: one run gives four values")], split=0.5)
make_scene("c12_lean", C12, "Chapter 12", "Proved by Lean", "theorems about the checker and the server",
           "A Lean theorem shows a property of the code for every input, and Lean's kernel checks it. An implementation may name a "
           "theorem as evidence, and the build records which axioms each rests on. A theorem resting on sorry is failing.\n\nThe "
           "translation from words to C T L is held to its promises this way: a forbidding response is always a guarantee, may is never "
           "read as shall. The checker LeanFM runs is proved exact on every finite model. And a cut search never proves: a check that stopped "
           "at a bound decided nothing, and Lean proves the tool says so.",
           [("crop", "Proved by Lean", {"height": 420, "key": "c12-lean", "tall": 8})])
make_scene("c12_pure", C12, "Chapter 12", "Submitted logic never runs as code", "pure and read-only, checked on the built program",
           "Submitted logic never runs as code. Lean's types help here. A function with no input or output in its type cannot read a file, "
           "the clock or the network, unless it takes one of Lean's ways out. A make target walks everything a function can reach in the "
           "built program and fails on any way out.\n\nThe same walk shows the MCP server is read only: everything a request can reach passes, "
           "with two stated reasons. Checking one of them found a crash in a parser, now fixed by using Lean's forms without antiquotations.",
           [("crop", "Submitted logic never runs as code", {"height": 400, "key": "c12-pure", "tall": 8})])
make_scene("c12_own", C12, "Chapter 12", "LeanFM's own lists, and an API's grammar", "LeanFM is specified the same way",
           "LeanFM is specified the same way, and its own requirements stand on real runs of the current build. A test drives the MCP "
           "server as any client would, and opens LeanFM's viewer in a headless browser. Those logs are the evidence.\n\nThe rule share "
           "memory by communicating goes down to the order in which an A P I may be called. The A P I's grammar is a session type, and a "
           "protocol that calls it says it follows it. LeanFM's own host follows M C P's grammar: initialize first, then the tool list, "
           "then calls each answered, and goodbye last.",
           [("out", "req-leanfm-summary", "in the book"), ("crop", "Following an API's grammar", {"height": 280, "key": "c12-grammar", "tall": 8})])

C13 = "13 · Below the Protocol: TLA+ vs Lean"
opener("c13_open", C13, "Part III · Chapter 13", 13, "Below the Protocol: TLA+ vs Lean", "bottom-layer",
       "Chapter thirteen goes below the protocol. A protocol says which messages may arrive and in what order. It says nothing about "
       "what a role does with a message once it has it. Each role handles one message at a time, so nothing interleaves inside the "
       "handler, and what is left is a function. This is the layer where T L A plus is usually used. The chapter writes one such function "
       "in both.")
make_scene("c13_go", C13, "Chapter 13", "One move of Go, in words", "five steps, any number of players",
           "The example is one move of Go for any number of players, from GoServer. The board has a border ring, so every point has four "
           "neighbours. A move goes in five steps. A temporary stone is placed. Each neighbouring group of another player is searched on "
           "a scratch board. Only when all four are checked are the dead groups removed. The stone takes our colour. And if nothing died "
           "and our own group has no liberty, it is removed: suicide.\n\nMarking before removing matters. With three players, two dying "
           "groups can touch, and removing one first would let the other live.",
           [("crop", "One move of Go, in words", {"height": 470, "key": "c13-go", "tall": 8})])
make_scene("c13_tla", C13, "Chapter 13", "The move in TLA+, and in Lean", "primed variables, or an ordinary value",
           "T L A plus describes a step as a formula over the state before and after. A primed variable is its value after, and what does "
           "not change must be listed as unchanged. Sets make marking before removing natural.\n\nLean writes the state as an ordinary "
           "value, so a step is a function and nothing needs a prime. The cell type names every colour a point can hold, so a stone of a "
           "player who does not exist cannot be written. T L C run on the T L A plus file finds six hundred and twelve distinct states, "
           "the same as the positions Lean expands: evidence, not a proof.",
           [("crop", "The move in TLA+", {"height": 420, "above": 14, "key": "c13-tla", "tall": 8}),
            ("crop", "from projects/GoServer/spec/Board.lean inductive Cell", {"height": 330, "above": 16, "key": "c13-lean"})])
make_scene("c13_laws", C13, "Chapter 13", "What Lean adds: laws and refinement", "four laws proved, five tested",
           "Lean proves four facts for every board size and number of players. A stone cannot go on an occupied point. A pass keeps the "
           "board. A move gives one position, never two. And every legal move gives a position. That last one rules out a rule set where "
           "nothing can be played, the function level form of possibly.\n\nRefinement, the deepest idea of T L A plus, is an ordinary "
           "structure of three facts in Lean. Five more laws need the search itself. They are checked on every case of small boards, so "
           "they stand tested, and beyond those sizes they are a stated conjecture.",
           [("crop", "What Lean adds: laws and refinement", {"height": 440, "key": "c13-laws", "tall": 8})])
make_scene("c13_explore", C13, "Chapter 13", "Exploring the handler, as TLC does", "and the handler in TLA+'s words",
           "T L C starts from an initial state, applies every next step, and checks the invariant. LeanFM's handler explorer does the same "
           "for one handler, from the empty two by two board, with a constraint like T L C's. It reaches six hundred and eighty positions, "
           "none invalid, and both replies occur.\n\nLeanFM's handler library gives a pure handler T L A plus's words: an enabling "
           "condition and a next state, actions joined in order, and a refusal that keeps the state. It proves once that a handler took "
           "its step, or kept the state and refused.",
           [("crop", "Exploring the handler, as TLC does", {"height": 400, "key": "c13-explore", "tall": 8})])
make_scene("c13_side", C13, "Chapter 13", "Side by side, and why the bottom stays small", "one function per message",
           "The two say the same things. LeanFM chooses Lean because its specification is also a program and a mathematical object, so "
           "the same file is run on small cases, proved about for every case, and read by LeanFM's other tools. What T L A plus has is "
           "T L C, which finds a bounded counterexample sooner.\n\nThe row that matters is the whole system. In T L A plus, the next "
           "step of a concurrent system is a choice over every thread, tried in every order, and that is where cost explodes. Here each "
           "role owns its state, so the bottom is one function per message, and the protocol above orders them in linear time.",
           [("crop", "Side by side", {"height": 470, "key": "c13-side", "tall": 8})])

C14 = "14 · Asking LeanFM"
opener("c14_open", C14, "Part IV · Chapter 14", 14, "Asking LeanFM", "mcp-tools",
       "Part four is the LeanFM server. Everything so far is available to an agent through it, over the Model Context Protocol. Chapter "
       "fourteen connects Claude and asks the book's questions as an agent does. A conversation has a fixed shape. The person describes "
       "what the software must do. The agent writes a protocol and checks it. LeanFM answers with verdicts, paths and diagrams. Only after "
       "the protocol says what was meant is code written.")
make_scene("c14_tools", C14, "Chapter 14", "The tools", "every tool the server lists",
           "The session tools take a protocol as text, as an example the server carries, or as a project file. The logic tools take a "
           "task, a draft of states and transitions. The first call on any new protocol is the check: projection and well formedness. "
           "Then a formula is decided over the checker model. A property that does not hold comes back with the path that breaks it.",
           [("out", "ctl-mcp-tools", "in the book")])
make_scene("c14_ask", C14, "Chapter 14", "Does a property hold? What should I ask?", "suggested properties, each decided",
           "Every image request is answered: proved, in the book and again today. Without a formula, LeanFM builds properties from the "
           "protocol and decides each. For PlaceOrder it suggests twelve, and proves ten.\n\nThe two disproved ones are informative. Some "
           "session can run forever is false, which is what was wanted. No secret is ever sent is false, because the card number goes to "
           "the shop and the bank. A project that must keep it from a log states that rule instead. A suggestion is a question, not a rule.",
           [("live", ["images_answered"], "asked again during this capture: every image request is answered"),
            ("lines", "asked again during this capture: suggestions for PlaceOrder",
             [ans("po_suggest")["reading"]] + [f"{s['verdict']}: {s['name']}" for s in ans("po_suggest")["suggestions"]])],
           boxes=[(80, 240, W - 80, 430), (80, 470, W - 80, H - 40)])
make_scene("c14_more", C14, "Chapter 14", "Faithfulness, next steps, logs, interfaces", "one tool per question",
           "Other tools answer other questions. The faithful rules, with typestates and lookahead. Whether an implementation is faithful, "
           "as one bisimulation check that names where it fails. What may happen next in a session, which is what a server uses to accept "
           "a message. Whether a log follows the protocol. And the Open A P I document a role implies.\n\nEvery bound that can stop the "
           "work is a named limit. A limit is a warning, not a wall: the answer names it and says how to raise it, for that call only.",
           [("out", "ctl-mcp-next", "in the book: what may happen next"), ("out", "ctl-mcp-limits-low", "in the book: a limit set absurdly low")])
make_scene("c14_money", C14, "Chapter 14", "How much money did we make?", "a small sandboxed Lisp",
           "A chart is only as good as the numbers under it, so the numbers come from a program that runs, not a sentence that describes "
           "them. The program is a small Lisp with exact fractions, so a refund rate of one in three is exactly one third. Over the shop's "
           "run of three orders, two paid and one refunded, it computes the money and draws it.\n\nThe language is sandboxed. A loop runs "
           "into a tick budget, recursion into a depth bound, numbers into a size bound, and division by zero is refused. Each hazard is "
           "named, with its control and its test.",
           [("out", "run-shop-outputs", "in the book"), ("fig", "run-shop-pie")], split=0.55)

C15 = "15 · Arguing in Diagrams"
opener("c15_open", C15, "Part IV · Chapter 15", 15, "Arguing in Diagrams", "protocol-view",
       "Chapter fifteen is about the view LeanFM shows while a specification is argued. The agent proposes a protocol, the person points "
       "at a part and says what is wrong, and the agent changes it. Pointing needs pictures, and the pictures need names that can be "
       "said back.")
make_scene("c15_view", C15, "Chapter 15", "The protocol view, and numbered diagrams", "go back to diagram 22",
           "The view puts the protocol text on the left and LeanFM's sequence diagram of the selected part on the right. The keyboard "
           "moves through the protocol's structure. A small circle marks a message no requirement names yet, and selecting it shows the "
           "question to ask.\n\nEvery drawing is numbered, so a person can say: go back to diagram twenty two, there needs to be an error "
           "handling case. A number always names the same part, found again by the path of labels down to it, so edits elsewhere never lose "
           "it.",
           [("crop", "The protocol view puts the global session", {"height": 300, "key": "c15-view"}),
            ("crop", "Every drawing the view shows is a numbered diagram.", {"height": 300, "key": "c15-numbers"})])
make_scene("c15_runs", C15, "Chapter 15", "Possible, simulated, actual", "queues, probabilities and service times",
           "A switch chooses what the view shows: what the protocol allows, a simulated run, or the recorded log. A run's performance "
           "follows from three parameters: each role's queue size, the choices' probabilities, and each message's service time. From those "
           "LeanFM derives capacity, the limiting role, waits, latency and throughput, and draws the timeline and the load curve.\n\n"
           "Service times can be measured instead. Measured from LeanFM's own log, the disk, not the server, limits its capacity. A guessed "
           "two milliseconds would have hidden that.",
           [("fig", "gallery-timeline"), ("fig", "gallery-curve")], split=0.6)
make_scene("c15_deadline", C15, "Chapter 15", "Every eventually has a deadline", "and a spec video",
           "A message that names a cause says the answer eventually follows, and every eventually has a deadline. LeanFM measures each "
           "pair's latency in the run, and gives it the deadline an obligation declares, or proposes the run's own ninety fifth "
           "percentile. A latency is never measured across two clocks.\n\nA specification can also be shown before any code exists. A make "
           "target records the protocol view of a file, its blocks, its verdicts, its open questions and a simulated run, as a video for "
           "the person and the agent about to write the code. It is never published.",
           [("crop", "Every eventually has a deadline", {"height": 420, "key": "c15-deadline", "tall": 8})])

C16 = "16 · Case Studies"
opener("c16_open", C16, "Part IV · Chapter 16", 16, "Case Studies", "case-studies",
       "Chapter sixteen shows the reduction on three systems nobody wrote to be small: a multiplayer game server, a file store replicated "
       "across islands that may be cut off for a day, and LeanFM's own M C P protocol.")
make_scene("c16_go", C16, "Chapter 16", "GoServer: sessions that fork and join", "threads, not products",
           "Played as one machine, GoServer has tens of thousands of checker nodes and thousands of typestates. Almost all of it is "
           "interleaving. As fourteen threads it is a few hundred nodes and eighty one typestates, every one deterministic.\n\n"
           "A real log of two people signing in, one creating a game, both taking seats and moving, has twenty four events and no session "
           "ids. Seven sessions are derived, and the log conforms. A copy whose refused sign in falls through to the room is caught, with "
           "the path to the difference.",
           [("crop", "GoServer: sessions that fork and join", {"height": 470, "key": "c16-go", "tall": 8})])
make_scene("c16_islands", C16, "Chapter 16", "IslandUploads: where the hidden state is", "a prev pointer removes the lookahead",
           "IslandUploads stores files on islands that keep accepting writes while partitioned, and replicate once healed. Its request and "
           "response protocols are small. Its architecture models are not: lookahead reaches five and six, and the rules written as trees "
           "total about six billion nodes. The messages do not say what they carry.\n\nThe experiments measured each remedy. Payload "
           "fields shorten the lookahead but cannot remove it. A previous message pointer removes it: every rule becomes one step, and "
           "faithfulness is a single walk. That is the design lesson of the book in one table.",
           [("crop", "What each message carries", {"height": 160, "key": "c16-table", "above": 30}),
            ("crop", "IslandUploads: where the hidden state is", {"height": 300, "key": "c16-islands", "tall": 8})],
           boxes=[(80, 240, W - 80, 560), (80, 600, W - 80, H - 40)])
make_scene("c16_self", C16, "Chapter 16", "LeanFM's own protocol", "the tool tested on its own protocol",
           "LeanFM is developed with LeanFM, and its own M C P protocol is the first thing its tools are tested on: an agent, its host, the "
           "view, the server and the disk. Every one of its faithful rules is proved over the protocol. Over more than a hundred broken "
           "copies of its graph, the walk says faithful exactly when the checker proves every rule, and the walk and the refinement agree "
           "on every copy. The book's results are checked against each other, on the protocol of the tool that checks them.",
           [("out", "ctl-leanfm-self", "in the book")])

C17 = "17 · Gallery"
opener("c17_open", C17, "Part IV · Chapter 17", 17, "Gallery", "gallery",
       "Chapter seventeen shows every kind of picture LeanFM draws, each beside its source and the call that draws it. Every picture is "
       "drawn from LeanFM's own specification, or from a recorded run of LeanFM's own conversation.")
make_scene("c17_three", C17, "Chapter 17", "One protocol, three pictures", "interaction diagram, state machine, decision process",
           "One protocol file gives more than one picture. Here is how a LeanFM server starts. The interaction diagram shows the roles as "
           "lifelines and each message as an arrow. The same file gives each role's state machine, each box named by what just happened. "
           "And the decision diagram draws each step with its probability, its clock and its obligation.",
           [("fig", "gallery-diagram"), ("fig", "gallery-machine"), ("fig", "gallery-mdp")],
           boxes=[(80, 240, 900, H - 40), (940, 240, 1400, H - 40), (1440, 240, W - 80, H - 40)])
make_scene("c17_charts", C17, "Chapter 17", "Charts from a run", "one program, six kinds of chart",
           "One small program draws six kinds of chart from one recorded run of LeanFM's own viewer: a pie of answer time by request, "
           "messages so far, a histogram of latency, a scatter of latency against time, a stacked chart, and a Gantt chart of each answer "
           "from its request. A Gantt chart suits C T L well: each bar is a span between two events, and a requirement such as leads to "
           "names exactly such a pair.",
           [("fig", "gallery-pie"), ("fig", "gallery-histogram"), ("fig", "gallery-gantt")], split=0.4)
make_scene("c17_usl", C17, "Chapter 17", "Throughput by load", "the Universal Scalability Law, fitted",
           "A service gets faster with more calls at once only up to a point. Then calls wait on each other, and past that they slow each "
           "other down. The universal scalability law says how. LeanFM's own server was sent check calls from one to forty eight clients "
           "at once, and the law was fitted to its own events.\n\nThe clients saw less than the server's spans allow, because the time that "
           "bounds them lies outside the span. A curve is only as good as the boundary of the events it is read from, and a service level "
           "written over it must name that boundary.",
           [("fig", "gallery-usl")])

CA = "Appendix A · Reference"
opener("ca_open", CA, "Appendix A", "A", "Reference", "reference",
       "The appendix collects the reference tables: every form of protocol text, every formula in J S O N and in s expressions, and the "
       "tool calls the book uses. It ends with how LeanFM's own code is arranged.", sub="the appendix's sections, as the book titles them")
make_scene("ca_code", CA, "Appendix A", "How LeanFM's own code is arranged", "drawn from its import graph",
           "LeanFM's code is drawn from its import graph, the way a protocol is drawn from its text. Modules group into families, and each "
           "row is a level: a family imports only families below it, so reading upward is the order the code can be understood, tested or "
           "moved. A make target fails if a cycle appears, and there are none. Colours mark layers, and no import points from a layer to a "
           "later one, so the checker never reads LeanFM's own specification.",
           [("fig", "structure-shape")])

END = "Closing"
make_scene("closing", END, "the book in an hour", "What the book asks of you", "argue, specify, check, then build",
           "That is the book. Write what a system must do as protocols and claims. Features with strong implication, guarantees with weak "
           "implication. Let a model write the protocols and the code, and let LeanFM check every step, so nothing it writes has to be "
           "trusted. Keep each conversation separate and share memory by communicating, so checking stays linear. And when something "
           "cannot be stated yet, call it sorry, and keep it on the list.",
           [("crop", "Features need strong implication. Security guarantees need weak implication.", {"height": 420, "after": 1, "above": 14, "key": "pre-impl"}),
            ("crop", "Share memory by communicating. It is not a style; it is the cost of checking.", {"height": 440, "after": 1, "above": 14, "key": "pre-costs"})])


def refs(p):
    """The references card, in two columns: the book is the episode."""
    ep = json.load(open(os.path.join(D, "episode.json")))
    import channel
    secs, bib = channel.book_sections(), channel.bibliography()
    img, d = base("references", "References", "every chapter of the book, the code shown, and the works cited")
    y = 250; d.text((80, y), "The book", font=F(B, 30), fill=AMBER); y += 44
    col = [secs[s] for s in ep["book"]]
    half = (len(col) + 1) // 2
    for k, t in enumerate(col):
        x = 110 if k < half else 990
        d.text((x, y + (k % half) * 31), "· " + t, font=F(R, 24), fill=TEXT)
    y += half * 31 + 14
    d.text((80, y), "Code shown", font=F(B, 30), fill=AMBER); y += 42
    y = wrap(d, 110, y, "  ·  ".join(ep["code"]), F(M, 21), W - 220, TEXT, 4) + 8
    d.text((80, y), "Bibliography", font=F(B, 30), fill=AMBER); y += 42
    for k in ep["bibliography"]:
        y = wrap(d, 110, y, "· " + channel.cite(bib[k]), F(R, 21), W - 220, TEXT, 4)
    links(d, max(y + 10, H - 170)); img.save(p)


scene("references", "The book's chapters, the code shown, and the works cited are listed here, and in the description.\n\n"
      "The source is on GitHub, and the book is linked below.", chapter="References")(refs)

assemble(OUT, WORK)
