"""Lean over TLA+: search becomes proof (selfhost.video.search-to-proof). PaxosKV's voting written in
TLA+ and in Lean, TLC and Lean's search counting the same states, the counts growing with every
acceptor and ballot, Houdini picking the invariant, the assistant's first draft and Lean's errors,
and the proof that covers every size. Every line, number and chart point comes from
data/capture.json, which capture.py saved from real runs. Writes search-to-proof.mp4.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "search-to-proof.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
TLA, LEAN, RUNS, HOU = CAP["tla"], CAP["lean"], CAP["runs"], CAP["houdini"]
BOTH = [r for r in RUNS if r["lean"] and not r["lean"]["limited"]]
BIG = max(RUNS, key=lambda r: r["distinct"])
LIMITED = next(r for r in RUNS if r["lean"] and r["lean"]["limited"])
FIRST, PROOF_MS = RUNS[0], CAP["final"]["proof_ms"]
NERR = len(CAP["draft"]["errors"])
CTI = next(d for d in HOU[1]["dropped"] if d.startswith("dropped Agreement"))


def inst(r):
    return f"{r['n']} acceptors, {r['b']} ballots, {r['v']} values"


def num(x):
    return f"{x:,}"


ONES = "zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen".split()
TENS = "_ _ twenty thirty forty fifty sixty seventy eighty ninety".split()


def words(n):
    """A whole number as the narrator should say it."""
    if n < 20:
        return ONES[n]
    if n < 100:
        return TENS[n // 10] + ("" if n % 10 == 0 else "-" + ONES[n % 10])
    if n < 1000:
        return ONES[n // 100] + " hundred" + ("" if n % 100 == 0 else " " + words(n % 100))
    for size, name in ((10 ** 6, "million"), (1000, "thousand")):
        if n >= size:
            return words(n // size) + " " + name + ("" if n % size == 0 else " " + words(n % size))


def about(n):
    """A count over a million as the narrator says it: rounded down to a tenth, with "more than"; the
    screen shows it exactly."""
    if n < 10 ** 6:
        return words(n)
    m, tenth = divmod(n // 100000, 10)
    return f"more than {words(m)} point {ONES[tenth]} million"


def said_secs(ms):
    """A time as the narrator should say it."""
    if ms < 1000:
        return f"{words(ms)} milliseconds"
    whole, tenth = divmod(round(ms / 100), 10)
    return f"{words(whole)} point {ONES[tenth]} seconds"


def secs(ms):
    return f"{ms / 1000:.1f} seconds" if ms >= 1000 else f"{ms} milliseconds"


def short(ms):
    return f"{ms / 1000:.1f} s" if ms >= 1000 else f"{ms} ms"


def code(d, x, y, w, h, head, lines, size=24):
    """Source text in the double rule: comments muted, the rest one colour."""
    d.rectangle([x, y, x + w, y + h], fill=CARD)
    d.rectangle([x, y, x + w, y + h], outline=(128, 128, 128), width=2)
    d.rectangle([x - 5, y - 5, x + w + 5, y + h + 5], outline=(128, 128, 128), width=2)
    d.text((x + 20, y + 14), head, font=F(M, 22), fill=BLUE)
    f = F(M, size); lh = int(size * 1.36); yy = y + 54; cw = d.textlength("M", font=f); room = int((w - 40) / cw) - 2
    for line in lines:
        fill = MUTED if line.lstrip().startswith(("--", "/-", "\\*")) else TEXT
        for k in range(0, max(1, len(line)), room):
            if yy + lh > y + h - 8:
                sys.exit(f"{head}: {len(lines)} lines do not fit at size {size}")
            d.text((x + 20 + (0 if k == 0 else 2 * cw), yy), line[k:k + room], font=f, fill=fill); yy += lh


def bullets(d, x, y, items, size=32, w=None):
    for it in items:
        d.text((x, y), "·", font=F(B, size), fill=AMBER)
        y = wrap(d, x + 34, y, it, F(R, size), (w or W - 2 * x) - 34, TEXT, 8) + 10
    return y


def state(key):
    """A state key (maxBal:votes by ballot, per acceptor) read aloud on screen."""
    out = []
    for k, part in enumerate(key.split(";")):
        mb, vs = part.split(":")
        votes = ", ".join(f"ballot {b}: {v}" for b, v in enumerate(vs.split(",")) if v != "-") or "no votes"
        out.append(f"acceptor {k}: maxBal {mb}, {votes}")
    return out


@scene("title", "Synthetic, but sound. A deep voice, and real proofs.\n\nEpisode four: search becomes proof.\n\nLean over TLA plus. A model checker like TLC lists every state of one small instance, and the count "
       "multiplies with every acceptor and every ballot. A proof covers every instance at once, and Lean checks it."
       "\n\nProofs used to be the expensive part. Here an assistant, Claude, writes them, and Lean judges every line."
       "\n\nThe example is the voting at the heart of Paxos, and every number comes from a real run of the tools.")
def _(p):
    img, d = base("Synthetic, but sound · 04", "Lean over TLA+: search becomes proof", "Paxos voting, searched as TLC does, then proved for every size")
    y = 270
    for k, item in enumerate(["One model, in TLA+ and in Lean", "TLC and Lean count the same states",
                              "The counts explode", "Search is always possible; trimming is the problem", "Houdini picks the invariant from the search",
                              "Lean states what must be proved", "Claude drafts, Lean judges",
                              "One proof for every size", "What is not covered"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 50
    links(d, max(y + 30, 760)); img.save(p)


@scene("tla", "Here is the model as TLA plus writes it. Each acceptor has the highest ballot it has heard of, its max ballot, "
       "and its vote at each ballot.\n\nPromise raises it. Vote stores a vote, but only for a value that is safe: "
       "at every earlier ballot, a majority voted that value or never will.\n\nA value is chosen when a majority voted for it.",
       chapter="The model in TLA+")
def _(p):
    img, d = base("1 · projects/PaxosKV/spec/tla/Voting.tla", "Paxos voting, as TLA+ writes it", "Init, Promise, Vote, Next")
    code(d, 80, 240, 880, 790, "Voting.tla", TLA["Init =="] + [""] + TLA["Good"] + [""] + TLA["Promise(a, b) =="], 26)
    code(d, 1000, 240, W - 1080, 790, "Voting.tla", TLA["Vote(a, b, v) =="] + [""] + TLA["Next =="] + [""] + TLA["ChosenAt(b, v) =="], 26)
    img.save(p)


@scene("lean", "And here is the same model in Lean. The state is a structure with the same two fields."
       "\n\nPromise and vote are functions, each with a guard, and Next is a relation with one case per action."
       "\n\nThese are the definitions the proof is about, and the same ones the search runs.", chapter="The model in Lean")
def _(p):
    img, d = base("2 · projects/PaxosKV/spec/Voting.lean", "The same model, in Lean", "a structure, two actions, their guards, Next")
    code(d, 80, 240, 880, 790, "Voting.lean", LEAN["structure St"] + [""] + LEAN["def promise"] + [""] + LEAN["def canPromise"]
         + [""] + LEAN["inductive Next"], 25)
    code(d, 1000, 240, W - 1080, 790, "Voting.lean", LEAN["def vote"] + [""] + LEAN["def canVote"] + [""] + LEAN["def safeAt"], 25)
    img.save(p)


@scene("same", f"TLC ran on the TLA plus file just now, and Lean's search ran on the Lean model."
       f"\n\nOn every instance, both find the same number of distinct states: {words(FIRST['distinct'])} for the smallest."
       f"\n\nAnd TLC's generated count is always Lean's transitions plus one, the initial state."
       f"\n\nSo the two files are the same model, and the search is the same search.", chapter="The same states")
def _(p):
    img, d = base("3 · TLC 2.19 and LeanFM.Inductive.explore", "Two searches, one count", "run during the capture; Agreement holds in every state")
    rows = [f"{'instance':<34}{'TLC distinct':>14}{'Lean states':>14}{'TLC generated':>16}{'Lean transitions':>19}"]
    for r in BOTH:
        rows.append(f"{inst(r):<34}{num(r['distinct']):>14}{num(r['lean']['states']):>14}{num(r['generated']):>16}"
                    f"{num(r['lean']['transitions']):>19}")
    tool_out(d, 80, 250, W - 160, 470, "java -jar tla2tools.jar -deadlock Voting.tla   ·   voting-search", rows, 25, plain=True)
    d.text((80, 780), "TLC distinct states = Lean states", font=F(B, 36), fill=GREEN)
    d.text((80, 840), "TLC generated states = Lean transitions + 1 (the initial state)", font=F(B, 36), fill=GREEN)
    d.text((80, 920), "checked by the capture on every row; it stops if one differs", font=F(R, 28), fill=MUTED)
    img.save(p)


@scene("explode", f"Now make the instance bigger. Three acceptors and two ballots is {words(FIRST['distinct'])} states."
       f"\n\nEach extra ballot or acceptor multiplies the count by about ten."
       f"\n\nAt {inst(BIG)}, TLC lists {about(BIG['distinct'])} states in {said_secs(BIG['ms'])}. "
       f"Lean's search stopped at its limit of three hundred thousand there."
       f"\n\nAnd still, every one of these runs covers only its own small instance.", chapter="The explosion")
def _(p):
    img, d = base("4 · distinct states", "Each acceptor and ballot multiplies the states", "TLC's counts, log scale; time beside each bar")
    rs = sorted(RUNS, key=lambda r: r["distinct"])
    top = math.log10(max(r["distinct"] for r in rs)) * 1.05
    x0, y0, bw, gap = 560, 260, W - 560 - 400, 22
    bh = (H - 330 - y0) // len(rs) - gap
    for k, r in enumerate(rs):
        y = y0 + k * (bh + gap)
        d.text((80, y + bh // 2 - 16), inst(r), font=F(R, 28), fill=TEXT)
        w = int(bw * math.log10(r["distinct"]) / top)
        d.rectangle([x0, y, x0 + w, y + bh], fill=AMBER if r is BIG else BLUE)
        d.text((x0 + w + 16, y + bh // 2 - 30), num(r["distinct"]), font=F(B, 28), fill=TEXT)
        d.text((x0 + w + 16, y + bh // 2 + 4), secs(r["ms"]), font=F(R, 24), fill=MUTED)
    d.text((80, H - 120), "every bar is one instance only; a bigger one starts again from nothing", font=F(R, 30), fill=MUTED)
    img.save(p)


@scene("trim", "Notice what kind of work that was. A mechanical search is always possible. It needs no insight: list every state, "
       "check each one, and wait.\n\nIt is brainless, and it is correct for the instance it finishes."
       "\n\nThe problem was never whether it can be done. The problem is trimming the search space down to something that fits."
       "\n\nTLC trims by symmetry and by small constants, and still multiplies."
       "\n\nAn inductive invariant trims it all the way: every reachable state, of every size, becomes a handful of goals.",
       chapter="The problem is trimming")
def _(p):
    img, d = base("5 · the real problem", "Search is always possible", "the problem is trimming the space down")
    y = bullets(d, 80, 260, ["mechanical search: list every state, check each, wait; no insight needed",
                             f"it always works, for the instance it finishes: {num(BIG['distinct'])} states at {inst(BIG)}",
                             "trimming by symmetry or smaller constants still leaves a product of sizes",
                             "an inductive invariant trims it to the initial states plus one goal per action and part",
                             "finding that invariant, and proving each goal, is the work that needs thought"], 34)
    d.text((80, max(y + 40, 820)), f"{num(BIG['distinct'])} states  →  4 goals, for every size", font=F(B, 48), fill=GREEN)
    img.save(p)


@scene("method", "Here is the general method, as one theorem in LeanFM's library. If an invariant holds in the initial states, "
       "and every action keeps it, it holds in every reachable state.\n\nThat is induction over the steps of a run, and it does not "
       "care how many acceptors or ballots there are.\n\nWhat it needs is the right invariant.", chapter="The general method")
def _(p):
    img, d = base("6 · LeanFM/Inductive.lean", "Init, then one step per action", "the theorem every proof of this kind ends with")
    code(d, 80, 250, W - 160, 380, "LeanFM/Inductive.lean", CAP["invariant"], 26)
    y = bullets(d, 80, 690, ["hinit: the invariant holds in every initial state",
                             "hstep: each action, from a state where it holds, reaches only states where it holds",
                             "then it holds in every reachable state, for every instance"], 32)
    img.save(p)


@scene("houdini", f"Where does the invariant come from?\n\nThe search helps. Houdini takes candidate invariants and drops any that a "
       f"reached state breaks.\n\nThen it checks the survivors together for induction, over every state of the small instance, "
       f"reached or not.\n\nIt keeps four: one value per ballot, votes safe, votes at or below the max ballot, and agreement."
       f"\n\nThe three false candidates are dropped, each with the state that breaks it.", chapter="Houdini")
def _(p):
    img, d = base("7 · houdini", "The search picks the invariant", "candidates kept, and dropped with the state that breaks them")
    h = HOU[0]
    lines = [h["head"], "", "kept: " + ", ".join(h["kept"]), ""] + h["dropped"]
    tool_out(d, 80, 250, W - 160, 420, "voting-search: Houdini", lines, 24, plain=True)
    d.text((80, 730), "a reached state that breaks a candidate: dropped", font=F(B, 32), fill=TEXT)
    d.text((80, 790), "a state where all hold, whose step breaks one: a counterexample to induction (CTI)", font=F(B, 32), fill=TEXT)
    img.save(p)


@scene("cti", "Take votes safe away, and agreement is dropped too, by a counterexample to induction."
       "\n\nIn this state, acceptor zero voted one at ballot zero, then zero at ballot one, and acceptor one voted zero at ballot one."
       "\n\nNow acceptor two votes one at ballot zero. Two different values are chosen."
       "\n\nThe search never reaches that state, so search alone would call agreement fine."
       "\n\nThe induction check says why it is fine: because every vote is safe.", chapter="A counterexample to induction")
def _(p):
    img, d = base("8 · houdini without VotesSafe", "Why the invariant needs VotesSafe", "a state the search never reaches")
    tool_out(d, 80, 250, W - 160, 200, "voting-search: Houdini without VotesSafe", ["kept: " + ", ".join(HOU[1]["kept"]), CTI], 23, plain=True)
    pre, post = CTI.split("CTI ")[1].split(" (")[0].split(" --Vote--> ")
    code(d, 80, 500, 860, 300, "before", state(pre), 26)
    code(d, 980, 500, W - 1060, 300, "after a Vote", state(post), 26)
    d.text((80, 860), "ballot 0: acceptors 0 and 2 chose 1     ballot 1: acceptors 0 and 1 chose 0", font=F(B, 32), fill=AMBER)
    img.save(p)


@scene("obligations", "With the invariant chosen, Lean says exactly what is left to prove.\n\nSplit the step by action, and the "
       "invariant into its two parts, and there are four goals: promise and vote, each keeping one value per ballot and "
       "keeping every vote safe.\n\nNo search is involved. These four goals hold for any number of acceptors.",
       chapter="What Lean asks for")
def _(p):
    img, d = base("9 · drafts/Obligations.lean", "Four goals, for every instance", "cases hn <;> constructor, before any proof")
    goal = CAP["obligations"]["goals"]
    show = goal[1:goal.index(next(l for l in goal[2:] if l.startswith("case ")))] if len(goal) > 2 else goal
    tool_out(d, 80, 250, 700, 300, "the goals Lean states", CAP["obligations"]["cases"], 26, plain=True)
    tool_out(d, 820, 250, W - 900, 300, "the first, in full", show, 20, plain=True)
    y = bullets(d, 80, 620, ["promise keeps one value per ballot: it changes no vote",
                             "promise keeps votes safe: the max ballot only grows",
                             "vote keeps one value per ballot: its guard checks the ballot's other votes",
                             "vote keeps votes safe: the hard one, two majorities always share an acceptor"], 30)
    img.save(p)


@scene("draft", f"This is where Claude comes in.\n\nClaude wrote the proof file.\n\nIts first draft, run through Lean again for this "
       f"video, has {NERR} errors: arithmetic steps that the omega tactic could not finish, a mismatch of types, and case patterns that "
       f"named too many variables.\n\nClaude went through each error and fixed it, and after a few rounds Lean accepts the file with no error "
       f"and no warning.\n\nClaude never has to be trusted. Lean checks every step.", chapter="Claude drafts, Lean judges")
def _(p):
    img, d = base("10 · drafts/Voting.lean, then spec/Voting.lean", "Claude drafts, Lean judges", "the first draft's errors, asked of Lean again now")
    errs = [f"line {e['line']}: {e['text']}" for e in CAP["draft"]["errors"]]
    tool_out(d, 80, 250, 1100, 700, f"first draft: {CAP['draft']['lines']} lines, {NERR} errors", errs, 22, plain=True)
    tool_out(d, 1220, 250, W - 1300, 300, "the file as checked", [f"spec/Voting.lean", f"{CAP['final']['lines']} lines", "0 errors, 0 warnings"], 26, plain=True)
    d.text((1220, 620), "the assistant writes", font=F(B, 34), fill=AMBER)
    d.text((1220, 680), "Lean decides", font=F(B, 34), fill=GREEN)
    img.save(p)


@scene("proof", f"And here is the result.\n\nAgreement: in every reachable state, two chosen values are equal, "
       f"for any number of acceptors, ballots and values.\n\nLean checks the whole file in {said_secs(PROOF_MS)}."
       f"\n\nTLC needed {said_secs(BIG['ms'])} for one instance of five acceptors, and every larger one would cost more."
       f"\n\nThe search found bugs and picked the invariant. The proof replaces it.", chapter="One proof for every size")
def _(p):
    img, d = base("11 · theorem agreement", "Proved once, for every size", "spec/Voting.lean, checked now")
    code(d, 80, 250, W - 160, 230, "projects/PaxosKV/spec/Voting.lean", LEAN["theorem agreement"], 25)
    rows = [f"{'':<40}{'states':>12}{'time':>10}"]
    for r in sorted(RUNS, key=lambda r: r["distinct"]):
        rows.append(f"{'TLC, ' + inst(r):<40}{num(r['distinct']):>12}{short(r['ms']):>10}")
    rows.append(f"{'Lean, the proof, every instance':<40}{'none':>12}{short(PROOF_MS):>10}")
    tool_out(d, 80, 530, W - 160, 500, "the searches, and the proof", rows, 25, plain=True)
    img.save(p)


@scene("trust", "Can the proof cheat?\n\nLean prints what a theorem rests on. Agreement rests only on the three standard axioms of Lean. "
       "It uses no sorry. The general theorem rests on no axiom at all.\n\nA build step fails if that ever changes.", chapter="Nothing assumed")
def _(p):
    img, d = base("12 · #print axioms", "Nothing assumed", "spec/VotingAxioms.lean fails the build if this changes")
    tool_out(d, 80, 260, W - 160, 220, "lake env lean (printed now)", CAP["axioms"], 26, plain=True)
    img.save(p)


@scene("limits", "Finally, what is not covered.\n\nThe voting model is the abstraction of Paxos, and PaxosKV's code is not proved to refine it."
       "\n\nThe candidate invariants were written by hand, and Houdini checks induction only over a small instance."
       "\n\nLean's search is slower than TLC.\n\nAnd the proof needed helper theorems, about two majorities sharing an acceptor, "
       "that Claude wrote and Lean checked; no tactic found them alone.\n\n"
       "Search finds the bugs, and picks the invariant. The proof covers every size."
       "\n\nEvery count in this video came from TLC and from Lean, run for it, and every proof was checked by Lean. "
       "Synthetic, but sound.", chapter="What is not covered")
def _(p):
    img, d = base("13 · honest limits", "What is not covered", "what this episode does not claim")
    bullets(d, 80, 260, ["Voting is the abstraction: PaxosKV's code is not proved to refine it here",
                         "the candidate invariants are written by hand; Houdini only filters them",
                         "Houdini checks induction over a bounded domain; the proof is what covers every size",
                         f"TLC searches faster than Lean's search ({secs(LIMITED['lean']['ms'])} to stop at "
                         f"{num(LIMITED['lean']['states'])} states, beside TLC's {secs(LIMITED['ms'])} for all of them)",
                         "the proof's lemmas were written by Claude and checked by Lean, not found by a tactic"], 32)
    img.save(p)


assemble(OUT, WORK)
