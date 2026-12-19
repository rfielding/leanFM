"""Minus one twelfth, finitely (selfhost.video.minus-twelfth). 1 + 2 + 3 + … = −1/12 is ambiguous as
written; with finite partial sums it is exact: the step at 2n, the n's cancelling, B fixed by its own
partial sums, the same number from Sum_S alone as an integral, and as a convergent 13-adic sum. Every
line, number, table row and curve point comes from data/capture.json, which capture.py saved from
Lean's run and from exact fractions. Writes minus-twelfth.mp4.
Usage: produce.py [out.mp4]   (ONLY=<scene>)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scenes import *  # noqa: F401,F403

D = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "minus-twelfth.mp4")
CAP = json.load(open(os.path.join(DATA, "capture.json")))
LEAN = CAP["lean"]
ONES = "zero one two three four five six seven eight nine ten eleven twelve".split()


def code(d, x, y, w, h, head, lines, size=26):
    """Source text in the double rule: comments muted, the rest one colour."""
    d.rectangle([x, y, x + w, y + h], fill=CARD)
    d.rectangle([x, y, x + w, y + h], outline=(128, 128, 128), width=2)
    d.rectangle([x - 5, y - 5, x + w + 5, y + h + 5], outline=(128, 128, 128), width=2)
    d.text((x + 20, y + 14), head, font=F(M, 22), fill=BLUE)
    f = F(M, size); lh = int(size * 1.36); yy = y + 54; cw = d.textlength("M", font=f); room = int((w - 40) / cw) - 2
    for line in lines:
        for k in range(0, max(1, len(line)), room):
            if yy + lh > y + h - 8:
                sys.exit(f"{head}: {len(lines)} lines do not fit at size {size}")
            d.text((x + 20 + (0 if k == 0 else 2 * cw), yy), line[k:k + room], font=f, fill=TEXT); yy += lh


def table(d, x, y, w, h, head, cols, rows, size=28):
    """A table from the capture: a header row, then one row per entry, columns right-aligned."""
    widths = [max(len(c), *(len(str(r[k])) for r in rows)) + 3 for k, c in enumerate(cols)]
    lines = ["".join(c.rjust(widths[k]) for k, c in enumerate(cols))]
    lines += ["".join(str(r[k]).rjust(widths[k]) for k in range(len(cols))) for r in rows]
    tool_out(d, x, y, w, h, head, lines, size, plain=True)


def bullets(d, x, y, items, size=32, w=None):
    for it in items:
        d.text((x, y), "·", font=F(B, size), fill=AMBER)
        y = wrap(d, x + 34, y, it, F(R, size), (w or W - 2 * x) - 34, TEXT, 8) + 10
    return y


@scene("title", "Synthetic, but sound. A deep voice, and real proofs.\n\nEpisode five: minus one twelfth, finitely."
       "\n\nOne plus two plus three, and so on, equals minus one twelfth. Written that way, the claim is ambiguous: "
       "the dots hide what is meant, and every argument about it starts there."
       "\n\nThis episode says what is meant, with finite sums only, and Lean checks every step.")
def _(p):
    img, d = base("Synthetic, but sound · 05", "Minus one twelfth, finitely", "1 + 2 + 3 + …, said with finite sums, checked by Lean")
    y = 270
    for k, item in enumerate(["Finite partial sums, nothing added forever", "The step at 2n", "Every n cancels",
                              "B is fixed by its own sums", "−1/12", "The same number from Sum_S alone",
                              "1 + 13 + 13² + … converges to −1/12", "Nothing assumed", "What is not claimed"]):
        d.text((80, y), f"{k + 1}.", font=F(B, 32), fill=AMBER); d.text((140, y), item, font=F(R, 32), fill=TEXT); y += 50
    links(d, max(y + 30, 760)); img.save(p)


@scene("sums", "Start with finite sums. Sum S of n is the sum of the first n whole numbers: n times n plus one, over two."
       "\n\nSum B of n is the sum of the first n terms of one, minus two, plus three, minus four, and so on."
       "\n\nLean checks that each is a sum of terms: going from n to n plus one adds the next term, and at zero nothing "
       "is summed.\n\nNothing here adds forever.", chapter="Finite sums")
def _(p):
    img, d = base("1 · MinusTwelfth.lean", "Two finite sums", "the sum of the first n terms, in closed form")
    code(d, 80, 240, W - 160, 170, "MinusTwelfth.lean", LEAN["def Sum_S"] + LEAN["def Sum_B"], 28)
    table(d, 80, 460, 900, 520, "the first values (exact fractions)", ["n", "Sum_S n", "Sum_B n"],
          [[r["n"], r["S"], r["B"]] for r in CAP["sums"]], 30)
    bullets(d, 1040, 480, ["Sum_S: 1, 1 + 2, 1 + 2 + 3, …", "Sum_B: 1, 1 − 2, 1 − 2 + 3, …",
                           "n = 0: nothing summed", "each step adds one term, checked for every n"], 32, W - 1040 - 80)
    img.save(p)


@scene("step", "The usual argument writes S minus B as zero, plus four, plus zero, plus eight, and so on, and calls it four S."
       "\n\nThe finite statement takes the left side at two n and the right side at n."
       "\n\nSum S at two n, minus Sum B at two n, equals four times Sum S at n. It holds for every n, and Lean checks it by algebra."
       "\n\nThe dots are gone. Each side says exactly how many terms it counts.", chapter="The step at 2n")
def _(p):
    img, d = base("2 · theorem self_similar", "The step at 2n", "S − B = 0 + 4 + 0 + 8 + … = 4S, said finitely")
    code(d, 80, 240, W - 160, 120, "MinusTwelfth.lean", LEAN["theorem self_similar"], 28)
    table(d, 80, 410, 1100, 560, "checked for n = 1 … 6", ["n", "Sum_S(2n)", "Sum_B(2n)", "difference", "4·Sum_S(n)"],
          [[r["n"], r["S2n"], r["B2n"], r["lhs"], r["rhs"]] for r in CAP["step"]], 28)
    bullets(d, 1240, 430, ["the left side counts 2n terms", "the right side counts n terms",
                           "at 2n, Sum_B is −n", "n(2n+1) + n = 4 · n(n+1)/2"], 32, W - 1240 - 80)
    img.save(p)


@scene("cancel", "Now give B any value, call it b, and let the tail of S be whatever the step at two n says it must be."
       "\n\nAdd the sum and the tail. Every n cancels, and what is left is minus b over three, the same at every n."
       "\n\nWith b at one quarter, the sum and the tail come to minus one twelfth, at every n.", chapter="Every n cancels")
def _(p):
    img, d = base("3 · theorem n_cancels", "Every n cancels", "sum + tail is a constant, for any value b")
    code(d, 80, 240, W - 160, 150, "MinusTwelfth.lean", LEAN["theorem n_cancels"], 26)
    table(d, 80, 440, 1100, 540, "b = 1/4, checked for n = 0 … 6", ["n", "Sum_S n", "tail", "sum + tail"],
          [[r["n"], r["S"], r["tail"], r["total"]] for r in CAP["cancel"]], 30)
    bullets(d, 1240, 460, ["the tail is set by the step at 2n", "the sum grows; the tail falls by as much",
                           "their total never moves", "b = 1/4 gives −1/12"], 32, W - 1240 - 80)
    img.save(p)


@scene("fixed", "Why one quarter for B? Sum B of n is one quarter, plus a part that flips sign with every term."
       "\n\nCould B be split another way, with another constant? Lean says no."
       "\n\nIf two such splittings agree at every n, the even places force their difference to one constant, and the odd "
       "places force it to the negative of that constant. So the difference is zero."
       "\n\nThe value of B is not a choice. It is fixed by its own finite sums.", chapter="B is fixed")
def _(p):
    img, d = base("4 · theorem constant_unique", "B is fixed by its own sums", "a constant, plus a part that flips sign")
    code(d, 80, 240, W - 160, 150, "MinusTwelfth.lean", LEAN["theorem constant_unique"], 26)
    table(d, 80, 440, 1000, 540, "Sum_B n = 1/4 + flipping part, n = 0 … 6", ["n", "Sum_B n", "flipping part"],
          [[r["n"], r["B"], r["alt"]] for r in CAP["split"]], 30)
    bullets(d, 1140, 460, ["even n: the difference of the polynomial parts is −d",
                           "odd n: it is +d", "so −d = d, and d = 0", "every splitting has the constant 1/4"], 32, W - 1140 - 80)
    img.save(p)


@scene("value", "Put the two together. B is one quarter, so the constant for S is minus one quarter over three."
       "\n\nThat is minus one twelfth, at every n, with nothing left over.", chapter="Minus one twelfth")
def _(p):
    img, d = base("5 · theorem S_value", "−1/12", "sum + tail, at every n")
    code(d, 80, 240, W - 160, 150, "MinusTwelfth.lean", LEAN["theorem S_value"], 26)
    d.text((80, 470), "−(1/4) / 3  =  −1/12", font=F(B, 96), fill=GREEN)
    d.text((80, 640), "no limit, no dots: a statement about every finite n", font=F(R, 36), fill=MUTED)
    img.save(p)


@scene("integral", "Here is a second route, from Sum S alone, with no B at all."
       "\n\nThe only polynomial that agrees with Sum S at every n is t times t plus one, over two."
       "\n\nIts integral from minus one to zero is one sixth minus one quarter: minus one twelfth again."
       "\n\nTwo routes, one from the step at two n and one from Sum S by itself, give the same number.",
       chapter="The same number from Sum_S")
def _(p):
    img, d = base("6 · theorems S_poly_unique and S_integral", "The same number from Sum_S alone", "the area of t(t+1)/2 over [−1, 0]")
    code(d, 80, 240, W - 160, 230, "MinusTwelfth.lean", LEAN["theorem S_poly_unique"] + [""] + LEAN["theorem S_integral"], 24)
    # the curve, from the capture's points, and its area under the axis
    x0, x1, yz, sc = 160, 1060, 640, 2400
    pts = [(x0 + (t + 1) * (x1 - x0), yz - v * sc) for t, v in CAP["curve"]]
    d.polygon([(x0, yz)] + pts + [(x1, yz)], fill=(60, 45, 10))
    d.line([(x0 - 40, yz), (x1 + 40, yz)], fill=MUTED, width=3)
    d.line([(x1, yz - 60), (x1, yz + 360)], fill=MUTED, width=3)
    d.line(pts, fill=AMBER, width=6)
    d.text((x0 - 30, yz - 50), "−1", font=F(R, 28), fill=MUTED); d.text((x1 + 10, yz - 50), "0", font=F(R, 28), fill=MUTED)
    i = CAP["integral"]
    d.text((1150, 560), f"∫ t² = {i['t2']},  ∫ t = {i['t1']}", font=F(M, 34), fill=TEXT)
    d.text((1150, 630), f"½·{i['t2']} + ½·({i['t1']})", font=F(M, 34), fill=TEXT)
    d.text((1150, 720), f"= {i['value']}", font=F(B, 64), fill=GREEN)
    img.save(p)


@scene("adic", "Here is the same number as an ordinary limit."
       "\n\nIn the thirteen-adic numbers, a power of thirteen gets smaller as it grows: thirteen to the k is divisible by "
       "thirteen, k times."
       "\n\nSo one, plus thirteen, plus one hundred sixty-nine, and so on, converges. Its limit is one over one minus "
       "thirteen: minus one twelfth."
       "\n\nAnd minus one is the thirteen-adic number whose every digit is twelve."
       "\n\nWhether partial sums converge depends on how size is measured.", chapter="A 13-adic limit")
def _(p):
    img, d = base("7 · theorems thirteen_adic and minus_one_all_twelves", "1 + 13 + 13² + … = −1/12", "a convergent sum, in the 13-adic numbers")
    code(d, 80, 240, W - 160, 150, "MinusTwelfth.lean", LEAN["theorem thirteen_adic"] + LEAN["theorem minus_one_all_twelves"], 24)
    table(d, 80, 440, 1000, 540, "partial sums, and how far each is from −1/12", ["k", "1 + 13 + … + 13^(k−1)", "sum + 1/12"],
          [[r["k"], f"{r['sum']:,}", r["gap"]] for r in CAP["adic"]], 28)
    bullets(d, 1140, 460, ["13^k/12 is divisible by 13, k times", "in 13-adic size that is 13^(−k): it shrinks to 0",
                           "so the partial sums converge, to 1/(1 − 13)", "−1 = …CCCC in base 13 (C is the digit 12)"], 32, W - 1140 - 80)
    img.save(p)


@scene("goals", "Every step above is a step Lean took. Here is the step at two n as Lean states it."
       "\n\nAfter unfolding, the sign that flips is gone: at two n it is always plus one, and Sum B at two n is minus n, "
       "written as a fraction. Then ring finishes it: an identity of polynomials, true for every n.", chapter="Lean's own steps")
def _(p):
    img, d = base("8 · make proof-steps", "The step at 2n, as Lean states it", "the goal before each tactic, and after")
    st = CAP["steps"]
    lines = ["goal:", "  " + st["statement"], ""]
    for s in st["steps"]:
        lines += [f"tactic: {s['tactic']}", "  " + (s["after"][0] if s["after"] else "no goals: proved"), ""]
    tool_out(d, 80, 250, W - 160, 520, "Lean's goals for self_similar", lines, 30, plain=True)
    d.text((80, 830), f"{st['declarations']} declarations, {st['count']} tactic steps in the file, each recorded the same way",
           font=F(R, 32), fill=MUTED)
    img.save(p)


@scene("trust", f"Can the proof cheat?\n\nLean prints what each theorem rests on: only its three standard axioms. "
       f"There is no sorry.\n\nLean checks the whole file in {ONES[round(CAP['secs'])] if round(CAP['secs']) < 13 else 'a few'} seconds.",
       chapter="Nothing assumed")
def _(p):
    img, d = base("9 · #print axioms", "Nothing assumed", f"lake env lean MinusTwelfth.lean: {CAP['secs']} s, no error, no warning")
    tool_out(d, 80, 260, W - 160, 360, "printed by Lean, now", [a.replace("'MinusTwelfth.", "'") for a in CAP["axioms"]], 26, plain=True)
    img.save(p)


@scene("limits", "Finally, what this does not say."
       "\n\nIt does not say the partial sums of one plus two plus three approach minus one twelfth. They grow without bound."
       "\n\nIt says what the finite step at two n fixes, at every n."
       "\n\nThe sums count from the first term, with nothing summed at zero. That convention is written down, not hidden."
       "\n\nAnd the proofs were written by an assistant from the author's argument, and checked by Lean."
       "\n\nEvery number in this video came from Lean, run for it, and every proof was checked by Lean. "
       "Synthetic, but sound.", chapter="What is not claimed")
def _(p):
    img, d = base("10 · honest limits", "What is not claimed", "what this episode does not say")
    bullets(d, 80, 260, ["the partial sums grow without bound; no real limit is claimed",
                         "the claim is the finite one: sum + tail = −1/12 at every n",
                         "the sums count from the first term, with Sum(0) = 0, written down in the definitions",
                         "the proofs were written by an assistant from the author's argument, and checked by Lean"], 34)
    links(d, 760)
    img.save(p)


assemble(OUT, WORK)
