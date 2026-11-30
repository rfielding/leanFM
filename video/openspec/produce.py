"""OpenSpec, checked by LeanFM: structure from the files alone, scenarios decided over a protocol, the
drawings, the requirements judged as a game, LeanFM checking its own openspec/, a fresh project passing
make check, and the measured evidence that checking is linear (clause selfhost.video.openspec). Every
answer, drawing and number is the one capture.py saved from LeanFM's real tools; the narration says
the numbers it read. Narration: local Piper voice. Writes openspec-checked.mp4.
Usage: produce.py [out.mp4]   (ONLY=<scene> renders one scene's picture)"""
import json, os, subprocess, sys, wave
from PIL import Image, ImageDraw, ImageFont

D = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(D))
DATA = os.path.join(D, "data"); WORK = os.path.join(D, "build"); os.makedirs(WORK, exist_ok=True)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, "openspec-checked.mp4")
PIPER = f"{ROOT}/video/.conda/bin/piper"; VOICE = f"{ROOT}/video/voices/en_US-lessac-medium.onnx"
FPS, W, H = 30, 1920, 1080
BG = (13, 17, 23); CARD = (24, 30, 41); EDGE = (51, 65, 85)
GREEN = (52, 211, 153); AMBER = (251, 191, 36); TEXT = (241, 245, 249); MUTED = (148, 163, 184); BLUE = (125, 175, 255)
B = "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"; R = "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"
M = "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"
_f = {}
def F(p, s):
    if (p, s) not in _f: _f[p, s] = ImageFont.truetype(p, s)
    return _f[p, s]
def run(cmd, **kw): subprocess.run(cmd, check=True, **kw)

CAP = json.load(open(os.path.join(DATA, "capture.json")))
def text(k): return CAP[k]["text"]
def body(k): return CAP[k]["body"]

def wrap(d, x, y, s, font, width, fill, gap=8):
    line = ""
    for wd in s.split():
        t = (line + " " + wd).strip()
        if d.textlength(t, font=font) > width and line: d.text((x, y), line, font=font, fill=fill); y += font.size + gap; line = wd
        else: line = t
    if line: d.text((x, y), line, font=font, fill=fill); y += font.size + gap
    return y

def base(tag, title, sub=None):
    img = Image.new("RGB", (W, H), BG); d = ImageDraw.Draw(img)
    d.rectangle([80, 50, W - 80, 54], fill=GREEN); d.text((80, 70), tag, font=F(M, 24), fill=GREEN)
    d.text((80, 112), title, font=F(B, 50), fill=TEXT)
    if sub: d.text((80, 182), sub, font=F(R, 28), fill=AMBER)
    return img, d

def tool_out(d, x, y, w, h, head, lines, size=27):
    """A tool's answer: the double gray rule the book uses for everything a tool wrote."""
    d.rectangle([x, y, x + w, y + h], fill=CARD)
    d.rectangle([x, y, x + w, y + h], outline=(128, 128, 128), width=2)
    d.rectangle([x - 5, y - 5, x + w + 5, y + h + 5], outline=(128, 128, 128), width=2)
    d.text((x + 20, y + 14), head, font=F(M, 22), fill=BLUE)
    f = F(M, size); lh = int(size * 1.38); yy = y + 54; cw = d.textlength("M", font=f)
    room = int((w - 40) / cw)
    for line in lines:
        for k in range(0, max(1, len(line)), room):
            if yy + lh > y + h - 8: return
            part = line[k:k + room]
            fill = AMBER if ("disproved" in part or part.startswith("- ")) else GREEN if " proved" in part else TEXT
            d.text((x + 20 + (0 if k == 0 else 2 * cw), yy), part, font=f, fill=fill); yy += lh

def picture(img, path, box):
    src = Image.open(path).convert("RGB")
    bw, bh = box[2] - box[0], box[3] - box[1]; s = min(bw / src.width, bh / src.height)
    im = src.resize((int(src.width * s), int(src.height * s)), Image.LANCZOS)
    x = box[0] + (bw - im.width) // 2; y = box[1] + (bh - im.height) // 2; img.paste(im, (x, y))
    d = ImageDraw.Draw(img)
    d.rectangle([x - 4, y - 4, x + im.width + 3, y + im.height + 3], outline=(128, 128, 128), width=2)
    d.rectangle([x - 9, y - 9, x + im.width + 8, y + im.height + 8], outline=(128, 128, 128), width=2)

REPO = "github.com/rfielding/leanFM"
BOOK_DARK = "rfielding.github.io/leanFM-dark.pdf"

def links(d, y):
    """The source and the book, on the first and the last card."""
    d.rounded_rectangle([80, y, W - 80, y + 140], radius=16, fill=CARD, outline=EDGE, width=2)
    d.text((120, y + 30), "source", font=F(R, 28), fill=MUTED); d.text((360, y + 26), REPO, font=F(M, 36), fill=BLUE)
    d.text((120, y + 82), "the book", font=F(R, 28), fill=MUTED); d.text((360, y + 78), BOOK_DARK, font=F(M, 36), fill=BLUE)

scenes = []
def scene(id, narration):
    def deco(fn): scenes.append((id, narration, fn)); return fn
    return deco

shop_lines = text("shop").splitlines()
orders_lines = text("orders").splitlines()
game_lines = text("game").splitlines()
own_lines = text("own").splitlines()
nshop = len([l for l in shop_lines if l.startswith("- ")])
ratio = body("ratio")
orders_ = {o["order"]: o for o in ratio["orders"]}
sp = lambda k: float(orders_[k]["spread"])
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
       f"guess whose ratio stays flat wins: linear, with a sum of squares of {sp('n'):.3f}, against {sp('n lg n'):.2f} for n log n, "
       f"and {sp('n^2'):.1f} for n squared.")
def _(p):
    img, d = base("7 · evidence", "Checking is linear in the formula", "the ratio test, measured during this capture")
    picture(img, os.path.join(DATA, "ctl-ratio-scatter.png"), (80, 240, 760, 700))
    picture(img, os.path.join(DATA, "ctl-ratio-test.png"), (800, 240, W - 80, 700))
    rows = [f"{o['order']:>7}   spread {float(o['spread']):9.4f}   slope {float(o['slope']):6.2f}   {o['reading']}" for o in ratio["orders"]]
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

def tts(s, path):
    run([PIPER, "--model", VOICE, "--length_scale", "1.08", "--output_file", path], input=s.encode(), stderr=subprocess.DEVNULL)
    with wave.open(path) as w: return w.getnframes() / w.getframerate()

LEAD, TAIL = 0.6, 1.0
only = os.environ.get("ONLY")
parts, voice_at, t = [], [], 0.0
for id, narration, fn in scenes:
    png = os.path.join(WORK, f"{id}.png")
    if only:
        if id == only: fn(png)
        continue
    fn(png)
    wav = os.path.join(WORK, f"{id}.wav"); mp4 = os.path.join(WORK, f"{id}.mp4")
    secs = LEAD + tts(narration.replace("_", " "), wav) + TAIL
    fade_in = "" if not parts else "fade=t=in:st=0:d=0.4,"
    fade = f"{fade_in}fade=t=out:st={secs - 0.4:.3f}:d=0.4,format=yuv420p"
    run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-loop", "1", "-framerate", str(FPS), "-t", f"{secs:.3f}",
         "-i", png, "-vf", fade, "-c:v", "libx264", "-preset", "medium", "-crf", "20", mp4])
    voice_at.append((wav, t + LEAD)); parts.append(mp4); t += secs
    print(f"{id}: {secs:.1f}s")
if only: sys.exit(0)
video = os.path.join(WORK, "video.mp4")
with open(os.path.join(WORK, "parts.txt"), "w") as f:
    for p in parts: f.write(f"file '{p}'\n")
run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", os.path.join(WORK, "parts.txt"), "-c", "copy", video])
inputs = ["-i", video]; voices = []
for k, (wav, at) in enumerate(voice_at):
    inputs += ["-i", wav]; ms = int(at * 1000)
    voices.append(f"[{k + 1}:a]adelay={ms}|{ms},aformat=sample_rates=48000:channel_layouts=stereo[v{k}]")
mix = ";".join(voices) + ";" + "".join(f"[v{k}]" for k in range(len(voices))) + \
      f"amix=inputs={len(voices)}:normalize=0,apad,atrim=0:{t:.3f},alimiter=limit=0.95[a]"
run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", *inputs, "-filter_complex", mix, "-map", "0:v", "-map", "[a]",
     "-c:v", "copy", "-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart", "-t", f"{t:.3f}", OUT])
# the first frame is the title card, never black: read it back from the video and compare
first = os.path.join(WORK, "first-frame.png")
run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", OUT, "-vframes", "1", first])
fr = Image.open(first).convert("L").resize((192, 108)); title = Image.open(os.path.join(WORK, "title.png")).convert("L").resize((192, 108))
bright = sum(1 for v in fr.getdata() if v > 120) / (192 * 108)
diff = sum(abs(a - b) for a, b in zip(fr.getdata(), title.getdata())) / (192 * 108)
if bright < 0.002 or diff > 6:
    sys.exit(f"the video's first frame is not the title card (bright pixels {bright:.3f}, difference {diff:.1f}): {first}")
print(f"first frame is the title card (bright pixels {bright:.1%}, mean difference {diff:.1f})")
print(f"wrote {OUT} ({t / 60:.1f} min)")
