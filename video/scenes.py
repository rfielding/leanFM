"""Shared by the narrated videos (video/openspec, video/kiro): the 1080p cards in the book's rules (a tool's
output in the double gray rule), the links card, Piper narration, ffmpeg assembly, and the check that the
video's first frame is its title card, never black. A video's produce.py adds its scenes with @scene and
calls assemble(OUT, WORK)."""
import hashlib, json, os, subprocess, sys, wave
from PIL import Image, ImageDraw, ImageFont
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import channel  # noqa: E402  the channel's rules (selfhost.video.channel)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIPER = f"{ROOT}/video/.conda/bin/piper"; VOICE = f"{ROOT}/video/voices/{channel.VOICE}.onnx"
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

def tool_out(d, x, y, w, h, head, lines, size=27, plain=False):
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
            # an answer's findings amber and its proofs green; a file's text (plain) all one colour
            fill = TEXT if plain else AMBER if ("disproved" in part or part.startswith("- ")) else GREEN if " proved" in part else TEXT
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
chapter_names = {}
def scene(id, narration, chapter=None):
    """A scene: its narration (paragraphs separated by blank lines) and the chapter title the
    description lists it under (default: its id, words capitalised)."""
    def deco(fn):
        scenes.append((id, narration, fn)); chapter_names[id] = chapter or id.replace("_", " ").capitalize(); return fn
    return deco

def tts(s, path):
    """The channel's narrator: one voice and pace, a pause after every sentence, a longer one between
    paragraphs (selfhost.video.channel). Answers the length in seconds."""
    return tts_parts(s, path)[0]

def tts_parts(s, path):
    """tts, answering the length and each paragraph's share of it (its speech and the pause after it)."""
    paras = channel.paragraphs(s)
    frames, params, shares = b"", None, []
    for k, para in enumerate(paras):
        part = f"{path}.{k}.wav"
        run([PIPER, "--model", VOICE, "--length_scale", channel.LENGTH_SCALE, "--sentence_silence", str(channel.SENTENCE_PAUSE),
             "--output_file", part + ".raw.wav"], input=channel.spoken(para).encode(), stderr=subprocess.DEVNULL)
        # lowered in pitch, its length kept (channel.PITCH)
        run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", part + ".raw.wav", "-af", f"rubberband=pitch={channel.PITCH}", part])
        os.remove(part + ".raw.wav")
        with wave.open(part) as w:
            params = params or w.getparams()
            frames += w.readframes(w.getnframes())
            share = w.getnframes() / w.getframerate()
        os.remove(part)
        if k + 1 < len(paras):
            frames += b"\x00" * int(params.framerate * channel.PARAGRAPH_PAUSE) * params.sampwidth * params.nchannels
            share += int(params.framerate * channel.PARAGRAPH_PAUSE) / params.framerate
        shares.append(share)
    with wave.open(path, "wb") as w:
        w.setparams(params); w.writeframes(frames)
    with wave.open(path) as w: return w.getnframes() / w.getframerate(), shares

def frame_clip(frames, shares, secs, fade, mp4):
    """A moving scene: frames are (png, paragraph) or (png, paragraph, weight); each paragraph's time
    (the lead before the first, the tail after the last) is shared among its frames by weight, so a
    picture is on screen while its paragraph is spoken."""
    starts, t = [], LEAD
    for k, sh in enumerate(shares):
        starts.append(0.0 if k == 0 else t); t += sh
    ends = starts[1:] + [secs]
    groups = {}
    for f in frames:
        groups.setdefault(f[1], []).append(f)
    if sorted(groups) != list(range(len(shares))):
        sys.exit(f"{mp4}: frames name paragraphs {sorted(groups)}, the narration has {len(shares)}")
    listing = os.path.splitext(mp4)[0] + ".frames.txt"
    with open(listing, "w") as out:
        last = None
        for k in range(len(shares)):
            fs = groups[k]; total = sum((f[2] if len(f) > 2 else 1) for f in fs)
            for f in fs:
                d = (ends[k] - starts[k]) * (f[2] if len(f) > 2 else 1) / total
                out.write(f"file '{f[0]}'\nduration {d:.4f}\n"); last = f[0]
        out.write(f"file '{last}'\n")
    run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", listing,
         "-vf", f"fps={FPS},{fade}", "-t", f"{secs:.3f}", "-c:v", "libx264", "-preset", "medium", "-crf", "20", mp4])

# a scene ends with the section pause, so sections are heard apart
LEAD, TAIL = 0.6, channel.SECTION_PAUSE

def references_scene(ep):
    """The last scene of an episode: the book sections, the source files and the bibliography it
    cites, and the addresses again."""
    bib, secs = channel.bibliography(), channel.book_sections()
    def draw(p):
        img, d = base("references", "References", "in the book, in the code, and cited")
        y = 250
        for head, items in [("The book", [secs[x] for x in ep.get("book", [])]), ("Code shown", ep.get("code", [])),
                            ("Bibliography", [channel.cite(bib[k]) for k in ep.get("bibliography", [])])]:
            if not items: continue
            d.text((80, y), head, font=F(B, 32), fill=AMBER); y += 46
            for it in items:
                y = wrap(d, 110, y, "· " + it, F(M if head == "Code shown" else R, 26), W - 220, TEXT, 6)
            y += 14
        links(d, max(y + 20, H - 200)); img.save(p)
    narration = ("The book sections, the code shown, and the works cited are listed here, and in the description.\n\n"
                 "The source is on GitHub, and the book is linked below.")
    return ("references", narration, draw)

def assemble(OUT, WORK):
    only = os.environ.get("ONLY")
    # an episode of the channel ends with its references, and its build writes its YouTube metadata
    ep_dir = os.path.dirname(os.path.abspath(WORK))
    ep = channel.load_episode(ep_dir) if os.path.exists(os.path.join(ep_dir, "episode.json")) else None
    if ep and not any(i == "references" for i, _, _ in scenes):
        scenes.append(references_scene(ep)); chapter_names["references"] = "References"
    parts, voice_at, t, chapters, timed = [], [], 0.0, [], []
    for id, narration, fn in scenes:
        png = os.path.join(WORK, f"{id}.png")
        if only:
            if id == only: fn(png)
            continue
        frames = fn(png)  # None for a still card, or the frames of a moving scene (frame_clip)
        wav = os.path.join(WORK, f"{id}.wav"); mp4 = os.path.join(WORK, f"{id}.mp4")
        spoken, shares = tts_parts(narration.replace("_", " "), wav)
        secs = LEAD + spoken + TAIL
        fade_in = "" if not parts else "fade=t=in:st=0:d=0.4,"
        fade = f"{fade_in}fade=t=out:st={secs - 0.4:.3f}:d=0.4,format=yuv420p"
        if frames:
            frame_clip(frames, shares, secs, fade, mp4)
        else:
            run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-loop", "1", "-framerate", str(FPS), "-t", f"{secs:.3f}",
                 "-i", png, "-vf", fade, "-c:v", "libx264", "-preset", "medium", "-crf", "20", mp4])
        name = "Introduction" if not chapters else chapter_names.get(id, id)
        if not chapters or chapters[-1][1] != name:  # scenes of one chapter share its entry
            chapters.append((t, name))
        voice_at.append((wav, t + LEAD)); parts.append(mp4)
        timed.append({"id": id, "start": round(t, 3), "secs": round(secs, 3), "narration": narration.replace("_", " "),
                      "spoken": channel.spoken(narration.replace("_", " "))})
        t += secs
        print(f"{id}: {secs:.1f}s")
    if only: return
    # each scene's place in the video and its words, for video/listen.py
    json.dump(timed, open(os.path.join(WORK, "scenes.json"), "w"), indent=1, ensure_ascii=False)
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
    if ep:
        meta = channel.youtube_metadata(ep, chapters)
        meta["video"] = {"file": os.path.basename(OUT), "sha256": hashlib.sha256(open(OUT, "rb").read()).hexdigest()}
        out = os.path.splitext(OUT)[0] + ".youtube.json"
        json.dump(meta, open(out, "w"), indent=1)
        print(f"wrote {out}")


def hide_root(s):
    """The checkout's absolute path shown as <LeanFM checkout>: a home directory is no one's business."""
    return s.replace(ROOT, "<LeanFM checkout>")


def linear_words(ratio):
    """The linear-evidence narration, every number read from the ratio test's answer."""
    o = {x["order"]: x for x in ratio["orders"]}; pts = ratio["points"]
    return (f"Finally, the evidence that checking scales. Random formulas, from about {pts[0]['size']} to {pts[-1]['size']} "
            f"distinct subformulas, were checked during this capture, on this machine. Divide each time by a guess at the order. "
            f"A guess that grows too slowly climbs, one that grows too fast falls, and the one that stays flat wins: linear, "
            f"drifting {float(o['n']['slope']):.2f}, against {float(o['n lg n']['slope']):.2f} for n log n, "
            f"and {float(o['n^2']['slope']):.1f} for n squared.")


def linear_card(p, data, ratio):
    img, d = base("evidence", "Checking is linear in the formula", "the ratio test, measured during this capture")
    picture(img, os.path.join(data, "ctl-ratio-scatter.png"), (80, 240, 760, 700))
    picture(img, os.path.join(data, "ctl-ratio-test.png"), (800, 240, W - 80, 700))
    rows = [f"{o['order']:>7}   drift {float(o['slope']):6.2f}   {o['reading']}" for o in ratio["orders"]]
    tool_out(d, 80, 740, W - 160, 290, f"leanfm-ctl-ratio: order found {ratio['found']}", rows, 26)
    img.save(p)
