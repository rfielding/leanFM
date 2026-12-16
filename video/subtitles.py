"""The narration as an Apple IIe-style subtitle band, for the "Synthetic, but sound" episodes
(selfhost.video.channel, an episode whose episode.json sets "subtitles"): 40 columns of 5x7
dot-matrix characters in green phosphor under the picture, which is scaled into the space above.
Ported from seLean's video/subtitles.py. A cue is a spoken sentence with its start and end in
seconds; a cue longer than two rows is split into cards sharing its time by length.
Used by scenes.assemble: band(video_in, cues, video_out, work)."""
import os, subprocess, textwrap
from PIL import Image, ImageDraw

W, H = 1920, 1080
BAND = 150                       # subtitle band height at the bottom
TOP_H = H - BAND                 # picture area; the 16:9 picture is scaled into it
TOP_W = int(round(TOP_H * 16 / 9 / 2)) * 2
BG = (11, 15, 20)
PHOSPHOR = (80, 255, 110)
COLS, ROWS = 40, 2
DOT_W, DOT_H = 6, 6              # one dot of the 5x7 matrix, in pixels
CELL_W, CELL_H = 7 * DOT_W, 10 * DOT_H   # rows 0-8 plus one blank row between lines

GLYPHS = {
    " ": "0000000000", "!": "00005F0000", '"': "0007000700", "#": "147F147F14", "$": "242A7F2A12",
    "%": "2313086462", "&": "3649552250", "'": "0005030000", "(": "001C224100", ")": "0041221C00",
    "*": "082A1C2A08", "+": "08083E0808", ",": "0050300000", "-": "0808080808", ".": "0060600000",
    "/": "2010080402", "0": "3E5149453E", "1": "00427F4000", "2": "4261514946", "3": "2141454B31",
    "4": "1814127F10", "5": "2745454539", "6": "3C4A494930", "7": "0171090503", "8": "3649494936",
    "9": "064949291E", ":": "0036360000", ";": "0056360000", "<": "0008142241", "=": "1414141414",
    ">": "4122140800", "?": "0201510906", "@": "324979413E", "A": "7E1111117E", "B": "7F49494936",
    "C": "3E41414122", "D": "7F4141221C", "E": "7F49494941", "F": "7F09090101", "G": "3E41415132",
    "H": "7F0808087F", "I": "00417F4100", "J": "2040413F01", "K": "7F08142241", "L": "7F40404040",
    "M": "7F0204027F", "N": "7F0408107F", "O": "3E4141413E", "P": "7F09090906", "Q": "3E4151215E",
    "R": "7F09192946", "S": "4649494931", "T": "01017F0101", "U": "3F4040403F", "V": "1F2040201F",
    "W": "7F2018207F", "X": "6314081463", "Y": "0304780403", "Z": "6151494543", "[": "00007F4141",
    "\\": "0204081020", "]": "41417F0000", "^": "0402010204", "_": "4040404040", "`": "0001020400",
    "a": "2054545478", "b": "7F48444438", "c": "3844444420", "d": "384444487F", "e": "3854545418",
    "f": "087E090102", "g": "081454543C", "h": "7F08040478", "i": "00447D4000", "j": "2040443D00",
    "k": "007F102844", "l": "00417F4000", "m": "7C04180478", "n": "7C08040478", "o": "3844444438",
    "p": "7C14141408", "q": "081414187C", "r": "7C08040408", "s": "4854545420", "t": "043F444020",
    "u": "3C4040207C", "v": "1C2040201C", "w": "3C4030403C", "x": "4428102844", "y": "0C5050503C",
    "z": "4464544C44", "{": "0008364100", "|": "00007F0000", "}": "0041360800", "~": "0201020402",
}


# Lowercase with true descenders, as on the IIe: nine rows, the body on rows 2-6.
DESCENDERS = {
    "g": [0x118, 0x124, 0x124, 0x124, 0x0FC],
    "j": [0x080, 0x100, 0x100, 0x0FD, 0x000],
    "p": [0x1FC, 0x024, 0x024, 0x024, 0x018],
    "q": [0x018, 0x024, 0x024, 0x024, 0x1FC],
    "y": [0x11C, 0x120, 0x120, 0x120, 0x0FC],
}


def columns(ch):
    if ch in DESCENDERS:
        return DESCENDERS[ch]
    cols = GLYPHS.get(ch, GLYPHS["?"])
    return [int(cols[2 * c:2 * c + 2], 16) for c in range(5)]


def draw_dots(draw, text, x0, y0):
    for k, ch in enumerate(text):
        for c, bits in enumerate(columns(ch)):
            for r in range(9):
                if bits >> r & 1:
                    x = x0 + (k * 7 + c + 1) * DOT_W
                    y = y0 + (r + 1) * DOT_H
                    # a slightly smaller block than the dot pitch reads as a phosphor dot
                    draw.rectangle([x, y, x + DOT_W - 2, y + DOT_H - 2], fill=PHOSPHOR)


def card(lines):
    img = Image.new("RGB", (W, BAND), BG)
    draw = ImageDraw.Draw(img)
    draw.line([(TOP_W // 8, 2), (W - TOP_W // 8, 2)], fill=(38, 52, 69), width=2)
    y = (BAND - len(lines) * CELL_H) // 2 + 4
    for line in lines:
        draw_dots(draw, line, (W - len(line) * CELL_W) // 2, y)
        y += CELL_H
    return img


def cards_for(cue):
    """A cue wrapped at 40 columns, as consecutive cards of two rows, its time shared by length."""
    lines = textwrap.wrap(cue["text"], COLS)
    groups = [lines[k:k + ROWS] for k in range(0, len(lines), ROWS)]
    total = sum(len(" ".join(g)) for g in groups)
    t, out = cue["start"], []
    for g in groups:
        d = (cue["end"] - cue["start"]) * len(" ".join(g)) / total
        out.append((t, t + d, g))
        t += d
    return out


def band(video_in, cues, video_out, work):
    """video_in with the picture scaled above and the cues in the band below; its audio kept."""
    os.makedirs(work, exist_ok=True)
    card([]).save(os.path.join(work, "blank.png"))
    entries, t, n, hold = [], 0.0, 0, 0.25  # keep each card a little into the following pause
    timeline = [c for cue in cues for c in cards_for(cue)]
    for k, (a, b, lines) in enumerate(timeline):
        nxt = timeline[k + 1][0] if k + 1 < len(timeline) else b + hold
        b = min(b + hold, nxt)
        if a > t:
            entries.append(("blank.png", a - t))
        name = f"c{n:04}.png"
        card(lines).save(os.path.join(work, name))
        entries.append((name, b - a))
        t, n = b, n + 1
    entries.append(("blank.png", 2.0))
    listing = "ffconcat version 1.0\n" + "".join(f"file '{f}'\nduration {d:.3f}\n" for f, d in entries) + f"file '{entries[-1][0]}'\n"
    open(os.path.join(work, "band.ffconcat"), "w").write(listing)
    pad = (W - TOP_W) // 2
    graph = (f"[0:v]scale={TOP_W}:{TOP_H},pad={W}:{TOP_H}:{pad}:0:color=0x0b0f14[top];"
             f"[1:v]fps=30,format=yuv420p[band];[top][band]vstack=inputs=2,format=yuv420p[v]")
    subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", video_in,
                    "-f", "concat", "-safe", "0", "-i", os.path.join(work, "band.ffconcat"),
                    "-filter_complex", graph, "-map", "[v]", "-map", "0:a:0",
                    "-c:v", "libx264", "-preset", "medium", "-crf", "20", "-c:a", "copy", "-movflags", "+faststart",
                    "-shortest", video_out], check=True)
    return n
