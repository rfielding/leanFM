"""Before a render: list what the narrator could say wrong in an episode's narration. After a render:
list the words Whisper heard differently in each scene (from video/listen.py's build/listen.json).

  python3 video/pronounce.py VIDEO_DIR            # words to reword, before rendering
  python3 video/pronounce.py VIDEO_DIR --heard    # what was misheard, after make video-NAME

Before a render it flags, as the voice will be given them (channel.spoken):
- heteronyms, words with two readings the voice may pick wrongly (read, lead, live, record, close...):
  reword them rather than respell them;
- numbers of five digits or more, read digit group by digit group: say them as words;
- runs of capitals, read as one word or letter by letter: check each is said as meant.
It loads the episode's produce.py only to collect its scenes' narration (ONLY=none draws nothing).
Exit 1 when a heteronym or a long number is found."""
import difflib
import json
import os
import re
import runpy
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

HETERONYMS = ("read lead leads live lives close closes record records present presents object objects minute wind wound "
              "tear tears bow bows row rows content desert refuse subject produce project projects invalid use separate "
              "estimate moderate permit permits conduct contract contracts progress increase decrease resume polish "
              "excuse house perfect rebel reject suspect alternate attribute compound conflict console convert digest "
              "entrance exploit insert insult invite protest recall transfer upset bass").split()
HET = re.compile(r"\b(" + "|".join(HETERONYMS) + r")\b", re.I)


def narrations(video_dir):
    import scenes
    import channel
    os.environ["ONLY"] = "none"
    sys.argv = [os.path.join(video_dir, "produce.py")]
    runpy.run_path(os.path.join(video_dir, "produce.py"))
    return [(i, channel.spoken(n)) for i, n, _ in scenes.scenes]


def before(video_dir):
    bad = 0
    for sid, text in narrations(video_dir):
        for m in HET.finditer(text):
            print(f"{sid}: heteronym '{m.group(0)}': …{text[max(0, m.start() - 40):m.end() + 30]}…".replace("\n", " "))
            bad += 1
        for m in re.finditer(r"\d[\d,]{4,}", text):
            print(f"{sid}: long number '{m.group(0)}': say it as words")
            bad += 1
        for m in re.finditer(r"\b[A-Z]{2,}\b", text):
            print(f"{sid}: capitals '{m.group(0)}': check how it is said")
    print(f"{bad} to reword" if bad else "nothing to reword")
    return 1 if bad else 0


def heard(video_dir):
    path = os.path.join(video_dir, "build", "listen.json")
    if not os.path.exists(path):
        sys.exit(f"{path} is missing: render the episode (make video-NAME runs video/listen.py)")
    # what each scene was meant to say: build/scenes.json, written by the same render
    said = {x["id"]: x.get("spoken") or x["narration"] for x in json.load(open(os.path.join(video_dir, "build", "scenes.json")))}
    for s in json.load(open(path)):
        if not isinstance(s, dict):
            continue
        meant = re.findall(r"[a-z]+", said.get(s.get("id"), "").lower())
        got = re.findall(r"[a-z]+", (s.get("heard") or "").lower())
        diffs = [(" ".join(meant[a:b]), " ".join(got[c:d]))
                 for op, a, b, c, d in difflib.SequenceMatcher(None, meant, got).get_opcodes() if op != "equal"]
        print(f"{s.get('id')} ({round(s.get('ratio', 0) * 100)}%): " + "; ".join(f"'{a}' heard '{b}'" for a, b in diffs))
    return 0


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    vd = os.path.abspath(sys.argv[1])
    sys.exit(heard(vd) if "--heard" in sys.argv[2:] else before(vd))
