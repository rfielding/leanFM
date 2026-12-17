"""The channel's rules for every episode (clause selfhost.video.channel), without drawing: an episode's
file, the narrator's pauses, the bibliography and the book sections it cites, and the YouTube metadata
its build writes. video/scenes.py draws and assembles; scripts/youtube_publish.py uploads."""
import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO_URL = "https://github.com/rfielding/leanFM"
BOOK_URL = "https://rfielding.github.io/leanFM-dark.pdf"

# the narrator: one voice, one pace, and a pause after every sentence, paragraph and section
VOICE = "en_US-ryan-high"
LENGTH_SCALE = "1.08"
PITCH = "0.82"  # about three and a half semitones below the voice as Piper speaks it
SENTENCE_PAUSE, PARAGRAPH_PAUSE, SECTION_PAUSE = 0.5, 1.0, 1.4

CATEGORY_SCIENCE_TECHNOLOGY = "28"

# words the voice misreads, respelled for it alone: the screen and the description keep the real word
SPOKEN = [(r"\b127\.0\.0\.1\b", "1 27 dot 0 dot 0 dot 1"), (r"\babbrev\b", "a brev"), (r"\beval\b", "ee val"),
          (r"\bAsync\b", "ay sink"), (r"\bStd\b", "standard"), (r"\bfor ever\b", "forever"),
          (r"\blive at\b", "liv at"), (r"\blive in\b", "liv in"), (r"\blive on\b", "liv on"),
          (r"\bI/O\b", "eye oh"), (r"\bKv(\d)\b", r"kay vee \1"), (r"\bPaxosKV\b", "Paxos K V"), (r"\bGoServer\b", "Go server"), (r"\bMCP\b", "em see pee"),
          (r"\bKiro\b", "Kee-ro")]


def spoken(text):
    """A narration as the voice should say it (SPOKEN): the written words stay as they are elsewhere."""
    for pattern, said in SPOKEN:
        text = re.sub(pattern, said, text)
    return text


def paragraphs(narration):
    """A scene's narration as its paragraphs: blank lines separate them."""
    return [" ".join(p.split()) for p in re.split(r"\n\s*\n", narration) if p.strip()]


ACCENTS = {'"': {"a": "ä", "o": "ö", "u": "ü", "A": "Ä", "O": "Ö", "U": "Ü"}, "'": {"e": "é", "a": "á", "i": "í", "o": "ó", "u": "ú", "E": "É"},
           "`": {"e": "è", "a": "à"}, "~": {"n": "ñ", "a": "ã", "o": "õ"}, "^": {"o": "ô", "e": "ê"}}


def delatex(s):
    """A bibliography field as plain text: accents as letters (Kr\\"oger as Kröger), dashes, no braces."""
    s = re.sub(r"\\([\"'`~^])\{?(\w)\}?", lambda m: ACCENTS.get(m.group(1), {}).get(m.group(2), m.group(2)), s)
    s = re.sub(r"\\c\{?c\}?", "ç", s).replace("---", "—").replace("--", "–").replace("\\&", "&")
    return re.sub(r"[{}]", "", s)


def bibliography(path=os.path.join(ROOT, "book", "references.bib")):
    """Each entry of references.bib: key -> (authors, title, year), braces removed."""
    text = open(path, encoding="utf-8").read()
    out = {}
    for m in re.finditer(r"@\w+\s*\{\s*([^,\s]+)\s*,(.*?)\n\}", text, re.S):
        key, body = m.group(1), m.group(2)
        def field(name):
            f = re.search(rf"\b{name}\s*=\s*[{{\"](.*?)[}}\"]\s*,?\s*\n", body, re.S | re.I)
            return delatex(" ".join(f.group(1).split())) if f else ""
        out[key] = (field("author").replace(" and ", ", "), field("title"), field("year"))
    return out


def book_sections(root=os.path.join(ROOT, "book", "chapters")):
    """Each labelled chapter or section of the book: label -> its title."""
    out = {}
    for name in sorted(os.listdir(root)):
        if not name.endswith(".tex"):
            continue
        text = open(os.path.join(root, name), encoding="utf-8").read()
        for m in re.finditer(r"\\(?:chapter|section|subsection)\*?\{([^}]*)\}\s*\\label\{([^}]*)\}", text):
            out[m.group(2)] = m.group(1)
    return out


def load_episode(video_dir, bib=None, sections=None):
    """The episode a video directory declares, checked: every bibliography key, source file and book
    section it cites must exist, or the build stops naming it."""
    path = os.path.join(video_dir, "episode.json")
    ep = json.load(open(path, encoding="utf-8"))
    for k in ["video", "title", "summary"]:
        if not isinstance(ep.get(k), str) or not ep[k].strip():
            raise SystemExit(f"{path}: {k} must be a non-empty string")
    if len(ep["title"]) > 100:
        raise SystemExit(f"{path}: the title is {len(ep['title'])} characters; YouTube allows 100")
    bib = bibliography() if bib is None else bib
    sections = book_sections() if sections is None else sections
    for key in ep.get("bibliography", []):
        if key not in bib:
            raise SystemExit(f"{path}: bibliography key {key} is not in book/references.bib")
    for f in ep.get("code", []):
        if not os.path.exists(os.path.join(ROOT, f)):
            raise SystemExit(f"{path}: source file {f} does not exist")
    for s in ep.get("book", []):
        if s not in sections:
            raise SystemExit(f"{path}: book section {s} is not a label of the book")
    if ep.get("series"):
        # an episode of a series takes the series' narrator and music, its own settings winning
        sp = os.path.join(ROOT, "video", "series", ep["series"]["name"] + ".json")
        if not os.path.exists(sp):
            raise SystemExit(f"{path}: series {ep['series']['name']} has no {sp}")
        s = json.load(open(sp, encoding="utf-8"))
        nums = [x["number"] for x in s["episodes"]]
        if ep["series"]["number"] not in nums:
            raise SystemExit(f"{path}: episode {ep['series']['number']} is not listed in {sp}")
        ep["narrator"] = {**s.get("narrator", {}), **ep.get("narrator", {})}
        if s.get("music") or ep.get("music"):
            ep["music"] = {**s.get("music", {}), **ep.get("music", {})}
        ep["series_info"] = s
    return ep


def cite(entry):
    authors, title, year = entry
    return f"{authors}. {title}. {year}." if authors else f"{title}. {year}."


def stamp(seconds):
    s = int(seconds)
    return f"{s // 3600}:{s % 3600 // 60:02d}:{s % 60:02d}" if s >= 3600 else f"{s // 60}:{s % 60:02d}"


def youtube_metadata(ep, chapters, bib=None, sections=None):
    """The metadata an upload sends, from the episode and its scenes' (start seconds, title): the
    description carries the summary, the addresses, the chapters, and what the episode cites; the
    video is public, not made for kids, and published at once."""
    bib = bibliography() if bib is None else bib
    sections = book_sections() if sections is None else sections
    lines = [ep["summary"].strip(), "", f"Source: {REPO_URL}", f"The book: {BOOK_URL}", ""]
    if chapters:
        lines.append("Chapters")
        lines += [f"{stamp(t)} {title}" for t, title in chapters]
        lines.append("")
    if ep.get("book"):
        lines.append("In the book")
        lines += [f"- {sections[s]}" for s in ep["book"]]
        lines.append("")
    if ep.get("code"):
        lines.append("Code shown")
        lines += [f"- {REPO_URL}/blob/main/{f}" for f in ep["code"]]
        lines.append("")
    if ep.get("bibliography"):
        lines.append("Bibliography")
        lines += [f"- {cite(bib[k])}" for k in ep["bibliography"]]
    description = "\n".join(lines).strip()
    if len(description.encode("utf-8")) > 5000:
        raise SystemExit(f"the description is {len(description.encode('utf-8'))} bytes; YouTube allows 5000")
    return {
        "snippet": {"title": ep["title"], "description": description, "tags": ep.get("tags", []),
                    "categoryId": CATEGORY_SCIENCE_TECHNOLOGY, "defaultLanguage": "en", "defaultAudioLanguage": "en"},
        "status": {"privacyStatus": "public", "selfDeclaredMadeForKids": False, "embeddable": True,
                   "license": "youtube"},
    }


def self_test():
    assert paragraphs("One. Two.\n\nThree.\n \nFour  five.") == ["One. Two.", "Three.", "Four five."]
    bib = bibliography()
    assert "clarke1986automatic" in bib and bib["clarke1986automatic"][2] == "1986", bib.get("clarke1986automatic")
    assert bib["kroger2008temporal"][0].startswith("Kröger"), bib["kroger2008temporal"]
    assert all("\\" not in a + t for a, t, _ in bib.values()), "a bibliography field kept a LaTeX escape"
    secs = book_sections()
    assert secs.get("ch:gallery") == "Gallery"
    ep = {"video": "t.mp4", "title": "T", "summary": "S.", "book": ["ch:gallery"], "code": ["LeanFM/CTL.lean"],
          "bibliography": ["clarke1986automatic"], "tags": ["CTL"]}
    meta = youtube_metadata(ep, [(0, "Title"), (61.5, "Two"), (3725, "Three")], bib, secs)
    d = meta["snippet"]["description"]
    assert meta["status"] == {"privacyStatus": "public", "selfDeclaredMadeForKids": False, "embeddable": True, "license": "youtube"}
    assert meta["snippet"]["categoryId"] == "28" and meta["snippet"]["title"] == "T"
    assert REPO_URL in d and BOOK_URL in d and "0:00 Title" in d and "1:01 Two" in d and "1:02:05 Three" in d
    assert "- Gallery" in d and f"{REPO_URL}/blob/main/LeanFM/CTL.lean" in d and "1986." in d
    print("ok: channel self-test (paragraphs, bibliography, book sections, YouTube metadata)")


def episodes():
    """Every video directory that declares an episode."""
    d = os.path.join(ROOT, "video")
    return sorted(os.path.join(d, x) for x in os.listdir(d) if os.path.exists(os.path.join(d, x, "episode.json")))


if __name__ == "__main__":
    self_test()
    for e in episodes():
        load_episode(e)
    print(f"ok: {len(episodes())} episode(s) cite only bibliography keys, source files and book sections that exist")
