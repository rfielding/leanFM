"""Listen to a narrated episode: transcribe its mp4 with faster-whisper (small.en, kept in
video/voices/whisper) and compare each scene's transcript with the words it was meant to say, as
written and as the voice was given them (channel.spoken). A scene whose words match poorly, or that
lost a run of words, is flagged: the voice garbled or dropped them. The scenes and their times are
the ones video/scenes.py's assemble wrote to build/scenes.json for the same render.

Usage: listen.py VIDEO_DIR [--warn] [--min RATIO] [--run N]
Exit 1 when a scene is flagged (0 with --warn). Writes build/listen.json. Memory-hungry: run it in a
capped scope (make video-lean-programming does)."""
import argparse
import difflib
import json
import os
import re
import subprocess
import sys
import wave

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODEL_DIR = os.path.join(ROOT, "video", "voices", "whisper")
ONES = "zero one two three four five six seven eight nine".split()


def words(text):
    """Lowercase words and numbers, punctuation dropped; a lone digit read as its word, so "2" and
    "two" agree, and dotted or hyphenated pieces split."""
    out = []
    for w in re.findall(r"[a-z0-9]+", text.lower().replace("'", "")):
        out.append(ONES[int(w)] if w.isdigit() and len(w) == 1 else w)
    return out


def compare(ref, heard):
    """The share of the reference matched, and the longest run of reference words not heard."""
    sm = difflib.SequenceMatcher(None, ref, heard, autojunk=False)
    blocks = sm.get_matching_blocks()
    matched = sum(b.size for b in blocks)
    gap, at, longest = 0, 0, (0, 0)
    for b in blocks:
        gap = b.a - at
        if gap > longest[0]:
            longest = (gap, at)
        at = b.a + b.size
    return (matched / len(ref) if ref else 1.0), longest


def transcribe(mp4, work):
    wav = os.path.join(work, "listen.wav")
    subprocess.run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", mp4, "-ac", "1", "-ar", "16000",
                    "-c:a", "pcm_s16le", wav], check=True)
    import numpy as np
    from faster_whisper import WhisperModel
    with wave.open(wav) as w:
        samples = np.frombuffer(w.readframes(w.getnframes()), np.int16).astype(np.float32) / 32768
    os.remove(wav)
    model = WhisperModel("small.en", device="cpu", compute_type="int8", download_root=MODEL_DIR)
    segs, _ = model.transcribe(samples, beam_size=5, word_timestamps=True, vad_filter=False)
    return [(w.start, w.word) for s in segs for w in (s.words or [])]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("video_dir")
    ap.add_argument("--warn", action="store_true", help="report flagged scenes but exit 0")
    ap.add_argument("--min", type=float, default=0.8, help="the least share of a scene's words that must be heard")
    ap.add_argument("--run", type=int, default=6, help="the most consecutive words a scene may lose")
    a = ap.parse_args()
    vd = os.path.abspath(a.video_dir); work = os.path.join(vd, "build")
    ep = json.load(open(os.path.join(vd, "episode.json")))
    mp4 = os.path.join(vd, ep["video"])
    scenes = json.load(open(os.path.join(work, "scenes.json")))
    if os.path.getmtime(os.path.join(work, "scenes.json")) > os.path.getmtime(mp4) + 5:
        sys.exit(f"{work}/scenes.json is newer than {mp4}: they are not one render")
    heard = transcribe(mp4, work)
    report, flagged = [], []
    for k, sc in enumerate(scenes):
        end = scenes[k + 1]["start"] if k + 1 < len(scenes) else 1e9
        got = " ".join(w for t, w in heard if sc["start"] <= t < end)
        hw = words(got)
        best = None
        for form in ("narration", "spoken"):
            ref = words(sc[form])
            ratio, (gap, at) = compare(ref, hw)
            cand = {"ratio": round(ratio, 3), "lost": gap, "lostWords": " ".join(ref[at:at + gap]), "as": form}
            if best is None or (cand["ratio"], -cand["lost"]) > (best["ratio"], -best["lost"]):
                best = cand
        bad = best["ratio"] < a.min or best["lost"] > a.run
        report.append({"id": sc["id"], "start": sc["start"], **best, "heard": got.strip(), "flagged": bad})
        if bad:
            flagged.append(sc["id"])
        m, s = divmod(int(sc["start"]), 60)
        print(f"{'FLAG' if bad else 'ok  '} {m}:{s:02d} {sc['id']:<14} heard {best['ratio']:.0%}"
              + (f"; lost {best['lost']} words: {best['lostWords']!r}" if best["lost"] > 2 else ""), flush=True)
    json.dump(report, open(os.path.join(work, "listen.json"), "w"), indent=1, ensure_ascii=False)
    for r in report:
        if r["flagged"]:
            print(f"\n{r['id']} was heard as:\n  {r['heard']}")
    print(f"\n{len(scenes) - len(flagged)} of {len(scenes)} scenes heard as written"
          + (f"; FLAGGED: {', '.join(flagged)}" if flagged else ""))
    sys.exit(1 if flagged and not a.warn else 0)


if __name__ == "__main__":
    main()
