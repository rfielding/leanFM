# Synthetic, but sound — 04: Lean over TLA+, search becomes proof

`make video-search-to-proof` builds `search-to-proof.mp4` (about 8 minutes) from real runs
(clause `selfhost.video.search-to-proof`). PaxosKV's voting is written in TLA+
(`projects/PaxosKV/spec/tla/Voting.tla`) and in Lean (`projects/PaxosKV/spec/Voting.lean`); TLC and
`LeanFM.Inductive.explore` count the same states on every instance both finish; the counts grow past a
million; Houdini picks the invariant; Lean states the four goals; the assistant's first draft
(`drafts/Voting.lean`) and Lean's errors stand beside the checked proof of `agreement`, which covers
every size.

As in seLean's episodes 01 to 03, it opens and closes with "Synthetic, but sound" and shows the
narration in an Apple IIe-style band (`video/subtitles.py`). `episode.json` names the narrator (a deep
voice with a short echo, and longer pauses) and the music (`projects/Maqam`'s `meshuggah.mq`,
rendered by the Maqam engine and ducked under the voice). `video/listen.py` checks every scene is
heard as written. Publish only after watching: `make video-publish TARGET=search-to-proof`.
