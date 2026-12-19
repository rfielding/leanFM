# Synthetic, but sound — 05: Minus one twelfth, finitely

`make video-minus-twelfth` builds `minus-twelfth.mp4` from a real run (clause
`selfhost.video.minus-twelfth`). `MinusTwelfth.lean` states 1 + 2 + 3 + … and −1/12 with finite
partial sums only: the step at 2n, every n cancelling, the value of 1 − 2 + 3 − … fixed at 1/4 by its
own sums, the same −1/12 from `Sum_S` alone as an integral, and 1 + 13 + 13² + … converging to
−1/12 in the 13-adic numbers.

The file needs Mathlib, which LeanFM does not have. `capture.py` runs Lean in the Mathlib project
named by `MATHLIB_PROJECT` (default `~/code/lean`), read once at startup; it only runs
`lake env lean` and `make proof-steps` there and writes nothing into it. Every number on screen
comes from `data/capture.json`: Lean's messages, its axioms, its goals, and tables computed with
exact fractions, each identity the narration states checked during the capture.

The narrator, band and music are the series' (`video/series/synthetic-but-sound.json`).
Publish only after watching: `make video-publish TARGET=minus-twelfth`.
