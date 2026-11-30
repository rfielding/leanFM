# OpenSpec, checked by LeanFM

`openspec-checked.mp4` (about three minutes) shows the OpenSpec support: structure checked from the
files alone, scenarios decided over a protocol, the drawings, the requirements judged as a game,
LeanFM checking its own `openspec/`, a fresh `project_init` project passing `make check`, and the
measured evidence that checking is linear in the formula.

    make video-openspec

`capture.py` serves LeanFM over stdio (no `make serve`), saves every tool's real answer and drawing to
`data/`, runs a fresh project's `make check` in a temporary root, and runs `leanfm-ctl-ratio` into
`data/`, so the ratio test is measured during the capture. `produce.py` draws one picture per scene from
`data/capture.json`, narrates it with the local Piper voice, and checks that the video's first frame is
the title card. Source: github.com/rfielding/leanFM. Book: rfielding.github.io/leanFM-dark.pdf.
