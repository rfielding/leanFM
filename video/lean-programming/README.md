# Lean as a programming language

`lean-programming.mp4` (about eight minutes): LeanFM's server followed from the TCP socket to an MCP
tool (`Server.lean`, `LeanFM/MCP.lean`), one real request written to the socket, and the constructs
it uses run in `Constructs.lean` and counted across LeanFM. Then dependent types, where proof code and
application code meet: `Fin` and indexing with no run-time check (the compiled code Lean prints, with
its erased proofs), a proof as a structure field, decoding a move from JSON into a proof in GoServer's
board, a return type that depends on an argument, propositions as types, a function and a theorem
about the same function side by side (in `Constructs.lean`, LeanFM's handler library and GoServer's
handler), decide against a proof, and where proving stops. Then the temporal parts as CTL over
PaxosKV's protocols, the TLA-like parts in Lean (`exploreHandler` beside TLC, `Assume`), and what is
not covered. `mistakes/` holds the files the video shows failing to compile.

    make video-lean-programming          # capture, then render
    make video-episode TARGET=lean-programming   # the same, then the publishing dry run
    ONLY=crash video/.conda/bin/python -I video/lean-programming/produce.py   # one scene's still, in build/

`capture.py` cuts every excerpt from the source by the definition it belongs to, so a changed server
changes the video or stops the capture. It starts `leanfm-server` on a port the system picks for the
exchange, serves LeanFM over stdio for the CTL answers, elaborates GoServer's board files with a tail
that prints the exploration, and runs TLC. `produce.py` draws only what `data/capture.json` holds,
with `video/scenes.py`. `make video-check` compiles `Constructs.lean`. The make target ends with `video/listen.py`, which
transcribes the render and fails on a scene whose words were garbled or dropped.

Source: github.com/rfielding/leanFM. Book: rfielding.github.io/leanFM-dark.pdf.
