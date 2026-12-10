# Lean as a programming language

`lean-programming.mp4` (about six minutes): LeanFM's server followed from the TCP socket to an MCP
tool (Std.Async.TCP, bind, listen and a `partial def` accept loop in `Server.lean`; a receive racing a
timer; the `/mcp` route; `dispatchJsonCore` in `LeanFM/MCP.lean`; the `initialize`d `IO.Ref` caches),
one real request written to the socket, the same constructs run in `Constructs.lean`, and their use
across LeanFM counted. Then the temporal parts as CTL over PaxosKV's protocols (strong and weak
implication, `allowing (crashed R)`), and the TLA-like parts in Lean: `handled by`, `exploreHandler`
configured as TLC is, beside TLC run on `Board.tla`, and `Assume`; and what is not covered.

    make video-lean-programming          # capture, then render
    make video-episode TARGET=lean-programming   # the same, then the publishing dry run
    ONLY=crash video/.conda/bin/python -I video/lean-programming/produce.py   # one scene's still, in build/

`capture.py` cuts every excerpt from the source by the definition it belongs to, so a changed server
changes the video or stops the capture. It starts `leanfm-server` on a port the system picks for the
exchange, serves LeanFM over stdio for the CTL answers, elaborates GoServer's board files with a tail
that prints the exploration, and runs TLC. `produce.py` draws only what `data/capture.json` holds,
with `video/scenes.py`. `make video-check` compiles `Constructs.lean`.

Source: github.com/rfielding/leanFM. Book: rfielding.github.io/leanFM-dark.pdf.
