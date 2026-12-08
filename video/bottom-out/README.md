# Bottoming out

`bottom-out.mp4`: interaction diagrams reduce to CTL, checked in linear time; under GoServer's
protocol the handler of one message is a function, and every step of a move is shown on the board as
`projects/GoServer/spec/Board.lean` computes it; TLC beside Lean's handler exploration; a real
11 by 11 game of four bots; and what remains, base cases and induction.

    make video-bottom-out

`capture.py` saves every answer from real runs into `data/`: LeanFM's tools over stdio, the ratio
test, `spec/Board.lean` with `steps.leantail` appended and elaborated, TLC on copies of
`spec/Board.tla`, the bots' game (`games/main.go`) and `scripts/scenario_check.py`. `produce.py`
narrates from that capture only, with `video/scenes.py`. Source: github.com/rfielding/leanFM.
Book: rfielding.github.io/leanFM-dark.pdf.
