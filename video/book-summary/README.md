# The book in an hour

`book-summary.mp4` (about an hour): LeanFM's book, *Requirements Logic*, summarized chapter by chapter
in the book's order, from the preface to the reference appendix. Each book chapter is one YouTube
chapter, given time in proportion to its weight. The narration summarizes in new, plain words; the
screen quotes the book only in headings.

Everything on screen is the book's own. Figures are rendered from `book/generated/<name>-dark.pdf` (or
its PNG). Listings and tables are read from `book/generated/<name>.tex`, a source in a single blue rule
and a tool's answer in a double gray rule, as the book prints them. Passages are cropped from
`book/main-dark.pdf`, found by their words with `pdftotext -bbox-layout`, so a rebuilt book still crops
the right lines, and a passage the book no longer has stops the build with its phrase. Where the book
shows a tool's answer, the same question is asked of LeanFM again during the capture and shown beside
it, labelled as such.

    make video-book-summary              # capture, then render, then listen
    make video-episode TARGET=book-summary   # the same, then the publishing dry run
    ONLY=c8_truth video/.conda/bin/python -I video/book-summary/produce.py   # one scene's still, in build/

`capture.py` serves LeanFM over stdio and asks: TicTacToe's draft and fixed protocol, Images answered
and its faithful rules, PlaceOrder's projection check, suggestions, strategies, knowledge and a crash,
and runs the requirements check over `examples/orders`. It keeps the answers in `data/capture.json`.
`produce.py` draws only the book and that file, with `video/scenes.py`. The make target ends with
`video/listen.py`, which transcribes the render and fails on a scene whose words were garbled or dropped.

Source: github.com/rfielding/leanFM. Book: rfielding.github.io/leanFM-dark.pdf.
