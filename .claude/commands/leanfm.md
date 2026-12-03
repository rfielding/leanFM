---
description: LeanFM tasks while arguing about a specification - view a .leanfm file, go back to a numbered diagram, check, build a video
argument-hint: view FILE [PART] | diagram [N] [what to change] | gaps FILE | spec FILE [SERVICE] | check | video NAME
---

Do the LeanFM task `$ARGUMENTS` (clause selfhost.mcp.diagrams), with the LeanFM MCP server (`make serve`
or `make serve-dev` running; start it in the background if it is not).

- `view FILE [PART]`: call `protocol_view` with `project` (LeanFM unless FILE is under `projects/NAME/`)
  and `file` (FILE relative to the project), and `node` when PART names a part (find it in the answer's
  tree by its label). Say the diagram's number from the answer ("Diagram 22: ..."). In a Claude Code
  session the view does not draw inline, so also open it in the browser pane at
  `http://127.0.0.1:8080/view?view=protocol&project=P&file=F&node=N&mode=inline`.
  When the answer's `unhandled.questions` is not empty, put those questions to the person, a few at a
  time with the diagram number of the part each message is in ("Diagram 25: the protocol allows Close,
  and no requirement says what follows it. What must?"). Write a requirement only from their answer;
  never invent what follows. A question with `ears` offers the EARS sentence the protocol already proves
  (its `formula`); show it, and write it as a requirement only when the person accepts it.
- `diagram N [what to change]`: call `diagram {n: N}`. It answers the file, the part's label path and
  its lines now, redrawn from the current text, and whether the text changed since diagram N was drawn.
  When a change is asked for ("label o: ...", "there needs to be an error handling case"), edit exactly
  those lines of that file, keep the protocol's syntax (check it with `session_check` with project and
  file), then show the part again with `protocol_view` so the person sees the new diagram and its number.
  Open `http://127.0.0.1:8080/view?view=protocol&diagram=N&mode=inline` in the browser pane to show it.
- `diagram` with no number: call `diagram {}` and show its list (each diagram's number, protocol and part, newest
  first), so the person can pick the one they mean.
- `gaps FILE`: call `protocol_view` with `project` and `file` and read `unhandled`: the messages the
  protocol allows that no requirement names. List them as a short table (label, line), then for the
  first three call `protocol_view` with `node` set to that message's node (from the tree, the message
  node whose `first` is the line) so each has a diagram number, and ask its question. Write
  requirements only from the person's answers. The same list comes from `make requirements-check`.
- `spec FILE [SERVICE]`: run `make spec-video FILE=F` (with `PROJECT=P` when FILE is under
  `projects/P/`, FILE then relative to that project, and `SERVICE=Label:20ms,...` when given), then
  send the video it wrote (`.cache/spec-video/<name>/<Protocol>.mp4` under the project's root) to the
  person. It is a prompt for the code, never published.
- `check`: run `make test` (the short tier) and report what passed; CI runs `make check`.
- `video NAME`: run `make video-episode TARGET=NAME` and send the built mp4 to the person to watch.
  Never run `make video-publish`: the person publishes after watching, typing yes themselves.

Diagram numbers belong to the project (`.cache/diagrams.jsonl`); a number always names the same part of
the same protocol, found again by its label path after edits.
