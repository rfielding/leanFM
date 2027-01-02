# LeanFM: open questions

Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.
Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.

## Which message is meant

- openspec-check: scenario 2.1 (Translate scenarios by their words / A scenario naming no message): which message of McpCall does WHEN "a scenario names no message and speaks of no start or end of the conversation" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline

## Not translated yet

- none

## Possible, and named by no scenario: what must follow each?

- `Initialize` The protocol lets Initialized follow it. Offered, proved over McpGrammar: WHEN `Initialize` is sent THE SYSTEM SHALL send `Initialized` next (stronglyImplies (on Initialize) (allNext (on Initialized)))
- `ListTools` The protocol lets Tools follow it. Offered, proved over McpGrammar: WHEN `ListTools` is sent THE SYSTEM SHALL send `Tools` next (stronglyImplies (on ListTools) (allNext (on Tools)))
- `Tools` The protocol lets ProjectView, SessionTool or Bye follow it. Offered, proved over McpGrammar: WHEN `Tools` is sent THE SYSTEM SHALL send `ProjectView` or `SessionTool` or `Bye` next (stronglyImplies (on Tools) (allNext (or (on ProjectView) (on SessionTool) (on Bye))))
- `Shown` The protocol lets ProjectView, SessionTool or Bye follow it. Offered, proved over McpGrammar: WHEN `Shown` is sent THE SYSTEM SHALL send `ProjectView` or `SessionTool` or `Bye` next (stronglyImplies (on Shown) (allNext (or (on ProjectView) (on SessionTool) (on Bye))))
- `PageShown` The protocol lets ProjectView, SessionTool or Bye follow it. Offered, proved over McpGrammar: WHEN `PageShown` is sent THE SYSTEM SHALL send `ProjectView` or `SessionTool` or `Bye` next (stronglyImplies (on PageShown) (allNext (or (on ProjectView) (on SessionTool) (on Bye))))
- `Checked` The protocol lets ProjectView, SessionTool or Bye follow it. Offered, proved over McpGrammar: WHEN `Checked` is sent THE SYSTEM SHALL send `ProjectView` or `SessionTool` or `Bye` next (stronglyImplies (on Checked) (allNext (or (on ProjectView) (on SessionTool) (on Bye))))
- `Bye` The protocol lets ByeDone follow it. Offered, proved over McpGrammar: WHEN `Bye` is sent THE SYSTEM SHALL send `ByeDone` next (stronglyImplies (on Bye) (allNext (on ByeDone)))
- `Open` The protocol lets ProjectView follow it.
- `ReadRoot` The protocol lets Listing follow it. Offered, proved over LeanFMMcp: WHEN `ReadRoot` is sent THE SYSTEM SHALL send `Listing` next (stronglyImplies (on ReadRoot) (allNext (on Listing)))
- `Listing` The protocol lets Shown or TooLarge follow it.
- `Render` The protocol lets Page, Load or Close follow it.
- `ReadPage` The protocol lets Items follow it. Offered, proved over LeanFMMcp: WHEN `ReadPage` is sent THE SYSTEM SHALL send `Items` next (stronglyImplies (on ReadPage) (allNext (on Items)))
- `Items` The protocol lets PageShown or OverBound follow it.
- `ReadFile` The protocol lets FileText follow it. Offered, proved over LeanFMMcp: WHEN `ReadFile` is sent THE SYSTEM SHALL send `FileText` next (stronglyImplies (on ReadFile) (allNext (on FileText)))
- `FileText` The protocol lets ReadLog follow it.
- `ReadLog` The protocol lets LogLines follow it. Offered, proved over LeanFMMcp: WHEN `ReadLog` is sent THE SYSTEM SHALL send `LogLines` next (stronglyImplies (on ReadLog) (allNext (on LogLines)))
- `LogLines` The protocol lets Checked or NotListed follow it.
- `Close` The protocol lets Done follow it.
- `Done` The protocol lets Open or Quit follow it. Offered, proved over LeanFMMcp: WHEN `Done` is sent THE SYSTEM SHALL send `Open` or `Quit` next (stronglyImplies (on Done) (allNext (or (on Open) (on Quit))))
