# Checking specs with LeanFM

This workspace's MCP server `leanfm` checks requirements deterministically. Write specs so that it can.

- Write acceptance criteria in EARS, and name a protocol's messages in backquotes.
- A feature is event-driven: WHEN `Trigger` THE SYSTEM SHALL `Response`. LeanFM reads it as
  (leadsTo (on Trigger) (on Response)): the trigger must be able to happen.
- A guarantee is unwanted behavior: IF `Trigger` THEN THE SYSTEM SHALL `Response`. LeanFM reads it as
  (weaklyImplies (on Trigger) (inevitably (on Response))): a trigger that never happens is fine.
- A prohibition: WHEN `Trigger` THE SYSTEM SHALL NOT send `Response`. LeanFM reads it as
  (weaklyImplies (on Trigger) (never (on Response))), a guarantee.
- Every backquoted name must be a message of the protocol the spec speaks of. A deadline, a count or an
  exception (within 2 seconds, at least 3 times, unless), or a trigger that is a message not sent, is not
  translated yet: such a criterion stays unproved.
- In tasks.md, end each task with a `_Requirements: N.k_` line naming the criteria it answers.
- After writing or changing a spec, call `kiro_check` with the protocol file the criteria speak of. Do not
  tick a task until kiro_check proves its criteria; a disproved criterion comes back with the path that
  breaks it, and is a reason to change the requirement or the protocol, never to tick the task anyway.
- To ask whether the system could satisfy the criteria at all, call `kiro_check` with `system`, the roles
  that are the system: it names any conflict core and says which failures the system could fix.
