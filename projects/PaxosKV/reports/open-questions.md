# PaxosKV: open questions

Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.
Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.

## Which message is meant

- quorum-write: scenario 5.1 (Last committed slot wins / Disagreeing replicas): which message of QuorumWrite does WHEN "two replicas hold different values for one key" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- quorum-write: scenario 6.1 (An acknowledged write survives a total shutdown / Total shutdown): which message of QuorumWrite does WHEN "every replica shuts down after a write was acknowledged" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- quorum-write: scenario 7.1 (A write is answered under message loss and reordering / Lossy network): which message of QuorumWrite does WHEN "replica messages are lost or reordered" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- recovery: scenario 3.1 (Possibly one replica unavailable / Replica down): which message of Recovery does WHEN "a replica stops answering" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline

## Not translated yet

- none

## Possible, and named by no scenario: what must follow each?

- `Unavailable` The protocol lets Restarted follow it. Offered, proved over Recovery: WHEN `Unavailable` is sent THE SYSTEM SHALL send `Restarted` next (stronglyImplies (on Unavailable) (allNext (on Restarted)))
- `Propose` The protocol lets Assign follow it. Offered, proved over QuorumWrite: WHEN `Propose` is sent THE SYSTEM SHALL send `Assign` next (stronglyImplies (on Propose) (allNext (on Assign)))
- `Assign` The protocol lets Fsync or Accept follow it. Offered, proved over QuorumWrite: WHEN `Assign` is sent THE SYSTEM SHALL send `Fsync` or `Accept` next (stronglyImplies (on Assign) (allNext (or (on Fsync) (on Accept))))
- `Fsync` The protocol lets Accept, DurableAccepted, PutResult or PutResponse follow it, or may stop.
- `Prepare` The protocol lets Promise, Prepare, Accept or DurableAccepted follow it. Offered, proved over Takeover: WHEN `Prepare` is sent THE SYSTEM SHALL send `Promise` or `Prepare` or `Accept` or `DurableAccepted` next (stronglyImplies (on Prepare) (allNext (or (on Promise) (on Prepare) (on Accept) (on DurableAccepted))))
