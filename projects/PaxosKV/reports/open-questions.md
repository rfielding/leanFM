# PaxosKV: open questions

Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.
Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.

## Which message is meant

- quorum-write: scenario 5.1 (Last committed slot wins / Disagreeing replicas): which message of QuorumWrite does WHEN "two replicas hold different values for one key" mean? Bind the phrase to it in leanfm-terms.json
- quorum-write: scenario 6.1 (An acknowledged write survives a total shutdown / Total shutdown): which message of QuorumWrite does WHEN "every replica shuts down after a write was acknowledged" mean? Bind the phrase to it in leanfm-terms.json
- quorum-write: scenario 7.1 (A write is answered under message loss and reordering / Lossy network): which message of QuorumWrite does WHEN "replica messages are lost or reordered" mean? Bind the phrase to it in leanfm-terms.json
- recovery: scenario 3.1 (Possibly one replica unavailable / Replica down): which message of Recovery does WHEN "a replica stops answering" mean? Bind the phrase to it in leanfm-terms.json
- takeover: scenario 2.1 (A takeover always finishes / Takeover finishes): which message of Takeover does WHEN "a new leader starts a takeover" mean? Bind the phrase to it in leanfm-terms.json

## Not translated yet

- none
