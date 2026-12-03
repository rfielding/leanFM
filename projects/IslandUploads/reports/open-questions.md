# IslandUploads: open questions

Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.
Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.

## Which message is meant

- service-level: scenario 1.1 (At any load the service moves at least 15 MB/s / Busy service): which message of Process does WHEN "many uploads are in flight" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline

## Not translated yet

- none

## Possible, and named by no scenario: what must follow each?

- `CelebrityResult` The protocol lets ExtractRequest, ExtractResult, TranslateRequest, NoText, TranslateResult or Processed follow it. Offered, proved over Process: WHEN `CelebrityResult` is sent THE SYSTEM SHALL send `ExtractRequest` or `ExtractResult` or `TranslateRequest` or `NoText` or `TranslateResult` or `Processed` next (stronglyImplies (on CelebrityResult) (allNext (or (on ExtractRequest) (on ExtractResult) (on TranslateRequest) (on NoText) (on TranslateResult) (on Processed))))
- `NoFace` The protocol lets ExtractRequest, ExtractResult, TranslateRequest, NoText, TranslateResult or Processed follow it. Offered, proved over Process: WHEN `NoFace` is sent THE SYSTEM SHALL send `ExtractRequest` or `ExtractResult` or `TranslateRequest` or `NoText` or `TranslateResult` or `Processed` next (stronglyImplies (on NoFace) (allNext (or (on ExtractRequest) (on ExtractResult) (on TranslateRequest) (on NoText) (on TranslateResult) (on Processed))))
- `ExtractRequest` The protocol lets LabelRequest, ExtractResult, LabelResult, CelebrityRequest, NoFace or CelebrityResult follow it. Offered, proved over Process: WHEN `ExtractRequest` is sent THE SYSTEM SHALL send `LabelRequest` or `ExtractResult` or `LabelResult` or `CelebrityRequest` or `NoFace` or `CelebrityResult` next (stronglyImplies (on ExtractRequest) (allNext (or (on LabelRequest) (on ExtractResult) (on LabelResult) (on CelebrityRequest) (on NoFace) (on CelebrityResult))))
- `TranslateResult` The protocol lets LabelRequest, LabelResult, CelebrityRequest, NoFace, CelebrityResult or Processed follow it. Offered, proved over Process: WHEN `TranslateResult` is sent THE SYSTEM SHALL send `LabelRequest` or `LabelResult` or `CelebrityRequest` or `NoFace` or `CelebrityResult` or `Processed` next (stronglyImplies (on TranslateResult) (allNext (or (on LabelRequest) (on LabelResult) (on CelebrityRequest) (on NoFace) (on CelebrityResult) (on Processed))))
- `NoText` The protocol lets LabelRequest, LabelResult, CelebrityRequest, NoFace, CelebrityResult or Processed follow it. Offered, proved over Process: WHEN `NoText` is sent THE SYSTEM SHALL send `LabelRequest` or `LabelResult` or `CelebrityRequest` or `NoFace` or `CelebrityResult` or `Processed` next (stronglyImplies (on NoText) (allNext (or (on LabelRequest) (on LabelResult) (on CelebrityRequest) (on NoFace) (on CelebrityResult) (on Processed))))
- `JobRequest` The protocol lets JobResult or JobFailed follow it. Offered, proved over Derive: WHEN `JobRequest` is sent THE SYSTEM SHALL send `JobResult` or `JobFailed` next (stronglyImplies (on JobRequest) (allNext (or (on JobResult) (on JobFailed))))
- `JobResult` The protocol may stop after it.
- `JobFailed` The protocol may stop after it.
- `ApiRequest` The protocol lets ApiForward or AccessDenied follow it. Offered, proved over Forward: WHEN `ApiRequest` is sent THE SYSTEM SHALL send `ApiForward` or `AccessDenied` next (stronglyImplies (on ApiRequest) (allNext (or (on ApiForward) (on AccessDenied))))
- `ApiForward` The protocol lets ApiReply follow it. Offered, proved over Forward: WHEN `ApiForward` is sent THE SYSTEM SHALL send `ApiReply` next (stronglyImplies (on ApiForward) (allNext (on ApiReply)))
- `ApiReply` The protocol lets ApiResponse follow it. Offered, proved over Forward: WHEN `ApiReply` is sent THE SYSTEM SHALL send `ApiResponse` next (stronglyImplies (on ApiReply) (allNext (on ApiResponse)))
- `ApiResponse` The protocol may stop after it.
- `WsUpgrade` The protocol lets WsUpgrade, AccessDenied or WsAccepted follow it. Offered, proved over Socket: WHEN `WsUpgrade` is sent THE SYSTEM SHALL send `WsUpgrade` or `AccessDenied` or `WsAccepted` next (stronglyImplies (on WsUpgrade) (allNext (or (on WsUpgrade) (on AccessDenied) (on WsAccepted))))
- `WsAccepted` The protocol lets WsAccepted, FrameUp, CloseUp, FrameDown or CloseDown follow it. Offered, proved over Socket: WHEN `WsAccepted` is sent THE SYSTEM SHALL send `WsAccepted` or `FrameUp` or `CloseUp` or `FrameDown` or `CloseDown` next (stronglyImplies (on WsAccepted) (allNext (or (on WsAccepted) (on FrameUp) (on CloseUp) (on FrameDown) (on CloseDown))))
- `FrameUp` The protocol lets FrameUp, CloseUp, FrameDown or CloseDown follow it. Offered, proved over Socket: WHEN `FrameUp` is sent THE SYSTEM SHALL send `FrameUp` or `CloseUp` or `FrameDown` or `CloseDown` next (stronglyImplies (on FrameUp) (allNext (or (on FrameUp) (on CloseUp) (on FrameDown) (on CloseDown))))
- `CloseUp` The protocol lets CloseUp, FrameDown or CloseDown follow it, or may stop.
- `FrameDown` The protocol lets FrameUp, CloseUp, FrameDown or CloseDown follow it. Offered, proved over Socket: WHEN `FrameDown` is sent THE SYSTEM SHALL send `FrameUp` or `CloseUp` or `FrameDown` or `CloseDown` next (stronglyImplies (on FrameDown) (allNext (or (on FrameUp) (on CloseUp) (on FrameDown) (on CloseDown))))
- `CloseDown` The protocol lets FrameUp, CloseUp or CloseDown follow it, or may stop.
