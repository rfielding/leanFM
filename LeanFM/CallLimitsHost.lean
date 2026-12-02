import LeanFM.CallLimits

/-! The operator's limit ceiling, read once at startup (clause selfhost.mcp.limits): the one stateful part
of the call limits, kept apart so that CallLimits stays pure and the checker can depend on it. -/

namespace LeanFM.CallLimits

initialize ceilingFactor : IO.Ref Nat ← IO.mkRef defaultCeilingFactor

/-- project_view's answer bound when a call names none: the machine's total memory, set at startup. -/
initialize answerCharsDefault : IO.Ref Nat ← IO.mkRef (defaultOf "answerChars")

/-- Read and set LEANFM_LIMIT_CEILING; throws (stopping startup) when it is malformed. -/
def configureFromEnv : IO Unit := do
  match parseCeiling (← IO.getEnv "LEANFM_LIMIT_CEILING") with
  | .ok n => ceilingFactor.set n
  | .error e => throw (IO.userError e)
  -- the machine's total memory, read once: project_view refuses only what it could not hold
  if let some text ← (try some <$> IO.FS.readFile "/proc/meminfo" catch _ => pure none) then
    if let some n := memTotalBytes text then answerCharsDefault.set n

end LeanFM.CallLimits
