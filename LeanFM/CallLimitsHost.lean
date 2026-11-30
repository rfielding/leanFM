import LeanFM.CallLimits

/-! The operator's limit ceiling, read once at startup (clause selfhost.mcp.limits): the one stateful part
of the call limits, kept apart so that CallLimits stays pure and the checker can depend on it. -/

namespace LeanFM.CallLimits

initialize ceilingFactor : IO.Ref Nat ← IO.mkRef defaultCeilingFactor

/-- Read and set LEANFM_LIMIT_CEILING; throws (stopping startup) when it is malformed. -/
def configureFromEnv : IO Unit := do
  match parseCeiling (← IO.getEnv "LEANFM_LIMIT_CEILING") with
  | .ok n => ceilingFactor.set n
  | .error e => throw (IO.userError e)

end LeanFM.CallLimits
