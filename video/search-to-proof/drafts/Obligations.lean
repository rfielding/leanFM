import spec.Voting
open PaxosKV.Voting

/-! Meant to stop with unsolved goals: what Lean asks for when the invariant is split by action,
one goal per action and per part of the invariant, before any proof is written. -/
example : ∀ s t : St 3, Inv s → Next s t → Inv t := by
  intro s t hi hn
  cases hn <;> constructor
