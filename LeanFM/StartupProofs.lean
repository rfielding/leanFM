import LeanFM.CallLimits
import LeanFM.Reduce
import LeanFM.Env

/-! # Startup settings are checked, and secrets are never written, proved
(clauses selfhost.env.startup and selfhost.env.registry; selfhost.requirements.proofs)

The ceiling and the tick budget are whole numbers of at least 1. A secret's setting in MainEntered is the same
whatever its value, so its value cannot be in it. -/

namespace LeanFM.StartupProofs
open LeanFM

theorem ceiling_checked (r : Option String) (n : Nat) (h : CallLimits.parseCeiling r = .ok n) : 1 ≤ n := by
  unfold CallLimits.parseCeiling at h
  split at h
  · simp at h; subst h; decide
  · split at h
    · split at h <;> simp_all
    · simp at h

theorem ticks_checked (r : Option String) (n : Nat) (h : Reduce.parseTicks r = .ok n) : 1 ≤ n := by
  unfold Reduce.parseTicks at h
  split at h
  · simp at h; subst h; decide
  · split at h
    · split at h <;> simp_all
    · simp at h

/-- Every startup check this file proves, as one statement an implementation can name. -/
theorem startup_checked :
    (∀ r n, CallLimits.parseCeiling r = .ok n → 1 ≤ n) ∧
    (∀ r n, Reduce.parseTicks r = .ok n → 1 ≤ n) :=
  ⟨ceiling_checked, ticks_checked⟩

/-- A secret's setting does not depend on its value: no value of it is written. -/
theorem secret_never_written (v : Env.Variable) (h : v.secret = true) (x y : String) :
    Env.entry v (some x) = Env.entry v (some y) := by
  simp [Env.entry, h]

end LeanFM.StartupProofs
