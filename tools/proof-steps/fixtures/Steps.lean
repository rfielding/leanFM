/-! A small proof for the proof view's tests (clause selfhost.mcp.proof-view): one tactic of each
basic kind, in Lean's core only, so the checkout's own toolchain elaborates it with no Mathlib. -/

theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  cases h with
  | intro hp hq =>
    constructor
    · exact hq
    · exact hp

theorem add_zero_twice (n m : Nat) (e : n = m) : n + 0 + 0 = m := by
  have h : n + 0 = n := by simp
  rw [h]
  exact e

theorem small_bound : ∀ n : Nat, n < 3 → n + n < 6 := by
  intro n hn
  have h2 : n ≤ 2 := by omega
  omega
