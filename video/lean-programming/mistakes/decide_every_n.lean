-- decide computes one case; it cannot check every natural number
def clampPort (n : Nat) : Nat := min n 65535

example : ∀ n, clampPort n ≤ 65535 := by decide
