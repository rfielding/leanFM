import Mathlib

/-!
# 1 + 2 + 3 + … and −1/12, finitely (selfhost.video.minus-twelfth)

Everything here is about finite partial sums. `Sum_S n` is the sum of the first n terms of
1 + 2 + 3 + …, and `Sum_B n` of 1 − 2 + 3 − 4 + …. No limit is taken.
-/

open Polynomial

namespace MinusTwelfth

/-! ## The definitions -/

/-- 1 + 2 + … + n. -/
def Sum_S (n : ℕ) : ℚ := n * (n + 1) / 2

/-- 1 − 2 + 3 − … ± n. -/
def Sum_B (n : ℕ) : ℚ := (1 - (2 * (n : ℚ) + 1) * (-1) ^ n) / 4

/-- These are the partial sums they claim to be. -/
theorem Sum_S_succ (n : ℕ) : Sum_S (n + 1) = Sum_S n + (n + 1) := by
  unfold Sum_S; push_cast; ring

theorem Sum_B_succ (n : ℕ) : Sum_B (n + 1) = Sum_B n + (-1) ^ n * (n + 1) := by
  unfold Sum_B; push_cast; rw [pow_succ]; ring

/-! ## The step at 2n

The internet writes S − B = 0 + 4 + 0 + 8 + … = 4S. The finite statement reads the left side at
2n and the right side at n. -/

theorem self_similar (n : ℕ) : Sum_S (2 * n) - Sum_B (2 * n) = 4 * Sum_S n := by
  simp [Sum_S, Sum_B, pow_mul]; ring

/-- Give 1 − 2 + 3 − … any value `b`, and define the tail of 1 + 2 + 3 + … by the step at 2n.
Then every n cancels: sum plus tail is `-b/3` at every n. -/
theorem n_cancels (b : ℚ) (n : ℕ) :
    Sum_S n + ((4 * Sum_S n - (Sum_S (2 * n) + (b - Sum_B (2 * n)))) / 3 - Sum_S n) = -b / 3 := by
  have h := self_similar n
  linarith

/-! ## The value of 1 − 2 + 3 − … is fixed by `Sum_B` alone

`Sum_B n` is a constant plus (−1)ⁿ times a polynomial in n. The constant is the value. Any such
splitting of `Sum_B` has the same constant, so the value is not a choice. -/

theorem Sum_B_split (n : ℕ) : Sum_B n = 1/4 + (-1) ^ n * (C (-1/2) * X + C (-1/4) : ℚ[X]).eval (n : ℚ) := by
  simp [Sum_B]; ring

theorem constant_unique (c c' : ℚ) (q q' : ℚ[X])
    (h : ∀ n : ℕ, c + (-1) ^ n * q.eval (n : ℚ) = c' + (-1) ^ n * q'.eval (n : ℚ)) : c = c' := by
  set d := c - c'
  have hev : q - q' = C (-d) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((2 * m : ℕ) : ℚ))
    · intro a b hab; simp at hab; omega
    · intro m; have := h (2 * m); simp [pow_mul] at this ⊢; linarith
  have hod : q - q' = C d := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((2 * m + 1 : ℕ) : ℚ))
    · intro a b hab; simp at hab; omega
    · intro m; have := h (2 * m + 1); simp [pow_succ, pow_mul] at this ⊢; linarith
  have : C (-d) = C d := hev.symm.trans hod
  have : -d = d := C_injective this
  linarith

/-- So any constant-plus-alternating form of `Sum_B` has constant 1/4. -/
theorem B_value (c : ℚ) (q : ℚ[X]) (h : ∀ n : ℕ, Sum_B n = c + (-1) ^ n * q.eval (n : ℚ)) :
    c = 1/4 :=
  (constant_unique _ _ _ _ fun n => (h n).symm.trans (Sum_B_split n)).trans rfl

/-- With that value the constant is −1/12. -/
theorem S_value (n : ℕ) :
    Sum_S n + ((4 * Sum_S n - (Sum_S (2 * n) + (1/4 - Sum_B (2 * n)))) / 3 - Sum_S n) = -1/12 := by
  rw [n_cancels]; norm_num

/-! ## The same number from `Sum_S` alone

`Sum_S` is a polynomial in n. Any polynomial agreeing with it at every n is t(t+1)/2, and
∫₋₁⁰ t(t+1)/2 dt = −1/12. Two routes, one from the step at 2n and one from `Sum_S` by itself,
give the same constant. -/

theorem S_poly_unique (P : ℚ[X]) (h : ∀ n : ℕ, P.eval (n : ℚ) = Sum_S n) :
    P = C (1/2) * X ^ 2 + C (1/2) * X := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
  intro n; simp [h, Sum_S]; ring

theorem S_integral (P : ℚ[X]) (h : ∀ n : ℕ, P.eval (n : ℚ) = Sum_S n) :
    ∫ t in (-1 : ℝ)..0, (P.map (algebraMap ℚ ℝ)).eval t = -1/12 := by
  rw [S_poly_unique P h]
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eval_add,
    eval_mul, eval_C, eval_pow, eval_X]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id]
  norm_num

/-! ## 1 + 13 + 13² + … converges to −1/12

In the 13-adic numbers 13ᵏ gets smaller as k grows, so this geometric series converges in the
ordinary sense: its partial sums have a limit, and the limit is 1/(1 − 13) = −1/12. -/

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem thirteen_adic : HasSum (fun k : ℕ => (13 : ℚ_[13]) ^ k) (-1/12) := by
  have h : ‖(13 : ℚ_[13])‖ < 1 := by
    have := Padic.norm_p (p := 13); push_cast at this; rw [this]; norm_num
  have := hasSum_geometric_of_norm_lt_one h
  convert this using 1; norm_num

/-- −1 is the 13-adic number whose every digit is 12. -/
theorem minus_one_all_twelves : HasSum (fun k : ℕ => 12 * (13 : ℚ_[13]) ^ k) (-1) := by
  have := thirteen_adic.mul_left 12
  convert this using 1; norm_num

end MinusTwelfth

#print axioms MinusTwelfth.n_cancels
#print axioms MinusTwelfth.B_value
#print axioms MinusTwelfth.S_value
#print axioms MinusTwelfth.S_integral
#print axioms MinusTwelfth.thirteen_adic
