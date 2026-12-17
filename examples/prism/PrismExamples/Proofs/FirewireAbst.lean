import PrismExamples.FirewireAbst
import LeanFM.ProbabilisticExactMdp

/-! # firewire_abst: election with probability 1 for every delay, and the suite's values exactly

Every property of the family is proved over `chainOf Rat delay`, the definition the check runs over floats.

For every `delay` up to 168 (the clock's cap; above it a scheduler can let time pass forever in contention):
* `elected`: `P>=1 [ F "done" ]`, every scheduler elects a root with probability 1 (`PminProb … 1`);
* `rounds`: `R{"rounds"}min=? [ F "done" ]` is 1.
Both by hand: the states with `x ≤ 168` and `s ≤ 9` (`inv`) are closed under every choice, and a ranking
(`rank`: the phases ordered 6/7, then 1..4, then 0, then 5/8, each counting down the clock) falls by a step
of probability at least 1/2 under every choice, so the goal is reached within 679 steps with probability
at least 2^-679 whatever the scheduler does; for `rounds`, one round in contention and none after is a
sub-solution of every choice and attained by waiting in s=5 and s=8 until a root may be elected.

For the suite's two models (delay 3 and 36), `R{"time"}max` and `R{"time"}min` are 299 and 541/4, and 365
and 409/4, QVBS's values (299, 135.25, 365, 102.25). The reachable states are exactly those with the clock
within its phase's bound (`tinv`), closed under every choice (`tframe`) and listed in `box`; the kernel checks
each state's exact value from a table (`decide +kernel`), and the policy attaining it exists in each state. -/

namespace PrismExamples.Proofs.FirewireAbst
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact LeanFM.Probabilistic.Exact.Mdp PrismExamples.FirewireAbst

theorem half : (0.5 : Rat) = 1 / 2 := by decide +kernel
theorem one' : (1.0 : Rat) = 1 := by decide +kernel
theorem half_le_one : (1 / 2 : Rat) ≤ 1 := by decide +kernel
theorem one_sub_half : (1 : Rat) - 1 / 2 = 1 / 2 := by decide +kernel

def inv (v : St) : Prop := v.x ≤ 168 ∧ v.s ≤ 9

def rank (v : St) : Nat :=
  if v.s = 9 then 0 else if v.s = 6 ∨ v.s = 7 then 169 - v.x else if v.s = 0 then 509 - v.x
  else if v.s = 5 ∨ v.s = 8 then 679 - v.x else 339 - v.x

theorem rank_le (v : St) : rank v ≤ 679 := by unfold rank; grind

theorem step (delay : Nat) (hd : delay ≤ 168) (v : St) (hv : inv v) (hs : v.s ≤ 8) :
    ∀ c ∈ choicesOf Rat delay v, ∃ pt ∈ c.2, 1 / 2 ≤ pt.1 ∧ rank pt.2 < rank v := by
  obtain ⟨x, s⟩ := v
  simp only [inv] at hv hs
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp [choicesOf, half, one', one_sub_half, half_le_one, rank, kx, or_imp, forall_and, and_imp, List.mem_cons, Prod.exists, or_and_right,
        exists_or, exists_and_left, exists_eq_left, and_assoc] <;> omega

theorem zero_le_one' : (0 : Rat) ≤ 1 := by decide +kernel
theorem not_one_le_zero : ¬ (1 : Rat) ≤ 0 := by decide +kernel
theorem half_add_half : (1 / 2 : Rat) + 1 / 2 = 1 := by decide +kernel
theorem half_nonneg : (0 : Rat) ≤ 1 / 2 := by decide +kernel

theorem frame_choice (delay : Nat) (v : St) (hv : inv v) (hs : v.s ≤ 8) :
    ∀ c ∈ choicesOf Rat delay v, (∀ pt ∈ c.2, inv pt.2 ∧ 0 ≤ pt.1) ∧ wsum c.2 (fun _ => 1) = 1 := by
  obtain ⟨x, s⟩ := v
  simp only [inv] at hv hs
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp [choicesOf, half, one', one_sub_half, inv, kx, wsum, or_imp, forall_and, and_imp,
      half_add_half, half_nonneg, Rat.add_zero, zero_le_one'] <;> omega

theorem choices_eq (delay : Nat) (v : St) (hs : v.s ≤ 8) :
    choices (chainOf Rat delay) v = choicesOf Rat delay v := by
  unfold choices; split
  · rename_i heq
    exfalso
    obtain ⟨x, s⟩ := v
    simp only at hs
    simp only [chainOf] at heq
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
    rcases this with h|h|h|h|h|h|h|h|h <;> subst h <;> simp [choicesOf] at heq <;> omega
  · rfl

theorem frame (delay : Nat) : MFrame (chainOf Rat delay) done inv := by
  have h8 : ∀ v : St, inv v → done v = false → v.s ≤ 8 := fun v hv hg => by
    simp only [done, beq_eq_false_iff_ne, ne_eq] at hg; have := hv.2; omega
  refine ⟨fun v hv hg c hc pt hpt => ?_, fun v hv hg c hc pt hpt => ?_, fun v hv hg c hc => ?_⟩ <;>
    rw [choices_eq delay v (h8 v hv hg)] at hc
  · exact ((frame_choice delay v hv (h8 v hv hg) c hc).1 pt hpt).1
  · exact ((frame_choice delay v hv (h8 v hv hg) c hc).1 pt hpt).2
  · exact (frame_choice delay v hv (h8 v hv hg) c hc).2

theorem progress (delay : Nat) (hd : delay ≤ 168) :
    ∀ v, inv v → (1 / 2 : Rat) ^ 679 ≤ reachMin (chainOf Rat delay) done 679 v :=
  (frame delay).progressAll rank 679 (fun v _ => rank_le v) half_nonneg half_le_one
    fun v hv hg c hc => by
      have h8 : v.s ≤ 8 := by simp only [done, beq_eq_false_iff_ne, ne_eq] at hg; have := hv.2; omega
      rw [choices_eq delay v h8] at hc
      exact step delay hd v hv h8 c hc

theorem init_inv : inv {} := by simp [inv]

#guard_msgs (drop info) in
/-- `P>=1 [ F "done" ]`: every scheduler elects a root with probability 1, for every delay up to 168. -/
theorem elected (delay : Nat) (hd : delay ≤ 168) : PminProb (chainOf Rat delay) done {} 1 :=
  (MinCert.one inv (frame delay) rank 679 (fun v _ => rank_le v) (1 / 2)
    (by decide +kernel) half_le_one fun v hv hg c hc => by
      have h8 : v.s ≤ 8 := by simp only [done, beq_eq_false_iff_ne, ne_eq] at hg; have := hv.2; omega
      rw [choices_eq delay v h8] at hc
      exact step delay hd v hv h8 c hc).pminProb init_inv

/-- `rewards "rounds"`: 1 on each `round` step. -/
def roundsR (_ : St) (a : String) : Rat := if a == "round" then 1 else 0

/-- One round is needed: 1 in contention, 0 after it. -/
def roundsLeft (v : St) : Rat := if v.s = 0 then 1 else 0

theorem rounds_sub (delay : Nat) (v : St) (hv : inv v) (hs : v.s ≤ 8) :
    ∀ c ∈ choicesOf Rat delay v, roundsLeft v ≤ roundsR v c.1 + wsum c.2 roundsLeft := by
  obtain ⟨x, s⟩ := v
  simp only [inv] at hv hs
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp [choicesOf, half, one', one_sub_half, roundsR, roundsLeft, wsum, or_imp, forall_and, and_imp,
      Rat.add_zero, Rat.zero_add, zero_le_one']

theorem rounds_attain (delay : Nat) (v : St) (hv : inv v) (hs : v.s ≤ 8) :
    ∃ c ∈ choicesOf Rat delay v, roundsR v c.1 + wsum c.2 roundsLeft ≤ roundsLeft v := by
  obtain ⟨x, s⟩ := v
  simp only [inv] at hv hs
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp [choicesOf, half, one', one_sub_half, roundsR, roundsLeft, wsum, 
      Rat.add_zero, Rat.zero_add, List.mem_cons, or_and_right, exists_or,
      and_assoc, exists_and_left, exists_eq_left, kx, not_one_le_zero] <;> omega

#guard_msgs (drop info) in
/-- `R{"rounds"}min=? [ F "done" ]` is 1, for every delay up to 168: some scheduler needs only the first
round (it waits in s=5 and s=8 until it may elect), and every scheduler elects with probability 1. -/
theorem rounds (delay : Nat) (hd : delay ≤ 168) : RminReward (chainOf Rat delay) done roundsR {} 1 :=
  have h8 : ∀ v : St, inv v → done v = false → v.s ≤ 8 := fun v hv hg => by
    simp only [done, beq_eq_false_iff_ne, ne_eq] at hg; have := hv.2; omega
  let c : RminCert (chainOf Rat delay) done roundsR roundsLeft :=
    { inv := inv, frame := frame delay,
      lower := fun v _ => by unfold roundsLeft; split <;> decide +kernel,
      bound := 1, upper := fun v _ => by unfold roundsLeft; split <;> decide +kernel,
      onGoal := fun v _ hg => by
        simp only [done, beq_iff_eq] at hg; simp [roundsLeft, hg],
      sub := fun v hv hg c hc => rounds_sub delay v hv (h8 v hv hg) c (choices_eq delay v (h8 v hv hg) ▸ hc),
      attain := fun v hv hg => choices_eq delay v (h8 v hv hg) ▸ rounds_attain delay v hv (h8 v hv hg),
      steps := 679, δ := (1 / 2) ^ 679, δpos := by decide +kernel, δle := by decide +kernel,
      progress := progress delay hd }
  c.rminReward (s := ({} : St)) init_inv

/-! ### The suite's two models exactly: expected time to elect, most and least

The reachable states are exactly those with `x` at most `xmax delay s` (`tinv`), a set closed under every
choice (`tframe`) and listed row by row in `box`; progress is `progress` above. So the kernel checks only
each state's values (`valsRmaxState`, `valsRminState`): a table of each state's exact value, by `s` then
`x`, found by policy iteration outside Lean. -/

/-- The largest clock value in each phase: the delay while picking, 85 in s=5, 167 in s=6..8. -/
def xmax (delay s : Nat) : Nat := if s ≤ 4 then delay else if s = 5 then 85 else if s ≤ 8 then 167 else 0

/-- The reachable states. -/
def tinv (delay : Nat) (v : St) : Prop := v.s ≤ 9 ∧ v.x ≤ xmax delay v.s

theorem inv_of_tinv {delay : Nat} (hd : delay ≤ 168) {v : St} (h : tinv delay v) : inv v :=
  ⟨by have := h.2; unfold xmax at this; split at this <;> (try split at this) <;> (try split at this) <;> omega,
   h.1⟩

theorem tframe_choice (delay : Nat) (v : St) (hv : tinv delay v) (hs : v.s ≤ 8) :
    ∀ c ∈ choicesOf Rat delay v, ∀ pt ∈ c.2, tinv delay pt.2 := by
  obtain ⟨x, s⟩ := v
  simp only [tinv] at hv hs
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp [choicesOf, tinv, xmax, kx, or_imp, forall_and, and_imp] at hv ⊢ <;> omega

theorem tframe (delay : Nat) (hd : delay ≤ 168) : MFrame (chainOf Rat delay) done (tinv delay) := by
  have h8 : ∀ v : St, tinv delay v → done v = false → v.s ≤ 8 := fun v hv hg => by
    simp only [done, beq_eq_false_iff_ne, ne_eq] at hg; have := hv.1; omega
  refine ⟨fun v hv hg c hc pt hpt => ?_, fun v hv hg c hc pt hpt => ?_, fun v hv hg c hc => ?_⟩ <;>
    rw [choices_eq delay v (h8 v hv hg)] at hc
  · exact tframe_choice delay v hv (h8 v hv hg) c hc pt hpt
  · exact ((frame_choice delay v (inv_of_tinv hd hv) (h8 v hv hg) c hc).1 pt hpt).2
  · exact (frame_choice delay v (inv_of_tinv hd hv) (h8 v hv hg) c hc).2

/-- The states of phase `s`. -/
def row (delay s : Nat) : List St := (List.range (xmax delay s + 1)).map fun x => ⟨x, s⟩

/-- Every reachable state, row by row. -/
def box (delay : Nat) : List St :=
  row delay 0 ++ row delay 1 ++ row delay 2 ++ row delay 3 ++ row delay 4 ++ row delay 5 ++ row delay 6 ++
    row delay 7 ++ row delay 8 ++ row delay 9

theorem mem_box (delay : Nat) (v : St) (h : tinv delay v) : v ∈ box delay := by
  obtain ⟨x, s⟩ := v
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := by omega
  rcases this with h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp [box, row, List.mem_range] <;> omega

theorem tinv_init (delay : Nat) : tinv delay {} := by simp [tinv, xmax]

theorem tprogress (delay : Nat) (hd : delay ≤ 168) :
    ∀ v, tinv delay v → (1 / 2 : Rat) ^ 679 ≤ reachMin (chainOf Rat delay) done 679 v :=
  fun v h => progress delay hd v (inv_of_tinv hd h)

/-- `rewards "time"`: 1 on each `time` step. -/
def timeR (_ : St) (a : String) : Rat := if a == "time" then 1 else 0

/-- Each state's maximal expected time to elect with delay 3, by `s` then `x`. -/
def timeMax3Tbl : List (List Rat) :=
  [[299, 298, 297, 296],
   [557/2, 555/2, 553/2, 551/2],
   [557/2, 555/2, 553/2, 551/2],
   [639/2, 637/2, 635/2, 633/2],
   [639/2, 637/2, 635/2, 633/2],
   [384, 383, 382, 381, 380, 379, 378, 377, 376, 375, 374, 373, 372, 371, 370, 369, 368, 367, 366, 365, 364, 363,
    362, 361, 360, 359, 358, 357, 356, 355, 354, 353, 352, 351, 350, 349, 348, 347, 346, 345, 344, 343, 342,
    341, 340, 339, 338, 337, 336, 335, 334, 333, 332, 331, 330, 329, 328, 327, 326, 325, 324, 323, 322, 321,
    320, 319, 318, 317, 316, 315, 314, 313, 312, 311, 310, 309, 308, 307, 306, 305, 304, 303, 302, 301, 300,
    299],
   [167, 166, 165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146,
    145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125,
    124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104,
    103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79,
    78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53,
    52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27,
    26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [167, 166, 165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146,
    145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125,
    124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104,
    103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79,
    78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53,
    52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27,
    26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [466, 465, 464, 463, 462, 461, 460, 459, 458, 457, 456, 455, 454, 453, 452, 451, 450, 449, 448, 447, 446, 445,
    444, 443, 442, 441, 440, 439, 438, 437, 436, 435, 434, 433, 432, 431, 430, 429, 428, 427, 426, 425, 424,
    423, 422, 421, 420, 419, 418, 417, 416, 415, 414, 413, 412, 411, 410, 409, 408, 407, 406, 405, 404, 403,
    402, 401, 400, 399, 398, 397, 396, 395, 394, 393, 392, 391, 390, 389, 388, 387, 386, 385, 384, 383, 382,
    381, 380, 379, 378, 377, 376, 375, 374, 373, 372, 371, 370, 369, 368, 367, 366, 365, 364, 363, 362, 361,
    360, 359, 358, 357, 356, 355, 354, 353, 352, 351, 350, 349, 348, 347, 346, 345, 344, 343, 342, 341, 340,
    339, 338, 337, 336, 335, 334, 333, 332, 331, 330, 329, 328, 327, 326, 325, 324, 323, 322, 321, 320, 319,
    318, 317, 316, 315, 314, 313, 312, 311, 310, 309, 308, 307, 306, 305, 304, 303, 302, 301, 300, 299],
   []]

def timeMax3 (v : St) : Rat := (timeMax3Tbl.getD v.s []).getD v.x 0

#guard_msgs (drop info) in
/-- `R{"time"}max=? [ F "done" ]` with delay 3 is 299. -/
theorem time_max_3 : RmaxReward (chainOf Rat 3) done timeR {} 299 :=
  rmaxReward_of_vals (y := timeMax3) (tframe 3 (by decide)) (mem_box 3) (δ := (1 / 2) ^ 679) (by decide +kernel)
    (by decide +kernel) (tprogress 3 (by decide)) (B := 466) (by decide +kernel) (tinv_init 3) (by decide +kernel)

/-- Each state's minimal expected time to elect with delay 3, by `s` then `x`. -/
def timeMin3Tbl : List (List Rat) :=
  [[541/4, 541/4, 541/4, 541/4],
   [229/2, 229/2, 229/2, 229/2],
   [229/2, 229/2, 229/2, 229/2],
   [156, 156, 156, 156],
   [156, 156, 156, 156],
   [73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47,
    46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21,
    20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146, 145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135,
    134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114,
    113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91,
    90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65,
    64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39,
    38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13,
    12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146, 145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135,
    134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114,
    113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91,
    90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65,
    64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39,
    38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13,
    12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146, 145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135,
    134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114,
    113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91,
    90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65,
    64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39,
    38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13,
    12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   []]

def timeMin3 (v : St) : Rat := (timeMin3Tbl.getD v.s []).getD v.x 0

#guard_msgs (drop info) in
/-- `R{"time"}min=? [ F "done" ]` with delay 3 is 541/4. -/
theorem time_min_3 : RminReward (chainOf Rat 3) done timeR {} (541/4) :=
  rminReward_of_vals (y := timeMin3) (tframe 3 (by decide)) (mem_box 3) (δ := (1 / 2) ^ 679) (by decide +kernel)
    (by decide +kernel) (tprogress 3 (by decide)) (B := 156) (by decide +kernel) (tinv_init 3) (by decide +kernel)

/-- Each state's maximal expected time to elect with delay 36, by `s` then `x`. -/
def timeMax36Tbl : List (List Rat) :=
  [[365, 364, 363, 362, 361, 360, 359, 358, 357, 356, 355, 354, 353, 352, 351, 350, 349, 348, 347, 346, 345, 344,
    343, 342, 341, 340, 339, 338, 337, 336, 335, 334, 333, 332, 331, 330, 329],
   [689/2, 687/2, 685/2, 683/2, 681/2, 679/2, 677/2, 675/2, 673/2, 671/2, 669/2, 667/2, 665/2, 663/2, 661/2,
    659/2, 657/2, 655/2, 653/2, 651/2, 649/2, 647/2, 645/2, 643/2, 641/2, 639/2, 637/2, 635/2, 633/2, 631/2,
    629/2, 627/2, 625/2, 623/2, 621/2, 619/2, 617/2],
   [689/2, 687/2, 685/2, 683/2, 681/2, 679/2, 677/2, 675/2, 673/2, 671/2, 669/2, 667/2, 665/2, 663/2, 661/2,
    659/2, 657/2, 655/2, 653/2, 651/2, 649/2, 647/2, 645/2, 643/2, 641/2, 639/2, 637/2, 635/2, 633/2, 631/2,
    629/2, 627/2, 625/2, 623/2, 621/2, 619/2, 617/2],
   [771/2, 769/2, 767/2, 765/2, 763/2, 761/2, 759/2, 757/2, 755/2, 753/2, 751/2, 749/2, 747/2, 745/2, 743/2,
    741/2, 739/2, 737/2, 735/2, 733/2, 731/2, 729/2, 727/2, 725/2, 723/2, 721/2, 719/2, 717/2, 715/2, 713/2,
    711/2, 709/2, 707/2, 705/2, 703/2, 701/2, 699/2],
   [771/2, 769/2, 767/2, 765/2, 763/2, 761/2, 759/2, 757/2, 755/2, 753/2, 751/2, 749/2, 747/2, 745/2, 743/2,
    741/2, 739/2, 737/2, 735/2, 733/2, 731/2, 729/2, 727/2, 725/2, 723/2, 721/2, 719/2, 717/2, 715/2, 713/2,
    711/2, 709/2, 707/2, 705/2, 703/2, 701/2, 699/2],
   [450, 449, 448, 447, 446, 445, 444, 443, 442, 441, 440, 439, 438, 437, 436, 435, 434, 433, 432, 431, 430, 429,
    428, 427, 426, 425, 424, 423, 422, 421, 420, 419, 418, 417, 416, 415, 414, 413, 412, 411, 410, 409, 408,
    407, 406, 405, 404, 403, 402, 401, 400, 399, 398, 397, 396, 395, 394, 393, 392, 391, 390, 389, 388, 387,
    386, 385, 384, 383, 382, 381, 380, 379, 378, 377, 376, 375, 374, 373, 372, 371, 370, 369, 368, 367, 366,
    365],
   [167, 166, 165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146,
    145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125,
    124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104,
    103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79,
    78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53,
    52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27,
    26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [167, 166, 165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146,
    145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125,
    124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104,
    103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79,
    78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53,
    52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27,
    26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [532, 531, 530, 529, 528, 527, 526, 525, 524, 523, 522, 521, 520, 519, 518, 517, 516, 515, 514, 513, 512, 511,
    510, 509, 508, 507, 506, 505, 504, 503, 502, 501, 500, 499, 498, 497, 496, 495, 494, 493, 492, 491, 490,
    489, 488, 487, 486, 485, 484, 483, 482, 481, 480, 479, 478, 477, 476, 475, 474, 473, 472, 471, 470, 469,
    468, 467, 466, 465, 464, 463, 462, 461, 460, 459, 458, 457, 456, 455, 454, 453, 452, 451, 450, 449, 448,
    447, 446, 445, 444, 443, 442, 441, 440, 439, 438, 437, 436, 435, 434, 433, 432, 431, 430, 429, 428, 427,
    426, 425, 424, 423, 422, 421, 420, 419, 418, 417, 416, 415, 414, 413, 412, 411, 410, 409, 408, 407, 406,
    405, 404, 403, 402, 401, 400, 399, 398, 397, 396, 395, 394, 393, 392, 391, 390, 389, 388, 387, 386, 385,
    384, 383, 382, 381, 380, 379, 378, 377, 376, 375, 374, 373, 372, 371, 370, 369, 368, 367, 366, 365],
   []]

def timeMax36 (v : St) : Rat := (timeMax36Tbl.getD v.s []).getD v.x 0

#guard_msgs (drop info) in
/-- `R{"time"}max=? [ F "done" ]` with delay 36 is 365. -/
theorem time_max_36 : RmaxReward (chainOf Rat 36) done timeR {} 365 :=
  rmaxReward_of_vals (y := timeMax36) (tframe 36 (by decide)) (mem_box 36) (δ := (1 / 2) ^ 679) (by decide +kernel)
    (by decide +kernel) (tprogress 36 (by decide)) (B := 532) (by decide +kernel) (tinv_init 36) (by decide +kernel)

/-- Each state's minimal expected time to elect with delay 36, by `s` then `x`. -/
def timeMin36Tbl : List (List Rat) :=
  [[409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4,
    409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4,
    409/4, 409/4, 409/4, 409/4, 409/4, 409/4, 409/4],
   [163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2,
    163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2,
    163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2],
   [163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2,
    163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2,
    163/2, 163/2, 163/2, 163/2, 163/2, 163/2, 163/2],
   [123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123,
    123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123],
   [123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123,
    123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123],
   [40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14,
    13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102,
    101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76,
    75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50,
    49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24,
    23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102,
    101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76,
    75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50,
    49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24,
    23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102,
    101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76,
    75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50,
    49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24,
    23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
   []]

def timeMin36 (v : St) : Rat := (timeMin36Tbl.getD v.s []).getD v.x 0

#guard_msgs (drop info) in
/-- `R{"time"}min=? [ F "done" ]` with delay 36 is 409/4. -/
theorem time_min_36 : RminReward (chainOf Rat 36) done timeR {} (409/4) :=
  rminReward_of_vals (y := timeMin36) (tframe 36 (by decide)) (mem_box 36) (δ := (1 / 2) ^ 679) (by decide +kernel)
    (by decide +kernel) (tprogress 36 (by decide)) (B := 123) (by decide +kernel) (tinv_init 36) (by decide +kernel)

/-- info: 'PrismExamples.Proofs.FirewireAbst.elected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elected
/-- info: 'PrismExamples.Proofs.FirewireAbst.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rounds
/-- info: 'PrismExamples.Proofs.FirewireAbst.time_max_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms time_max_3
/-- info: 'PrismExamples.Proofs.FirewireAbst.time_min_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms time_min_3
/-- info: 'PrismExamples.Proofs.FirewireAbst.time_max_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms time_max_36
/-- info: 'PrismExamples.Proofs.FirewireAbst.time_min_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms time_min_36

end PrismExamples.Proofs.FirewireAbst
