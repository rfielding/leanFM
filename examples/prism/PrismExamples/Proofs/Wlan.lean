import PrismExamples.Proofs.WlanCheck1
import PrismExamples.Proofs.WlanCheck2
import PrismExamples.Proofs.WlanCheck3
import PrismExamples.Proofs.WlanCheck4

/-! # wlan: both stations send, with probability 1, for every MAX_BACKOFF

Every property here is proved over `chainOf Rat maxBackoff 0`, the definition the check runs over floats.

For every `maxBackoff` (the suite's wlan0 .. wlan6 are 0 .. 6, the larger ones beyond any explicit-state
build):
* `sent`: `P>=1 [ F s1=12 & s2=12 ]`, every scheduler brings both stations' packets through with
  probability 1 (`PminProb … 1`). PRISM checks it one MAX_BACKOFF at a time.
* `collisions`: `Pmax=? [ F col=COL ]` with COL = 0 is 1: `col` is 0 from the start (QVBS's value 1).

`sent` is a ranking argument through an abstraction. `absS` forgets each slot count above 1 and each
backoff counter `bc`, so an abstract state is a state of the model with MAX_BACKOFF = 0 (where `bc` stays 0
and the slot count is 0), or one with a slot count of 1. Those abstract states are finitely many, 7,919,
whatever MAX_BACKOFF is: the closure of the initial state under the MAX_BACKOFF = 0 model's choices
together with two `variants` (choosing a slot count of 1, which stands for any positive count, and counting
one down while keeping 1, which stands for a count above 1), listed with their ranks in `WlanTable.lean`.
The kernel checks a certificate over them (`checkState`, `decide +kernel` in 80 slices of 100 rows, in
`WlanCheck1.lean` .. `WlanCheck4.lean`): every choice of every abstract state stays among them and has a
step of probability at least 1/16 to a lower rank (at most 181), and the variants are among them.

By hand (`WlanAbstract.lean`, `WlanLift.lean`), every concrete choice corresponds to an abstract one
(`lift`: the modules' enabled commands are related command by command, so their choices are, through
PRISM's synchronisation of actions): the same updates commuting with `absS`, except that setting the slot
count (`2^bc` outcomes, one command per `bc`) corresponds to the abstract single outcome by its count 0, of
probability `1/2^bc ≥ 1/2^maxBackoff`, and a count above 1 counted down corresponds to a variant. So with
`rank = 182 × (the slot counts) + the abstraction's rank`, every choice of every state with its abstraction
in the table, its counters at most MAX_BACKOFF and its slot counts below 2^MAX_BACKOFF has a step of
probability at least `q = 1/(16 × 2^maxBackoff)` that lowers the rank, and `MinCert.one` gives probability
1 under every scheduler.

Not proved here: the expected costs, times and collisions (`cost_*`, `time_*`, `num_collisions`). The
least time and cost (1325 and 7625) are the same for every MAX_BACKOFF, but a bound on every scheduler from
an abstract state is not exact where the abstraction forgets a slot count, so they are left to the
floating-point check. -/

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

/-! ## The kernel's check, in slices (`WlanCheck1.lean` .. `WlanCheck4.lean`) -/

theorem rows_ok : rows.all rowOk = true := by
  simp only [rows, List.all_append, chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, Bool.and_self]

theorem hall : ∀ a, mem tab a = true → checkState tab a = true := by
  intro a h
  simp only [mem, memTab, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at h
  obtain ⟨⟨v, hv⟩, hd⟩ := h
  have := List.all_eq_true.mp rows_ok _ (find_ofSorted _ rows _ _ hv)
  simp only [rowOk, hd] at this
  exact this

theorem init_mem : mem tab init = true := by decide +kernel

/-! ## The properties -/

#guard_msgs (drop info) in
/-- `P>=1 [ F s1=12 & s2=12 ]`: every scheduler gets both packets sent with probability 1, for every
MAX_BACKOFF. -/
theorem sent (maxBackoff : Nat) : PminProb (chainOf Rat maxBackoff 0) bothSent init 1 :=
  sent_of tab hall init_mem maxBackoff

#guard_msgs (drop info) in
/-- `Pmax=? [ F col=COL ]` with COL = 0 is 1, for every MAX_BACKOFF: the initial state has `col = 0`. -/
theorem collisions (maxBackoff : Nat) : PmaxProb (chainOf Rat maxBackoff 0) (fun s => s.col == 0) init 1 := by
  have h : ∀ n, reachMax (chainOf Rat maxBackoff 0) (fun s => s.col == 0) n init = 1 := by
    intro n; cases n <;> rfl
  refine ⟨fun n => ?_, fun ε hε => ⟨0, ?_⟩⟩ <;> dsimp only <;> rw [h]
  · exact Rat.le_refl
  · grind

/-- info: 'PrismExamples.Proofs.Wlan.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent
/-- info: 'PrismExamples.Proofs.Wlan.collisions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms collisions

end PrismExamples.Proofs.Wlan
