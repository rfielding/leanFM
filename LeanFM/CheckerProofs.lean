import LeanFM.CTL

/-! # LeanFM's CTL checker, proved (clause selfhost.mcp.logic.checker; selfhost.requirements.proofs)

`CTL.label states succ f` lists the states where `f` holds. For every list of states that holds every
successor of its members (`Closed`), this proves: every fixpoint iteration of a monotone step reaches a
fixpoint within its bound; EX and AX are exact over the successors; EU and EF are exact over finite
paths (`Until`); AU and AF are exact over every path reaching the target within finitely many steps
(`AllUntil`); the derived operators (AX, AG, EG, EW, AW, or) are exact as their definitions over the six
constructors read; and the implication rule holds of the checker. All 14 operators, through 6. -/

set_option linter.unusedSectionVars false

namespace LeanFM.CheckerProofs
open LeanFM LeanFM.CTL

variable {S : Type} [DecidableEq S]

/-- Every successor of a listed state is listed. -/
def Closed (states : List S) (succ : S → List S) : Prop := ∀ s ∈ states, ∀ t ∈ succ s, t ∈ states

theorem mem_iff (z : List S) (s : S) : mem z s = true ↔ s ∈ z := by
  simp [mem]

/-- A step that keeps what it had when given more. -/
def Mono (f : (S → Bool) → S → Bool) : Prop :=
  ∀ z z' : S → Bool, (∀ x, z x = true → z' x = true) → ∀ s, f z s = true → f z' s = true

theorem filter_length_le {α : Type} (l : List α) (P Q : α → Bool) (h : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hP : P x <;> cases hQ : Q x <;> simp [hP, hQ] <;> try omega
    exact absurd (h x List.mem_cons_self hP) (by simp [hQ])

theorem filter_length_lt {α : Type} (l : List α) (P Q : α → Bool) (h : ∀ x ∈ l, P x = true → Q x = true)
    (hne : l.filter P ≠ l.filter Q) : (l.filter P).length < (l.filter Q).length := by
  induction l with
  | nil => simp at hne
  | cons x xs ih =>
    have h' : ∀ y ∈ xs, P y = true → Q y = true := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hP : P x <;> cases hQ : Q x <;> simp [hP, hQ] at hne ⊢
    · exact ih h' hne
    · have := filter_length_le xs P Q h'; omega
    · exact absurd (h x List.mem_cons_self hP) (by simp [hQ])
    · exact ih h' hne

/-- One step of the iteration. -/
def step (states : List S) (f : (S → Bool) → S → Bool) (z : List S) : List S := states.filter (f (mem z))

theorem step_mono (states : List S) (f : (S → Bool) → S → Bool) (hm : Mono f) (z z' : List S)
    (h : ∀ x ∈ z, x ∈ z') : ∀ x ∈ step states f z, x ∈ step states f z' := by
  intro x hx
  simp only [step, List.mem_filter] at hx ⊢
  refine ⟨hx.1, hm (mem z) (mem z') ?_ x hx.2⟩
  intro y hy; rw [mem_iff] at hy ⊢; exact h y hy

/-- The iteration of a monotone step, from a list that is a filter of the states and grows under the
step, ends at a fixpoint once its fuel and the list's length exceed the number of states. -/
theorem iter_fix (states : List S) (f : (S → Bool) → S → Bool) (hm : Mono f) :
    ∀ (k : Nat) (z : List S) (P : S → Bool), z = states.filter P → (∀ x ∈ z, x ∈ step states f z) →
      states.length < k + z.length → step states f (iter states f k z) = iter states f k z := by
  intro k
  induction k with
  | zero =>
    intro z P hz _ hlen
    have : z.length ≤ states.length := by rw [hz]; exact List.length_filter_le _ _
    omega
  | succ k ih =>
    intro z P hz hgrow hlen
    simp only [iter]
    by_cases he : states.filter (f (mem z)) = z
    · simp only [he, ite_true]; exact he
    · simp only [he, ite_false]
      have hsub : ∀ x ∈ states, P x = true → f (mem z) x = true := by
        intro x hx hp
        have : x ∈ z := by rw [hz]; exact List.mem_filter.mpr ⟨hx, hp⟩
        have := hgrow x this
        simp only [step, List.mem_filter] at this; exact this.2
      have hlt : z.length < (states.filter (f (mem z))).length := by
        rw [hz] at he ⊢
        exact filter_length_lt states P _ (by rw [hz] at hsub; exact hsub) (fun e => he e.symm)
      exact ih _ _ rfl (step_mono states f hm z _ hgrow) (by omega)

/-- What every element of the start has, every element of the iteration has, when each step keeps it. -/
theorem iter_inv (states : List S) (f : (S → Bool) → S → Bool) (I : S → Prop)
    (hstep : ∀ z : List S, (∀ x ∈ z, I x) → ∀ x ∈ step states f z, I x) :
    ∀ (k : Nat) (z : List S), (∀ x ∈ z, I x) → ∀ x ∈ iter states f k z, I x := by
  intro k
  induction k with
  | zero => intro z hz; exact hz
  | succ k ih =>
    intro z hz
    simp only [iter]
    split
    · exact hz
    · exact ih _ (hstep z hz)

/-- The least fixpoint is a fixpoint. -/
theorem lfp_fixpoint (states : List S) (f : (S → Bool) → S → Bool) (hm : Mono f) :
    step states f (lfp states f) = lfp states f :=
  iter_fix states f hm _ [] (fun _ => false) (by simp) (by simp) (by simp)

/-- A finite path from `s` through states where `a` holds to one where `b` holds. -/
inductive Until (succ : S → List S) (a b : S → Bool) : S → Prop
  | here {s} : b s = true → Until succ a b s
  | next {s t} : a s = true → t ∈ succ s → Until succ a b t → Until succ a b s

/-- The until step, for any `a` and `b`, is monotone. -/
theorem until_mono (succ : S → List S) (a b : S → Bool) :
    Mono (fun z s => b s || (a s && (succ s).any z)) := by
  intro z z' h s hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hs ⊢
  rcases hs with hb | ⟨ha, t, ht, hz⟩
  · exact Or.inl hb
  · exact Or.inr ⟨ha, t, ht, h t hz⟩

/-- The least fixpoint of the until step is exactly the states with such a path. -/
theorem lfp_until (states : List S) (succ : S → List S) (hc : Closed states succ) (a b : S → Bool)
    (s : S) (hs : s ∈ states) :
    s ∈ lfp states (fun z s => b s || (a s && (succ s).any z)) ↔ Until succ a b s := by
  constructor
  · intro h
    refine iter_inv states _ (Until succ a b) ?_ _ [] (by simp) s h
    intro z hz x hx
    simp only [step, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hx
    rcases hx.2 with hb | ⟨ha, t, ht, htz⟩
    · exact .here hb
    · exact .next ha ht (hz t ((mem_iff z t).mp htz))
  · intro h
    have hfix := lfp_fixpoint states _ (until_mono succ a b)
    induction h with
    | here hb =>
      rw [← hfix]; simp only [step, List.mem_filter]; exact ⟨hs, by simp [hb]⟩
    | @next s t ha ht _ ih =>
      have htz := ih (hc s hs t ht)
      rw [← hfix]; simp only [step, List.mem_filter]
      refine ⟨hs, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      exact Or.inr ⟨ha, t, ht, (mem_iff _ t).mpr htz⟩

/-- Membership in a filter of a list that holds the state is the filter's test. -/
theorem mem_filter_self (l : List S) (P : S → Bool) (s : S) (hs : s ∈ l) : mem (l.filter P) s = P s := by
  cases hP : P s
  · cases h : mem (l.filter P) s
    · rfl
    · rw [mem_iff, List.mem_filter, hP] at h; exact absurd h.2 (by decide)
  · rw [mem_iff, List.mem_filter]; exact ⟨hs, hP⟩

/-- Negation is the complement within the listed states. -/
theorem label_neg (states : List S) (succ : S → List S) (p : CTL S) (s : S) (hs : s ∈ states) :
    mem (label states succ (.neg p)) s = (!mem (label states succ p) s) := by
  simp only [label]; exact mem_filter_self _ _ s hs

theorem label_and (states : List S) (succ : S → List S) (p q : CTL S) (s : S) (hs : s ∈ states) :
    mem (label states succ (.and p q)) s = (mem (label states succ p) s && mem (label states succ q) s) := by
  simp only [label]; exact mem_filter_self _ _ s hs

theorem label_or (states : List S) (succ : S → List S) (p q : CTL S) (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.or p q)) s = (mem (label states succ p) s || mem (label states succ q) s) := by
  simp only [CTL.or]
  rw [label_neg states succ _ s hs, label_and states succ _ _ s hs, label_neg states succ p s hs, label_neg states succ q s hs]
  cases mem (label states succ p) s <;> cases mem (label states succ q) s <;> rfl

/-- Two untils whose operands agree on the listed states agree from every listed state, since every
path from one stays among them. -/
theorem until_congr (states : List S) (succ : S → List S) (hc : Closed states succ) (a b a' b' : S → Bool)
    (ha : ∀ x ∈ states, a x = a' x) (hb : ∀ x ∈ states, b x = b' x) (s : S) (hs : s ∈ states) :
    Until succ a b s → Until succ a' b' s := by
  intro h
  induction h with
  | here h => exact .here (by rw [← hb _ hs]; exact h)
  | @next s t h ht _ ih => exact .next (by rw [← ha _ hs]; exact h) ht (ih (hc s hs t ht))

theorem label_tt (states : List S) (succ : S → List S) (x : S) (hx : x ∈ states) :
    mem (label states succ (CTL.tt : CTL S)) x = true := by
  simp [CTL.tt, label, mem_iff, List.mem_filter, hx]

theorem label_ex (states : List S) (succ : S → List S) (p : CTL S) (s : S) (hs : s ∈ states) :
    mem (label states succ (.ex p)) s = true ↔ ∃ t ∈ succ s, mem (label states succ p) t = true := by
  simp [label, mem_iff, List.mem_filter, hs, List.any_eq_true]

/-- AX p, not EX not p, holds when p holds at every successor (and so at a deadlock). -/
theorem label_ax (states : List S) (succ : S → List S) (hc : Closed states succ) (p : CTL S) (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.ax p)) s = true ↔ ∀ t ∈ succ s, mem (label states succ p) t = true := by
  have hn := label_neg states succ (.ex (.neg p)) s hs
  simp only [CTL.ax] at hn ⊢
  rw [hn, Bool.not_eq_true', ← Bool.not_eq_true, label_ex states succ _ s hs]
  constructor
  · intro h t ht
    have := label_neg states succ p t (hc s hs t ht)
    cases hp : mem (label states succ p) t
    · exact absurd ⟨t, ht, by rw [this, hp]; rfl⟩ h
    · rfl
  · rintro h ⟨t, ht, hn'⟩
    rw [label_neg states succ p t (hc s hs t ht), h t ht] at hn'
    exact absurd hn' (by decide)

theorem label_eu (states : List S) (succ : S → List S) (hc : Closed states succ) (p q : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (.eu p q)) s = true ↔
      Until succ (mem (label states succ p)) (mem (label states succ q)) s := by
  rw [mem_iff]; exact lfp_until states succ hc _ _ s hs

theorem label_ef (states : List S) (succ : S → List S) (hc : Closed states succ) (p : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.ef p)) s = true ↔ Until succ (fun _ => true) (mem (label states succ p)) s := by
  simp only [CTL.ef]
  rw [label_eu states succ hc _ _ s hs]
  constructor
  · exact until_congr states succ hc _ _ _ _ (fun x hx => label_tt states succ x hx) (fun _ _ => rfl) s hs
  · exact until_congr states succ hc _ _ _ _ (fun x hx => (label_tt states succ x hx).symm) (fun _ _ => rfl) s hs

theorem label_ag (states : List S) (succ : S → List S) (hc : Closed states succ) (p : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.ag p)) s = true ↔
      ¬ Until succ (fun _ => true) (fun t => !mem (label states succ p) t) s := by
  simp only [CTL.ag]
  rw [label_neg states succ _ s hs, Bool.not_eq_true', ← Bool.not_eq_true, label_ef states succ hc _ s hs]
  constructor
  · intro h hu; exact h (until_congr states succ hc _ _ _ _ (fun _ _ => rfl) (fun x hx => (label_neg states succ p x hx).symm) s hs hu)
  · intro h hu; exact h (until_congr states succ hc _ _ _ _ (fun _ _ => rfl) (fun x hx => label_neg states succ p x hx) s hs hu)

/-- Nothing is reached where nothing holds. -/
theorem until_nowhere (succ : S → List S) (a b : S → Bool) (hb : ∀ s, b s = false) (s : S) :
    ¬ Until succ a b s := by
  intro h
  induction h with
  | here h => simp [hb] at h
  | next _ _ _ ih => exact ih

/-- Nothing is reached where nothing listed holds, from a listed state. -/
theorem until_nowhere_in (states : List S) (succ : S → List S) (hc : Closed states succ) (a b : S → Bool)
    (hb : ∀ s ∈ states, b s = false) (s : S) (hs : s ∈ states) : ¬ Until succ a b s := by
  intro h
  revert hs
  induction h with
  | here h => intro hs; simp [hb _ hs] at h
  | @next s t _ ht _ ih => intro hs; exact ih (hc s hs t ht)

/-- The implication rule, of the checker itself: when the trigger holds at no state, a strong
implication holds at none and the plain always-implies at every one. -/
theorem checker_implication_rule (states : List S) (succ : S → List S) (hc : Closed states succ)
    (p q : CTL S) (hp : label states succ p = []) (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.stronglyImplies p q)) s = false ∧
    mem (label states succ (CTL.ag (CTL.implies p q))) s = true := by
  have hnone : ∀ t, mem (label states succ p) t = false := by intro t; simp [hp, mem]
  constructor
  · have hef : mem (label states succ (.ef p)) s = false := by
      cases h : mem (label states succ (.ef p)) s
      · rfl
      · exact absurd ((label_ef states succ hc p s hs).mp h) (until_nowhere succ _ _ hnone s)
    simp only [CTL.stronglyImplies, label, mem] at hef ⊢
    simp_all
  · rw [label_ag states succ hc _ s hs]
    apply until_nowhere_in states succ hc _ _ _ s hs
    intro t ht
    have hi : mem (label states succ (CTL.implies p q)) t = true := by
      simp only [CTL.implies]; rw [label_or states succ _ _ t ht, label_neg states succ p t ht, hnone t]; rfl
    show (!mem (label states succ (CTL.implies p q)) t) = false
    rw [hi]; rfl

/-! ## The universal untils, by induction

`AllUntil succ a b s`: on every path from `s`, `b` comes within finitely many steps, through states where
`a` holds and that have a successor. With finitely many successors per state, this is every maximal
path (a deadlock ends a path) reaching `b`. -/

inductive AllUntil (succ : S → List S) (a b : S → Bool) : S → Prop
  | here {s} : b s = true → AllUntil succ a b s
  | next {s} : a s = true → succ s ≠ [] → (∀ t ∈ succ s, AllUntil succ a b t) → AllUntil succ a b s

theorem all_until_congr (states : List S) (succ : S → List S) (hc : Closed states succ) (a b a' b' : S → Bool)
    (ha : ∀ x ∈ states, a x = a' x) (hb : ∀ x ∈ states, b x = b' x) (s : S) (hs : s ∈ states) :
    AllUntil succ a b s → AllUntil succ a' b' s := by
  intro h
  induction h with
  | here h => exact .here (by rw [← hb _ hs]; exact h)
  | @next s h hne _ ih => exact .next (by rw [← ha _ hs]; exact h) hne (fun t ht => ih t ht (hc s hs t ht))

theorem all_until_mono (succ : S → List S) (a b : S → Bool) :
    Mono (fun z s => b s || (a s && !(succ s).isEmpty && (succ s).all z)) := by
  intro z z' h s hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hs ⊢
  rcases hs with hb | ⟨⟨ha, hne⟩, hall⟩
  · exact Or.inl hb
  · exact Or.inr ⟨⟨ha, hne⟩, fun t ht => h t (hall t ht)⟩

theorem lfp_all_until (states : List S) (succ : S → List S) (hc : Closed states succ) (a b : S → Bool)
    (s : S) (hs : s ∈ states) :
    s ∈ lfp states (fun z s => b s || (a s && !(succ s).isEmpty && (succ s).all z)) ↔ AllUntil succ a b s := by
  constructor
  · intro h
    refine iter_inv states _ (AllUntil succ a b) ?_ _ [] (by simp) s h
    intro z hz x hx
    simp only [step, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hx
    rcases hx.2 with hb | ⟨⟨ha, hne⟩, hall⟩
    · exact .here hb
    · refine .next ha (by simpa using hne) (fun t ht => hz t ((mem_iff z t).mp (hall t ht)))
  · intro h
    have hfix := lfp_fixpoint states _ (all_until_mono succ a b)
    revert hs
    induction h with
    | here hb => intro hs; rw [← hfix]; simp only [step, List.mem_filter]; exact ⟨hs, by simp [hb]⟩
    | @next s ha hne _ ih =>
      intro hs
      rw [← hfix]; simp only [step, List.mem_filter]
      refine ⟨hs, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
      exact Or.inr ⟨⟨ha, by simpa using hne⟩, fun t ht => (mem_iff _ t).mpr (ih t ht (hc s hs t ht))⟩

theorem label_au (states : List S) (succ : S → List S) (hc : Closed states succ) (p q : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (.au p q)) s = true ↔
      AllUntil succ (mem (label states succ p)) (mem (label states succ q)) s := by
  rw [mem_iff]; exact lfp_all_until states succ hc _ _ s hs

theorem label_af (states : List S) (succ : S → List S) (hc : Closed states succ) (p : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.af p)) s = true ↔ AllUntil succ (fun _ => true) (mem (label states succ p)) s := by
  simp only [CTL.af]
  rw [label_au states succ hc _ _ s hs]
  constructor
  · exact all_until_congr states succ hc _ _ _ _ (fun x hx => label_tt states succ x hx) (fun _ _ => rfl) s hs
  · exact all_until_congr states succ hc _ _ _ _ (fun x hx => (label_tt states succ x hx).symm) (fun _ _ => rfl) s hs

/-! ## The other derived operators, through their definitions

EG, the weak untils and or are definitions over the six constructors, so each is exact as its
definition reads: EG p holds where not every maximal path reaches not p (a deadlock where p holds
keeps it), E[p W q] where not every path reaches (not p and not q) through not q, A[p W q] where no
path does. No greatest fixpoint is computed or needed. -/

theorem label_eg (states : List S) (succ : S → List S) (hc : Closed states succ) (p : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.eg p)) s = true ↔
      ¬ AllUntil succ (fun _ => true) (fun t => !mem (label states succ p) t) s := by
  simp only [CTL.eg]
  rw [label_neg states succ _ s hs, Bool.not_eq_true', ← Bool.not_eq_true, label_af states succ hc _ s hs]
  constructor
  · intro h hu; exact h (all_until_congr states succ hc _ _ _ _ (fun _ _ => rfl) (fun x hx => (label_neg states succ p x hx).symm) s hs hu)
  · intro h hu; exact h (all_until_congr states succ hc _ _ _ _ (fun _ _ => rfl) (fun x hx => label_neg states succ p x hx) s hs hu)

theorem label_ew (states : List S) (succ : S → List S) (hc : Closed states succ) (p q : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.ew p q)) s = true ↔
      ¬ AllUntil succ (fun t => !mem (label states succ q) t)
          (fun t => !mem (label states succ p) t && !mem (label states succ q) t) s := by
  simp only [CTL.ew]
  rw [label_neg states succ _ s hs, Bool.not_eq_true', ← Bool.not_eq_true, label_au states succ hc _ _ s hs]
  have ha : ∀ x ∈ states, mem (label states succ (.neg q)) x = (!mem (label states succ q) x) :=
    fun x hx => label_neg states succ q x hx
  have hb : ∀ x ∈ states, mem (label states succ (.and (.neg p) (.neg q))) x =
      (!mem (label states succ p) x && !mem (label states succ q) x) := by
    intro x hx; rw [label_and states succ _ _ x hx, label_neg states succ p x hx, label_neg states succ q x hx]
  constructor
  · intro h hu; exact h (all_until_congr states succ hc _ _ _ _ (fun x hx => (ha x hx).symm) (fun x hx => (hb x hx).symm) s hs hu)
  · intro h hu; exact h (all_until_congr states succ hc _ _ _ _ ha hb s hs hu)

theorem label_aw (states : List S) (succ : S → List S) (hc : Closed states succ) (p q : CTL S)
    (s : S) (hs : s ∈ states) :
    mem (label states succ (CTL.aw p q)) s = true ↔
      ¬ Until succ (fun t => !mem (label states succ q) t)
          (fun t => !mem (label states succ p) t && !mem (label states succ q) t) s := by
  simp only [CTL.aw]
  rw [label_neg states succ _ s hs, Bool.not_eq_true', ← Bool.not_eq_true, label_eu states succ hc _ _ s hs]
  have ha : ∀ x ∈ states, mem (label states succ (.neg q)) x = (!mem (label states succ q) x) :=
    fun x hx => label_neg states succ q x hx
  have hb : ∀ x ∈ states, mem (label states succ (.and (.neg p) (.neg q))) x =
      (!mem (label states succ p) x && !mem (label states succ q) x) := by
    intro x hx; rw [label_and states succ _ _ x hx, label_neg states succ p x hx, label_neg states succ q x hx]
  constructor
  · intro h hu; exact h (until_congr states succ hc _ _ _ _ (fun x hx => (ha x hx).symm) (fun x hx => (hb x hx).symm) s hs hu)
  · intro h hu; exact h (until_congr states succ hc _ _ _ _ ha hb s hs hu)

/-- The checker's proved properties, as one statement an implementation can name. -/
theorem checker_proved :
    (∀ (states : List S) (f : (S → Bool) → S → Bool), Mono f → step states f (lfp states f) = lfp states f) ∧
    (∀ (states : List S) succ (p : CTL S) s, s ∈ states →
      (mem (label states succ (.ex p)) s = true ↔ ∃ t ∈ succ s, mem (label states succ p) t = true)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p : CTL S) s, s ∈ states →
      (mem (label states succ (CTL.ax p)) s = true ↔ ∀ t ∈ succ s, mem (label states succ p) t = true)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p q : CTL S) s, s ∈ states →
      (mem (label states succ (.eu p q)) s = true ↔ Until succ (mem (label states succ p)) (mem (label states succ q)) s)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p : CTL S) s, s ∈ states →
      (mem (label states succ (CTL.ef p)) s = true ↔ Until succ (fun _ => true) (mem (label states succ p)) s)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p : CTL S) s, s ∈ states →
      (mem (label states succ (CTL.ag p)) s = true ↔ ¬ Until succ (fun _ => true) (fun t => !mem (label states succ p) t) s)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p q : CTL S), label states succ p = [] → ∀ s, s ∈ states →
      mem (label states succ (CTL.stronglyImplies p q)) s = false ∧ mem (label states succ (CTL.ag (CTL.implies p q))) s = true) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p q : CTL S) s, s ∈ states →
      (mem (label states succ (.au p q)) s = true ↔ AllUntil succ (mem (label states succ p)) (mem (label states succ q)) s)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p : CTL S) s, s ∈ states →
      (mem (label states succ (CTL.af p)) s = true ↔ AllUntil succ (fun _ => true) (mem (label states succ p)) s)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p : CTL S) s, s ∈ states →
      (mem (label states succ (CTL.eg p)) s = true ↔ ¬ AllUntil succ (fun _ => true) (fun t => !mem (label states succ p) t) s)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p q : CTL S) s, s ∈ states →
      (mem (label states succ (CTL.ew p q)) s = true ↔ ¬ AllUntil succ (fun t => !mem (label states succ q) t)
          (fun t => !mem (label states succ p) t && !mem (label states succ q) t) s)) ∧
    (∀ (states : List S) succ, Closed states succ → ∀ (p q : CTL S) s, s ∈ states →
      (mem (label states succ (CTL.aw p q)) s = true ↔ ¬ Until succ (fun t => !mem (label states succ q) t)
          (fun t => !mem (label states succ p) t && !mem (label states succ q) t) s)) ∧
    (∀ (states : List S) succ (p q : CTL S) s, s ∈ states →
      mem (label states succ (CTL.or p q)) s = (mem (label states succ p) s || mem (label states succ q) s)) :=
  ⟨lfp_fixpoint, label_ex, label_ax, label_eu, label_ef, label_ag, checker_implication_rule,
   label_au, label_af, label_eg, label_ew, label_aw, label_or⟩

/-! ## The checker as LeanFM calls it

`holds` checks the explored list before it answers; when the check passes, its verdict is the
labelling over a closed list that holds the start, so every theorem above is a theorem of `holds`. -/

theorem closedB_iff (states : List S) (succ : S → List S) : closedB states succ = true ↔ Closed states succ := by
  simp [closedB, Closed, List.all_eq_true]

theorem holds_checked (succ : S → List S) (s : S) (f : CTL S) (h : explorationOk succ s = true) :
    holds succ s f = mem (label (explored succ s) succ f) s ∧
      Closed (explored succ s) succ ∧ s ∈ explored succ s := by
  simp only [explorationOk, Bool.and_eq_true] at h
  have hs : s ∈ explored succ s := by simpa using h.2
  refine ⟨?_, (closedB_iff _ _).mp h.1, hs⟩
  simp [holds, h.1, hs]

/-- The implication rule, of `holds`: when the trigger holds at no explored state, a strong
implication does not hold and the plain always-implies does. -/
theorem holds_implication_rule (succ : S → List S) (s : S) (p q : CTL S) (h : explorationOk succ s = true)
    (hp : label (explored succ s) succ p = []) :
    holds succ s (CTL.stronglyImplies p q) = false ∧ holds succ s (CTL.ag (CTL.implies p q)) = true := by
  obtain ⟨h1, hc, hs⟩ := holds_checked succ s (CTL.stronglyImplies p q) h
  obtain ⟨h2, _, _⟩ := holds_checked succ s (CTL.ag (CTL.implies p q)) h
  rw [h1, h2]
  exact checker_implication_rule _ succ hc p q hp s hs

/-- What `holds` is, as one statement: when its check passes, it is the labelling over a closed list
holding the start (where checker_proved applies), and the implication rule holds of it. -/
theorem holds_proved :
    (∀ (states : List S) succ, closedB states succ = true ↔ Closed states succ) ∧
    (∀ succ (s : S) f, explorationOk succ s = true →
      holds succ s f = mem (label (explored succ s) succ f) s ∧ Closed (explored succ s) succ ∧ s ∈ explored succ s) ∧
    (∀ succ (s : S) p q, explorationOk succ s = true → label (explored succ s) succ p = [] →
      holds succ s (CTL.stronglyImplies p q) = false ∧ holds succ s (CTL.ag (CTL.implies p q)) = true) :=
  ⟨closedB_iff, holds_checked, holds_implication_rule⟩

/-- The checker and `holds`, as one statement an implementation names (CheckerProved). -/
theorem holds_and_checker_proved : type_of% (@checker_proved S _) ∧ type_of% (@holds_proved S _) :=
  ⟨checker_proved, holds_proved⟩

end LeanFM.CheckerProofs
