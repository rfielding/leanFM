import PrismExamples.Wlan
import LeanFM.ProbabilisticExactMdp

/-! # wlan: the choices of related modules are related

For `Proofs/Wlan.lean`. `lift`: when two module lists have the same actions and, at `s` and `f s`, enabled
commands related one by one (the same action; an unlabelled one's distributions by a given relation `U`,
a labelled one's outcomes with the same probabilities and updates commuting with `f`), then their choices
(`choicesOf`, PRISM's synchronisation) are related one by one: unlabelled by `U`, labelled exactly. Lists of
the same length so related (`Rel2`) carry choices both ways, so a deadlock on one side is one on the other.
`frame_lift`: when every enabled command's outcomes form a distribution keeping a predicate, so do the
choices, through the products of synchronised outcomes. -/

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

/-! ## Related lists -/

/-- Two lists of the same length, related element by element. -/
inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rel2 R [] []
  | cons {a b l l'} : R a b → Rel2 R l l' → Rel2 R (a :: l) (b :: l')

namespace Rel2
variable {α β γ δ : Type}

theorem imp {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) : ∀ {l l'}, Rel2 R l l' → Rel2 S l l'
  | _, _, .nil => .nil
  | _, _, .cons r t => .cons (h _ _ r) (imp h t)

theorem append {R : α → β → Prop} : ∀ {l l' m m'}, Rel2 R l l' → Rel2 R m m' → Rel2 R (l ++ m) (l' ++ m')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons r t, h => .cons r (append t h)

theorem map {R : α → β → Prop} {S : γ → δ → Prop} {g : α → γ} {g' : β → δ}
    (h : ∀ a b, R a b → S (g a) (g' b)) : ∀ {l l'}, Rel2 R l l' → Rel2 S (l.map g) (l'.map g')
  | _, _, .nil => .nil
  | _, _, .cons r t => .cons (h _ _ r) (map h t)

theorem flatMap {R : α → β → Prop} {S : γ → δ → Prop} {g : α → List γ} {g' : β → List δ}
    (h : ∀ a b, R a b → Rel2 S (g a) (g' b)) : ∀ {l l'}, Rel2 R l l' → Rel2 S (l.flatMap g) (l'.flatMap g')
  | _, _, .nil => .nil
  | _, _, .cons r t => by simp only [List.flatMap_cons]; exact append (h _ _ r) (flatMap h t)

theorem filter {R : α → β → Prop} {p : α → Bool} {p' : β → Bool} (h : ∀ a b, R a b → p a = p' b) :
    ∀ {l l'}, Rel2 R l l' → Rel2 (fun a b => R a b ∧ p a = true) (l.filter p) (l'.filter p')
  | _, _, .nil => .nil
  | _, _, .cons (a := a) (b := b) r t => by
    simp only [List.filter_cons]
    rw [← h a b r]
    split
    · exact .cons ⟨r, by assumption⟩ (filter h t)
    · exact filter h t

theorem mem_left {R : α → β → Prop} : ∀ {l l'}, Rel2 R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons r t, a, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self .., h ▸ r⟩
    · obtain ⟨b, hb, hr⟩ := mem_left t a h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem nil_iff {R : α → β → Prop} : ∀ {l l'}, Rel2 R l l' → (l = [] ↔ l' = [])
  | _, _, .nil => by simp
  | _, _, .cons _ _ => by simp

theorem eq_of {R : α → α → Prop} (h : ∀ a b, R a b → a = b) : ∀ {l l'}, Rel2 R l l' → l = l'
  | _, _, .nil => rfl
  | _, _, .cons r t => by rw [h _ _ r, eq_of h t]

theorem refl {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → Rel2 R l l
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (List.mem_cons_self ..)) (refl fun a ha => h a (List.mem_cons_of_mem _ ha))

end Rel2

theorem product_rel {R : α → β → Prop} :
    ∀ {ds : List (List (Rat × α))} {ds' : List (List (Rat × β))},
    Rel2 (Rel2 (fun x x' => x.1 = x'.1 ∧ R x.2 x'.2)) ds ds' →
    Rel2 (fun y y' => y.1 = y'.1 ∧ Rel2 R y.2 y'.2) (product ds) (product ds')
  | _, _, .nil => .cons ⟨rfl, .nil⟩ .nil
  | _, _, .cons r t => by
    simp only [product]
    exact Rel2.flatMap (fun x x' hx => Rel2.map (fun y y' hy => ⟨by rw [hx.1, hy.1], .cons hx.2 hy.2⟩)
      (product_rel t)) r

/-! ## The choices of related modules are related -/

section Lift
variable (f : St → St)

/-- An update list's results commute with `f`. -/
theorem foldl_comm : ∀ {us us' : List (St → St)}, Rel2 (fun u u' => ∀ t, f (u t) = u' (f t)) us us' →
    ∀ s, f (us.foldl (fun t u => u t) s) = us'.foldl (fun t u => u t) (f s)
  | _, _, .nil, _ => rfl
  | _, _, .cons r t, s => by simp only [List.foldl_cons]; rw [← r s]; exact foldl_comm t _

/-- Outcome lists with the same probabilities whose updates commute with `f`. -/
def ExactO (d d' : List (Rat × (St → St))) : Prop :=
  Rel2 (fun o o' => o.1 = o'.1 ∧ ∀ t, f (o.2 t) = o'.2 (f t)) d d'

/-- Distributions with the same probabilities whose states `f` maps. -/
def ExactD (d d' : List (Rat × St)) : Prop :=
  Rel2 (fun pt pt' => pt.1 = pt'.1 ∧ f pt.2 = pt'.2) d d'

/-- Two enabled commands related: the same action; an unlabelled one's distributions related by `U`, a
labelled one's outcomes exactly. -/
structure CmdRel (U : List (Rat × St) → List (Rat × St) → Prop) (s : St) (c c' : Cmd Rat) : Prop where
  act : c.act = c'.act
  unl : c.act = "" → U ((c.outcomes s).map fun (p, u) => (p, u s)) ((c'.outcomes (f s)).map fun (p, u) => (p, u (f s)))
  syn : c.act ≠ "" → ExactO f (c.outcomes s) (c'.outcomes (f s))

def actOf (c : Cmd Rat) : Option String := if c.act == "" then none else some c.act

/-- Two modules related: the same actions, and their enabled commands related in order. -/
structure ModRel (U : List (Rat × St) → List (Rat × St) → Prop) (s : St) (m m' : List (Cmd Rat)) : Prop where
  acts : m.filterMap actOf = m'.filterMap actOf
  any : ∀ a, m.any (·.act == a) = m'.any (·.act == a)
  en : Rel2 (CmdRel f U s) (m.filter (·.guard s)) (m'.filter (·.guard (f s)))

/-- Related choices: unlabelled ones by `U`, labelled ones exactly. -/
def ChoiceRel (U : List (Rat × St) → List (Rat × St) → Prop) (c c' : String × List (Rat × St)) : Prop :=
  (c.1 = "" ∧ U c.2 c'.2) ∨ (c.1 ≠ "" ∧ ExactD f c.2 c'.2)

theorem mem_acts {mods : List (List (Cmd Rat))} {a : String}
    (h : a ∈ (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups) :
    a ≠ "" := by
  have := List.mem_eraseDups.mp h
  simp only [List.mem_flatMap, List.mem_filterMap] at this
  obtain ⟨_, _, c, _, hc⟩ := this
  split at hc
  · simp at hc
  · rename_i hne; simp only [Option.some.injEq] at hc; subst hc; simpa using hne

theorem acts_eq {U : List (Rat × St) → List (Rat × St) → Prop} {s : St} :
    ∀ {mods mods' : List (List (Cmd Rat))}, Rel2 (ModRel f U s) mods mods' →
    (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act) =
      (mods'.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act)
  | _, _, .nil => rfl
  | _, _, .cons r t => by simp only [List.flatMap_cons]; rw [acts_eq t]; exact congrArg (· ++ _) r.acts

theorem lift (U : List (Rat × St) → List (Rat × St) → Prop) (s : St) {mods mods' : List (List (Cmd Rat))}
    (h : Rel2 (ModRel f U s) mods mods') :
    Rel2 (ChoiceRel f U) (choicesOf mods s) (choicesOf mods' (f s)) := by
  simp only [choicesOf]
  rw [← acts_eq f h]
  refine Rel2.append ?_ ?_
  · refine Rel2.flatMap (fun m m' hm => ?_) h
    have e1 : (m.filter fun c => c.act == "" && c.guard s) = (m.filter (·.guard s)).filter (·.act == "") := by
      rw [List.filter_filter]
    have e2 : (m'.filter fun c => c.act == "" && c.guard (f s)) = (m'.filter (·.guard (f s))).filter (·.act == "") := by
      rw [List.filter_filter]
    rw [e1, e2]
    refine Rel2.map (S := ChoiceRel f U) (fun c c' hc => Or.inl ⟨rfl, hc.1.unl (by simpa using hc.2)⟩)
      (Rel2.filter (p := fun x => x.act == "") (p' := fun x => x.act == "") (fun c c' hc => by rw [hc.act]) hm.en)
  · refine Rel2.flatMap (R := fun a a' => a = a' ∧ a ≠ "") (fun a a' ha => ?_)
      (Rel2.refl fun a ha => ⟨rfl, mem_acts ha⟩)
    obtain ⟨rfl, hne⟩ := ha
    have hen : Rel2 (Rel2 (fun c c' => CmdRel f U s c c' ∧ c.act = a))
        ((mods.filter fun m => m.any (·.act == a)).map fun m => m.filter fun c => c.act == a && c.guard s)
        ((mods'.filter fun m => m.any (·.act == a)).map fun m => m.filter fun c => c.act == a && c.guard (f s)) := by
      refine Rel2.map (fun m m' hm => ?_) (Rel2.filter (fun m m' hm => hm.any a) h)
      have e1 : (m.filter fun c => c.act == a && c.guard s) = (m.filter (·.guard s)).filter (·.act == a) := by
        rw [List.filter_filter]
      have e2 : (m'.filter fun c => c.act == a && c.guard (f s)) = (m'.filter (·.guard (f s))).filter (·.act == a) := by
        rw [List.filter_filter]
      rw [e1, e2]
      exact Rel2.imp (fun c c' hc => ⟨hc.1, by simpa using hc.2⟩)
        (Rel2.filter (p := fun x => x.act == a) (p' := fun x => x.act == a) (fun c c' hc => by rw [hc.act]) hm.1.en)
    have hcombos := product_rel (R := fun c c' => CmdRel f U s c c' ∧ c.act = a)
      (Rel2.map (fun d d' hd => Rel2.map (g := fun c => ((1 : Rat), c)) (g' := fun c => ((1 : Rat), c))
        (S := fun x x' => x.1 = x'.1 ∧ (CmdRel f U s x.2 x'.2 ∧ x.2.act = a)) (fun c c' hc => ⟨rfl, hc⟩) hd) hen)
    refine Rel2.map (S := ChoiceRel f U) (fun cs cs' hcs => Or.inr ⟨hne, ?_⟩) (Rel2.map (g := (·.2)) (g' := (·.2))
      (fun y y' hy => hy.2) hcombos)
    have hout : Rel2 (Rel2 (fun o o' => o.1 = o'.1 ∧ ∀ t, f (o.2 t) = o'.2 (f t)))
        (cs.map (·.outcomes s)) (cs'.map (·.outcomes (f s))) :=
      Rel2.map (fun c c' hc => hc.1.syn (by rw [hc.2]; exact hne)) hcs
    exact Rel2.map (fun y y' hy => ⟨hy.1, foldl_comm f hy.2 s⟩) (product_rel hout)
end Lift

end PrismExamples.Proofs.Wlan

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

theorem Rel2.mem_right {α β : Type} {R : α → β → Prop} : ∀ {l l'}, Rel2 R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons r t, b, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self .., h ▸ r⟩
    · obtain ⟨a, ha, hr⟩ := Rel2.mem_right t b h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-! ## The frame of a module list's choices -/

/-- The total probability of a list of outcomes. -/
def tot {α : Type} (d : List (Rat × α)) : Rat := d.foldr (fun x a => x.1 + a) 0

theorem tot_nil {α : Type} : tot ([] : List (Rat × α)) = 0 := rfl
theorem tot_cons {α : Type} (x : Rat × α) (d : List (Rat × α)) : tot (x :: d) = x.1 + tot d := rfl

theorem tot_append {α : Type} (l l' : List (Rat × α)) : tot (l ++ l') = tot l + tot l' := by
  induction l with
  | nil => simp [tot_nil]; grind
  | cons x l ih => simp only [List.cons_append, tot_cons, ih]; grind

theorem tot_map_snd {α β : Type} (g : Rat × α → β) (d : List (Rat × α)) :
    tot (d.map fun x => (x.1, g x)) = tot d := by
  induction d with
  | nil => rfl
  | cons x d ih => simp only [List.map_cons, tot_cons, ih]

theorem wsum_one_eq_tot {α : Type} (d : List (Rat × α)) : wsum d (fun _ => 1) = tot d := by
  induction d with
  | nil => rfl
  | cons x d ih => simp only [wsum, List.foldr_cons, tot_cons] at ih ⊢; rw [ih]; grind

theorem tot_mul {α : Type} (p : Rat) (a : α) (L : List (Rat × List α)) :
    tot (L.map fun y => (p * y.1, a :: y.2)) = p * tot L := by
  induction L with
  | nil => simp [tot_nil]
  | cons y L ih => simp only [List.map_cons, tot_cons, ih]; grind

theorem zero_le_one' : (0 : Rat) ≤ 1 := by decide +kernel

theorem product_mem {α : Type} : ∀ (ds : List (List (Rat × α))) (y : Rat × List α), y ∈ product ds →
    ∀ u ∈ y.2, ∃ d ∈ ds, ∃ p, (p, u) ∈ d
  | [], y, hy, u, hu => by simp [product] at hy; subst hy; simp at hu
  | d :: ds, y, hy, u, hu => by
    simp only [product, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨⟨p, a⟩, hpa, ⟨q, as⟩, hqa, rfl⟩ := hy
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨d, List.mem_cons_self .., p, hpa⟩
    · obtain ⟨d', hd', p', h'⟩ := product_mem ds _ hqa u hu
      exact ⟨d', List.mem_cons_of_mem _ hd', p', h'⟩

theorem product_tot {α : Type} : ∀ ds : List (List (Rat × α)),
    (∀ d ∈ ds, (∀ o ∈ d, 0 ≤ o.1) ∧ tot d = 1) →
    (∀ y ∈ product ds, 0 ≤ y.1 ∧ ∀ u ∈ y.2, ∃ d ∈ ds, ∃ p, (p, u) ∈ d) ∧ tot (product ds) = 1
  | [], _ => ⟨by simp [product]; decide +kernel, by simp [product, tot_cons, tot_nil]; decide +kernel⟩
  | d :: ds, h => by
    have ih := product_tot ds fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hd := h d (List.mem_cons_self ..)
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [product, List.mem_flatMap, List.mem_map] at hy
      obtain ⟨⟨p, a⟩, hpa, ⟨q, as⟩, hqa, rfl⟩ := hy
      obtain ⟨hq, has⟩ := ih.1 _ hqa
      refine ⟨Rat.mul_nonneg (hd.1 _ hpa) hq, fun u hu => ?_⟩
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨d, List.mem_cons_self .., p, hpa⟩
      · obtain ⟨d', hd', p', h'⟩ := has u hu
        exact ⟨d', List.mem_cons_of_mem _ hd', p', h'⟩
    · have key : ∀ e : List (Rat × α), tot (e.flatMap fun (p, a) => (product ds).map fun (q, as) => (p * q, a :: as)) =
          tot e * tot (product ds) := by
        intro e
        induction e with
        | nil => simp [tot_nil]
        | cons x e ihe =>
          obtain ⟨p, a⟩ := x
          simp only [List.flatMap_cons, tot_append, tot_mul, ihe, tot_cons]; grind
      simp only [product]; rw [key, ih.2, hd.2]; decide +kernel

theorem foldl_pres {Q : St → Prop} : ∀ (us : List (St → St)), (∀ u ∈ us, ∀ t, Q t → Q (u t)) →
    ∀ s, Q s → Q (us.foldl (fun t u => u t) s)
  | [], _, _, h => h
  | u :: us, hu, s, h => foldl_pres us (fun v hv => hu v (List.mem_cons_of_mem _ hv)) _
      (hu u (List.mem_cons_self ..) s h)

theorem frame_lift (mods : List (List (Cmd Rat))) (s : St) (P Q : St → Prop) (hQ : Q s)
    (hQP : ∀ t, Q t → P t)
    (hu : ∀ m ∈ mods, ∀ c ∈ m, c.act = "" → c.guard s = true →
      (∀ o ∈ c.outcomes s, 0 ≤ o.1 ∧ P (o.2 s)) ∧ tot (c.outcomes s) = 1)
    (hy : ∀ m ∈ mods, ∀ c ∈ m, c.act ≠ "" → c.guard s = true →
      (∀ o ∈ c.outcomes s, 0 ≤ o.1 ∧ ∀ t, Q t → Q (o.2 t)) ∧ tot (c.outcomes s) = 1) :
    ∀ c ∈ choicesOf mods s, (∀ pt ∈ c.2, 0 ≤ pt.1 ∧ P pt.2) ∧ wsum c.2 (fun _ => 1) = 1 ∧
      (c.1 ≠ "" → ∀ pt ∈ c.2, Q pt.2) := by
  intro c hc
  simp only [choicesOf, List.mem_append] at hc
  rcases hc with hc | hc
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨m, hm, cmd, ⟨hcmd, ha, hg⟩, rfl⟩ := hc
    obtain ⟨h1, h2⟩ := hu m hm cmd hcmd ha hg
    refine ⟨fun pt hpt => ?_, ?_, fun h => absurd rfl h⟩
    · simp only [List.mem_map] at hpt
      obtain ⟨o, ho, rfl⟩ := hpt
      exact h1 o ho
    · rw [wsum_one_eq_tot]; simpa [tot_map_snd] using h2
  · simp only [List.mem_flatMap, List.mem_map] at hc
    obtain ⟨a, haa, cs, ⟨y, hy', rfl⟩, rfl⟩ := hc
    have hne : a ≠ "" := mem_acts haa
    have hcs : ∀ cmd ∈ y.2, ∃ m ∈ mods, cmd ∈ m ∧ cmd.act = a ∧ cmd.guard s = true := by
      intro cmd hcmd
      obtain ⟨d, hd, p, hp⟩ := product_mem _ y hy' cmd hcmd
      simp only [List.mem_map, List.mem_filter] at hd
      obtain ⟨_, ⟨m, ⟨hm, _⟩, rfl⟩, rfl⟩ := hd
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hp
      obtain ⟨c', ⟨hc', ha', hg'⟩, _, rfl⟩ := hp
      exact ⟨m, hm, hc', ha', hg'⟩
    have hds : ∀ d ∈ y.2.map (·.outcomes s), (∀ o ∈ d, 0 ≤ o.1) ∧ tot d = 1 := by
      intro d hd
      simp only [List.mem_map] at hd
      obtain ⟨cmd, hcmd, rfl⟩ := hd
      obtain ⟨m, hm, hcm, ha, hg⟩ := hcs cmd hcmd
      obtain ⟨h1, h2⟩ := hy m hm cmd hcm (by rw [ha]; exact hne) hg
      exact ⟨fun o ho => (h1 o ho).1, h2⟩
    have hp := product_tot _ hds
    have hQt : ∀ z ∈ product (y.2.map (·.outcomes s)), Q (z.2.foldl (fun t u => u t) s) := by
      intro z hz
      refine foldl_pres _ (fun u hu => ?_) s hQ
      obtain ⟨d, hd, p, hpd⟩ := (hp.1 z hz).2 u hu
      simp only [List.mem_map] at hd
      obtain ⟨cmd, hcmd, rfl⟩ := hd
      obtain ⟨m, hm, hcm, ha, hg⟩ := hcs cmd hcmd
      exact ((hy m hm cmd hcm (by rw [ha]; exact hne) hg).1 (p, u) hpd).2
    refine ⟨fun pt hpt => ?_, ?_, fun _ pt hpt => ?_⟩
    · simp only [List.mem_map] at hpt
      obtain ⟨z, hz, rfl⟩ := hpt
      exact ⟨(hp.1 z hz).1, hQP _ (hQt z hz)⟩
    · rw [wsum_one_eq_tot]; simpa [tot_map_snd] using hp.2
    · simp only [List.mem_map] at hpt
      obtain ⟨z, hz, rfl⟩ := hpt
      exact hQt z hz

end PrismExamples.Proofs.Wlan
