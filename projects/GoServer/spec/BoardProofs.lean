import spec.Board

/-! # The rules of a move, proved for every board

spec/Board.lean says what one move does. This file proves what that means, for every board size
and every number of players: a group is exactly the stones of one colour joined through
neighbours; the stones another player loses are decided on the board with the new stone placed,
before anything is removed; the mover's own group is removed only when nothing was captured and
it has no liberty; and a position where every group has a liberty leads only to such positions. -/

namespace GoServer.Board
open LeanFM.Session

variable {n k : Nat}

set_option linter.unusedSectionVars false

/-! ## Lists without repeats -/

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    have : (as.filter fun b => !b == a).length < (a :: as).length :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simp)
    refine ⟨fun h => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length

/-- A list without repeats, all of whose members are in `L`, is no longer than `L`. -/
theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l L : List α}, l.Nodup → (∀ x ∈ l, x ∈ L) → l.length ≤ L.length
  | [], _, _, _ => by simp
  | a :: l, L, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ L := hs a (by simp)
    have := length_le_of_subset (L := L.erase a) hn.2 fun x hx =>
      (List.mem_erase_of_ne (fun e => hn.1 (by subst e; exact hx))).2 (hs x (by simp [hx]))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < L.length := List.length_pos_of_mem ha
    simp; omega

/-- ... and strictly shorter when `L` has a member it lacks. -/
theorem length_lt_of_subset {α : Type} [DecidableEq α] {l L : List α} {x : α} (hn : l.Nodup)
    (hs : ∀ y ∈ l, y ∈ L) (hx : x ∈ L) (hl : x ∉ l) : l.length < L.length := by
  have := length_le_of_subset (L := L.erase x) hn fun y hy =>
    (List.mem_erase_of_ne (fun e => hl (by subst e; exact hy))).2 (hs y hy)
  rw [List.length_erase_of_mem hx] at this
  have : 0 < L.length := List.length_pos_of_mem hx
  omega

/-! ## A recursively defined set, computed

`closure` grows its list a round at a time. When every member satisfies some `R` that `next` and
`keep` preserve, and the members of `R` fit in a list `U`, a bound of `U.length` rounds is enough:
each round that does not stop adds a member, so it stops before the bound runs out, and when it
stops nothing more can be added. -/

section closure
variable {α : Type} [DecidableEq α] (next : α → List α) (keep : α → Bool)

/-- No member's kept successor is missing. -/
def Closed (s : List α) : Prop := ∀ y ∈ s, ∀ x ∈ next y, keep x = true → x ∈ s

theorem go_spec (R : α → Prop) (U : List α) (hU : ∀ x, R x → x ∈ U)
    (hstep : ∀ y x, R y → x ∈ next y → keep x = true → R x) :
    ∀ (m : Nat) (s : List α), s.Nodup → (∀ x ∈ s, R x) → U.length < s.length + m →
      (∀ x ∈ closure.go next keep m s, R x) ∧ (∀ x ∈ s, x ∈ closure.go next keep m s) ∧
      Closed next keep (closure.go next keep m s) ∧ (closure.go next keep m s).Nodup
  | 0, s, hn, hR, hlen => by
    have := length_le_of_subset hn fun x hx => hU x (hR x hx)
    omega
  | m + 1, s, hn, hR, hlen => by
    simp only [closure.go]
    have hmem : ∀ x, x ∈ (s ++ (s.flatMap next).filter keep).eraseDups ↔
        x ∈ s ∨ ∃ y ∈ s, x ∈ next y ∧ keep x = true := by
      intro x; simp only [List.mem_eraseDups, List.mem_append, List.mem_filter, List.mem_flatMap]
      constructor
      · rintro (h | ⟨⟨y, hy, hx⟩, hk⟩)
        · exact .inl h
        · exact .inr ⟨y, hy, hx, hk⟩
      · rintro (h | ⟨y, hy, hx, hk⟩)
        · exact .inl h
        · exact .inr ⟨⟨y, hy, hx⟩, hk⟩
    have hsub : ∀ x ∈ s, x ∈ (s ++ (s.flatMap next).filter keep).eraseDups :=
      fun x hx => (hmem x).2 (.inl hx)
    split
    · next he =>
      refine ⟨hR, fun _ h => h, fun y hy x hx hk => ?_, hn⟩
      apply Classical.byContradiction; intro hxs
      have := length_lt_of_subset hn hsub ((hmem x).2 (.inr ⟨y, hy, hx, hk⟩)) hxs
      simp at he; omega
    · next he =>
      have hn' := nodup_eraseDups (s ++ (s.flatMap next).filter keep)
      have hR' : ∀ x ∈ (s ++ (s.flatMap next).filter keep).eraseDups, R x := by
        intro x hx
        rcases (hmem x).1 hx with h | ⟨y, hy, hxy, hk⟩
        · exact hR x h
        · exact hstep y x (hR y hy) hxy hk
      have := length_le_of_subset hn hsub
      simp at he
      have ⟨a, b, c, d⟩ := go_spec R U hU hstep m _ hn' hR' (by omega)
      exact ⟨a, fun x hx => b x (hsub x hx), c, d⟩

end closure

/-! ## Points, neighbours and groups -/

/-- A playable point of the board of side `n`, on the stored board. -/
def Inside (n : Nat) (p : Pt) : Prop := 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n

instance (n : Nat) (p : Pt) : Decidable (Inside n p) := by unfold Inside; infer_instance

/-- A board read as a function is framed when only playable points hold anything but border. -/
def Framed (n : Nat) (b : Pt → Cell k) : Prop := ∀ p, b p ≠ .border → Inside n p

/-- The playable points, listed. -/
def pts (n : Nat) : List Pt := (List.range n).flatMap fun y => (List.range n).map fun x => (x + 1, y + 1)

theorem mem_pts {p : Pt} : p ∈ pts n ↔ Inside n p := by
  obtain ⟨x, y⟩ := p
  simp only [pts, List.mem_flatMap, List.mem_map, List.mem_range, Inside, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, a, ha, rfl, rfl⟩; omega
  · intro h; exact ⟨y - 1, by omega, x - 1, by omega, by omega, by omega⟩

theorem length_pts : (pts n).length = n * n := by
  simp [pts, List.length_flatMap, List.map_const', List.sum_replicate_nat]

/-- Two playable points are neighbours both ways. -/
theorem nbrs_symm {r s : Pt} (hr : 1 ≤ r.1 ∧ 1 ≤ r.2) (h : s ∈ nbrs r) : r ∈ nbrs s := by
  obtain ⟨x, y⟩ := r; obtain ⟨u, v⟩ := s
  simp only [nbrs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
  omega

/-- `r` is reached from `q` through neighbours, every point on the way, both ends included,
holding `c`. -/
inductive Path (b : Pt → Cell k) (c : Cell k) (q : Pt) : Pt → Prop
  | here : b q = c → Path b c q q
  | step {r s : Pt} : Path b c q r → s ∈ nbrs r → b s = c → Path b c q s

namespace Path
variable {b : Pt → Cell k} {c : Cell k} {q : Pt}

theorem color {r : Pt} (h : Path b c q r) : b r = c := by
  cases h with
  | here h => exact h
  | step _ _ h => exact h

theorem start {r : Pt} (h : Path b c q r) : b q = c := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem trans {r s : Pt} (h₁ : Path b c q r) (h₂ : Path b c r s) : Path b c q s := by
  induction h₂ with
  | here _ => exact h₁
  | step _ hs hc ih => exact step ih hs hc

/-- On a framed board, through a colour other than border, a path runs both ways. -/
theorem symm (hf : Framed n b) (hc : c ≠ .border) {r : Pt} (h : Path b c q r) : Path b c r q := by
  induction h with
  | here h => exact here h
  | step h hs hcs ih =>
    have hr := hf _ (h.color ▸ hc)
    exact (step (here hcs) (nbrs_symm ⟨hr.1, hr.2.2.1⟩ hs) h.color).trans ih

/-- A path of `b` is a path of `b'` when `b'` holds `c` at each point the path reaches. -/
theorem transfer {b' : Pt → Cell k} {r : Pt} (h : Path b c q r)
    (hall : ∀ x, Path b c q x → b' x = c) : Path b' c q r := by
  induction h with
  | here h => exact here (hall _ (here h))
  | step h hs hcs ih => exact step ih hs (hall _ (step h hs hcs))

end Path

/-- On a framed board, the group at a point that is not border is exactly what a path reaches. -/
theorem mem_group {b : Pt → Cell k} {q r : Pt} (hf : Framed n b) (hq : b q ≠ .border) :
    r ∈ group n b q ↔ Path b (b q) q r := by
  have hstart : [q].eraseDups = [q] := by simp [List.eraseDups_cons]
  obtain ⟨hsound, hstart', hclosed, -⟩ := go_spec nbrs (b · == b q) (Path b (b q) q) (pts n)
    (fun x hx => mem_pts.2 (hf x (hx.color ▸ hq)))
    (fun y x hy hx hk => .step hy hx (by simpa using hk))
    (n * n) [q] (by simp) (by simp; exact .here rfl) (by simp [length_pts])
  unfold group closure; rw [hstart]
  refine ⟨hsound r, fun h => ?_⟩
  induction h with
  | here _ => exact hstart' q (by simp)
  | step _ hs hc ih => exact hclosed _ ih _ hs (by simp [hc])

/-- A group lists each of its points once. -/
theorem group_nodup {b : Pt → Cell k} {q : Pt} (hf : Framed n b) (hq : b q ≠ .border) :
    (group n b q).Nodup := by
  have hstart : [q].eraseDups = [q] := by simp [List.eraseDups_cons]
  obtain ⟨-, -, -, h⟩ := go_spec nbrs (b · == b q) (Path b (b q) q) (pts n)
    (fun x hx => mem_pts.2 (hf x (hx.color ▸ hq)))
    (fun y x hy hx hk => .step hy hx (by simpa using hk))
    (n * n) [q] (by simp) (by simp; exact .here rfl) (by simp [length_pts])
  unfold group closure; rw [hstart]; exact h

/-- A point's group touches an empty point. -/
def Lib (b : Pt → Cell k) (q : Pt) : Prop := ∃ m e, Path b (b q) q m ∧ e ∈ nbrs m ∧ b e = .empty

/-- Every stone's group touches an empty point. -/
def Alive (b : Pt → Cell k) : Prop := ∀ q c, b q = .stone c → Lib b q

theorem free_group_iff {b : Pt → Cell k} {q : Pt} (hf : Framed n b) (hq : b q ≠ .border) :
    free b (group n b q) = true ↔ Lib b q := by
  simp only [free, List.any_eq_true, beq_iff_eq, Lib]
  constructor
  · rintro ⟨m, hm, e, he, hb⟩; exact ⟨m, e, (mem_group hf hq).1 hm, he, hb⟩
  · rintro ⟨m, e, hm, he, hb⟩; exact ⟨m, (mem_group hf hq).2 hm, e, he, hb⟩

/-! ## The steps of placing a stone

The names below are the steps of `rules`, one definition each, so that `rules` is them by
definition. -/

section rules
variable (n : Nat) (b : Pt → Cell k) (me : Fin k) (p : Pt)

/-- Step 1: the temporary stone at `p`. -/
def placed : Pt → Cell k := except b p .next

/-- A neighbour holding another player's stone. -/
def isOther (b1 : Pt → Cell k) (q : Pt) : Bool := match b1 q with | .stone c => c != me | _ => false

/-- Step 2: the dead, all decided on the board with the temporary stone. -/
def deadOf : List Pt :=
  ((nbrs p).filter (isOther me (placed b p)) |>.flatMap fun q =>
    let g := group n (placed b p) q; if free (placed b p) g then [] else g).eraseDups

/-- Steps 3 and 4: the dead removed and our stone in place of the temporary one. -/
def after3 : Pt → Cell k := except (without (placed b p) (deadOf n b me p)) p (.stone me)

/-- Step 5: whether the move is suicide. -/
def suicide : Bool := (deadOf n b me p).isEmpty && !free (after3 n b me p) (group n (after3 n b me p) p)

theorem rules_board : (rules n b me p).1 =
    if suicide n b me p then without (after3 n b me p) (group n (after3 n b me p) p) else after3 n b me p :=
  rfl

end rules

section facts
variable {b : Pt → Cell k} {me : Fin k} {p : Pt}

theorem placed_apply (q : Pt) : placed b p q = if q = p then .next else b q := rfl

theorem without_apply (g : List Pt) (q : Pt) : without b g q = if q ∈ g then .empty else b q := by
  simp [without]

theorem framed_placed (hf : Framed n b) (hp : Inside n p) : Framed n (placed b p) := by
  intro q hq; rw [placed_apply] at hq; split at hq
  · next h => exact h ▸ hp
  · exact hf q hq

theorem mem_deadOf {x : Pt} : x ∈ deadOf n b me p ↔
    ∃ r ∈ nbrs p, isOther me (placed b p) r = true ∧ free (placed b p) (group n (placed b p) r) = false ∧
      x ∈ group n (placed b p) r := by
  simp only [deadOf, List.mem_eraseDups, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, ho⟩, hx⟩
    split at hx
    · simp at hx
    · next hfr => exact ⟨r, hr, ho, by simpa using hfr, hx⟩
  · rintro ⟨r, hr, ho, hfr, hx⟩
    exact ⟨r, ⟨hr, ho⟩, by simp [hfr, hx]⟩

theorem isOther_iff {b1 : Pt → Cell k} {q : Pt} : isOther me b1 q = true ↔ ∃ c, b1 q = .stone c ∧ c ≠ me := by
  unfold isOther; split <;> simp_all

variable (hf : Framed n b) (hp : Inside n p) (he : b p = .empty)
include hf hp he

/-- A dead point holds another player's stone, the same before and after the temporary stone. -/
theorem dead_stone {x : Pt} (hx : x ∈ deadOf n b me p) :
    ∃ c, c ≠ me ∧ x ≠ p ∧ b x = .stone c ∧ placed b p x = .stone c := by
  obtain ⟨r, _, ho, _, hg⟩ := mem_deadOf.1 hx
  obtain ⟨c, hc, hne⟩ := isOther_iff.1 ho
  have := ((mem_group (framed_placed hf hp) (by simp [hc])).1 hg).color
  rw [hc] at this
  have hxp : x ≠ p := fun e => by rw [e, placed_apply] at this; simp at this
  exact ⟨c, hne, hxp, by rw [placed_apply] at this; simpa [hxp] using this, this⟩

/-- The dead are whole groups: what a dead stone reaches through its colour is dead. -/
theorem dead_closed {x y : Pt} {c : Cell k} (hx : x ∈ deadOf n b me p) (h : Path (placed b p) c x y) :
    y ∈ deadOf n b me p := by
  obtain ⟨r, hr, ho, hfr, hg⟩ := mem_deadOf.1 hx
  obtain ⟨c', hc, _⟩ := isOther_iff.1 ho
  have hfp := framed_placed hf hp
  have hrx := (mem_group hfp (by simp [hc])).1 hg
  have : c = placed b p r := by rw [← h.start, hrx.color]
  subst this
  exact mem_deadOf.2 ⟨r, hr, ho, hfr, (mem_group hfp (by simp [hc])).2 (hrx.trans h)⟩

theorem after3_apply (q : Pt) :
    after3 n b me p q = if q = p then .stone me else if q ∈ deadOf n b me p then .empty else b q := by
  simp only [after3, except, Excepting.exceptAt, without_apply, placed_apply]
  by_cases h : q = p <;> simp [h]

theorem framed_after3 : Framed n (after3 n b me p) := by
  intro q hq; rw [after3_apply hf hp he] at hq
  by_cases h : q = p
  · exact h ▸ hp
  · simp only [h, ↓reduceIte] at hq; split at hq
    · next hd => obtain ⟨c, -, -, hb, -⟩ := dead_stone hf hp he hd; exact hf q (by simp [hb])
    · exact hf q hq

/-- Through a stone's colour, the temporary stone changes no path. -/
theorem path_placed_iff {c : Fin k} {q r : Pt} :
    Path (placed b p) (.stone c) q r ↔ Path b (.stone c) q r := by
  constructor
  · intro h; refine h.transfer fun x hx => ?_
    have := hx.color; rw [placed_apply] at this
    split at this
    · simp at this
    · exact this
  · intro h; refine h.transfer fun x hx => ?_
    have := hx.color
    have hxp : x ≠ p := fun e => by rw [e, he] at this; simp at this
    rw [placed_apply]; simpa [hxp] using this

/-- A stone that is not dead reaches through its colour only stones that are not dead. -/
theorem not_dead_path {q x : Pt} {c : Fin k} (hq : q ∉ deadOf n b me p) (h : Path b (.stone c) q x) :
    x ∉ deadOf n b me p := fun hx =>
  hq (dead_closed hf hp he hx (path_placed_iff hf hp he |>.2 (h.symm hf (by simp))))

/-- Another player's stone beside the play point that is not dead keeps a liberty other than the
play point. -/
theorem rescue {m : Pt} {c : Fin k} (hm : m ∈ nbrs p) (hb : b m = .stone c) (hc : c ≠ me)
    (hd : m ∉ deadOf n b me p) :
    ∃ m' e', Path b (.stone c) m m' ∧ e' ∈ nbrs m' ∧ b e' = .empty ∧ e' ≠ p := by
  have hfp := framed_placed hf hp
  have hmp : m ≠ p := fun e => by rw [e, he] at hb; simp at hb
  have hpm : placed b p m = .stone c := by rw [placed_apply]; simpa [hmp] using hb
  have ho : isOther me (placed b p) m = true := isOther_iff.2 ⟨c, hpm, hc⟩
  cases hfree : free (placed b p) (group n (placed b p) m) with
  | false => exact absurd (mem_deadOf.2 ⟨m, hm, ho, hfree, (mem_group hfp (by simp [hpm])).2 (.here rfl)⟩) hd
  | true =>
    obtain ⟨m', e', hpath, hen, hemp⟩ := (free_group_iff hfp (by simp [hpm])).1 hfree
    rw [hpm] at hpath
    have hep : e' ≠ p := fun e => by rw [e, placed_apply] at hemp; simp at hemp
    rw [placed_apply] at hemp; simp only [hep, ↓reduceIte] at hemp
    exact ⟨m', e', (path_placed_iff hf hp he).1 hpath, hen, hemp, hep⟩

end facts

/-- A liberty, carried to another board along a path whose stones it keeps. -/
theorem lib_of_path {b T : Pt → Cell k} {q m e : Pt} {c : Fin k} (hTq : T q = .stone c)
    (hT : ∀ x, Path b (.stone c) q x → T x = .stone c) (hm : Path b (.stone c) q m)
    (hen : e ∈ nbrs m) (hTe : T e = .empty) : Lib T q :=
  ⟨m, e, hTq ▸ hm.transfer hT, hen, hTe⟩

/-- A neighbour of a playable point holding a stone has the play point among its neighbours. -/
theorem nbr_back {b : Pt → Cell k} {m p : Pt} (hf : Framed n b) {c : Fin k} (hb : b m = .stone c)
    (h : p ∈ nbrs m) : m ∈ nbrs p := by
  have := hf m (by simp [hb]); exact nbrs_symm ⟨this.1, this.2.2.1⟩ h

/-- A move keeps every group alive: when every stone's group touches an empty point before
placing at an empty playable point, the same holds after. -/
theorem alive_rules {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) (ha : Alive b) : Alive (rules n b me p).1 := by
  have hfB := framed_after3 (me := me) hf hp he
  have hBp : after3 n b me p p = .stone me := by rw [after3_apply hf hp he]; simp
  have memO : ∀ x, x ∈ group n (after3 n b me p) p ↔ Path (after3 n b me p) (.stone me) p x := by
    intro x; rw [mem_group hfB (by simp [hBp]), hBp]
  have hbp : ∀ {x} {c : Fin k}, b x = .stone c → x ≠ p := fun hx e => by rw [e, he] at hx; simp at hx
  rw [rules_board]
  split
  · -- suicide: nothing was captured, and our group is removed
    next hs =>
    simp only [suicide, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hs
    obtain ⟨hD, -⟩ := hs
    have hB : ∀ x, x ≠ p → after3 n b me p x = b x := fun x hx => by
      rw [after3_apply hf hp he]; simp [hx, hD]
    intro q c hq
    rw [without_apply] at hq
    split at hq
    · simp at hq
    next hqO =>
    have hqp : q ≠ p := fun e => hqO ((memO q).2 (by subst e; exact .here hBp))
    have hbq : b q = .stone c := by rw [← hB q hqp]; exact hq
    have notO : ∀ x, Path b (.stone c) q x → x ∉ group n (after3 n b me p) p := by
      intro x hx hxO
      have hxB := ((memO x).1 hxO).color
      rw [hB x (hbp hx.color), hx.color] at hxB
      cases hxB
      exact hqO ((memO q).2 (((memO x).1 hxO).trans ((hx.symm hf (by simp)).transfer
        fun y hy => by rw [hB y (hbp hy.color)]; exact hy.color)))
    have hT : ∀ x, Path b (.stone c) q x → without (after3 n b me p) (group n (after3 n b me p) p) x = .stone c :=
      fun x hx => by rw [without_apply]; simp only [notO x hx, ↓reduceIte]; rw [hB x (hbp hx.color)]; exact hx.color
    have hTe : ∀ e, e ≠ p → b e = .empty → without (after3 n b me p) (group n (after3 n b me p) p) e = .empty :=
      fun e hep hbe => by rw [without_apply]; split <;> simp [hB e hep, hbe]
    have hTq : without (after3 n b me p) (group n (after3 n b me p) p) q = .stone c := hT q (.here hbq)
    obtain ⟨m, e, hm, hen, hee⟩ := ha q c hbq
    rw [hbq] at hm
    by_cases hep : e = p
    · subst hep
      have hmp := nbr_back hf hm.color hen
      by_cases hc : c = me
      · subst hc
        exact absurd ((memO m).2 (.step (.here hBp) hmp (by rw [hB m (hbp hm.color)]; exact hm.color))) (notO m hm)
      · obtain ⟨m', e', hm', hen', hee', hep'⟩ := rescue hf hp he hmp hm.color hc (by simp [hD])
        exact lib_of_path hTq hT (hm.trans hm') hen' (hTe e' hep' hee')
    · exact lib_of_path hTq hT hm hen (hTe e hep hee)
  · -- no suicide
    next hs =>
    intro q c hq
    by_cases hO : Path (after3 n b me p) (.stone me) p q
    · have hlib : Lib (after3 n b me p) p := by
        by_cases hD : deadOf n b me p = []
        · have : free (after3 n b me p) (group n (after3 n b me p) p) = true := by
            simp only [suicide, hD, List.isEmpty_nil, Bool.true_and, Bool.not_eq_true'] at hs
            simpa using hs
          exact (free_group_iff hfB (by simp [hBp])).1 this
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hD
          obtain ⟨r, hr, ho, hfr, -⟩ := mem_deadOf.1 hx
          obtain ⟨c', hc', -⟩ := isOther_iff.1 ho
          have hrD : r ∈ deadOf n b me p :=
            mem_deadOf.2 ⟨r, hr, ho, hfr, (mem_group (framed_placed hf hp) (by simp [hc'])).2 (.here rfl)⟩
          obtain ⟨-, -, hrp, -, -⟩ := dead_stone hf hp he hrD
          exact ⟨p, r, .here rfl, hr, by rw [after3_apply hf hp he]; simp [hrp, hrD]⟩
      obtain ⟨m, e, hm, hen, hee⟩ := hlib
      have hqc : after3 n b me p q = .stone me := hO.color
      refine ⟨m, e, ?_, hen, hee⟩
      rw [hqc]; rw [hBp] at hm
      exact (hO.symm hfB (by simp)).trans hm
    · have hqp : q ≠ p := fun e => hO (by subst e; exact .here hBp)
      rw [after3_apply hf hp he] at hq
      simp only [hqp, ↓reduceIte] at hq
      split at hq
      · simp at hq
      next hqD =>
      have hB : ∀ x, x ≠ p → x ∉ deadOf n b me p → after3 n b me p x = b x := fun x hx hxD => by
        rw [after3_apply hf hp he]; simp [hx, hxD]
      have hT : ∀ x, Path b (.stone c) q x → after3 n b me p x = .stone c := fun x hx => by
        rw [hB x (hbp hx.color) (not_dead_path hf hp he hqD hx)]; exact hx.color
      have hTe : ∀ e, e ≠ p → b e = .empty → after3 n b me p e = .empty := fun e hep hbe => by
        have : e ∉ deadOf n b me p := fun hd => by
          obtain ⟨_, -, -, h, -⟩ := dead_stone hf hp he hd; rw [hbe] at h; simp at h
        rw [hB e hep this, hbe]
      have hTq : after3 n b me p q = .stone c := hT q (.here hq)
      obtain ⟨m, e, hm, hen, hee⟩ := ha q c hq
      rw [hq] at hm
      by_cases hep : e = p
      · subst hep
        have hmp := nbr_back hf hm.color hen
        by_cases hc : c = me
        · subst hc
          exact absurd ((Path.step (.here hBp) hmp (hT m hm)).trans
            ((hm.transfer hT).symm hfB (by simp))) hO
        · obtain ⟨m', e', hm', hen', hee', hep'⟩ :=
            rescue hf hp he hmp hm.color hc (not_dead_path hf hp he hqD hm)
          exact lib_of_path hTq hT (hm.trans hm') hen' (hTe e' hep' hee')
      · exact lib_of_path hTq hT hm hen (hTe e hep hee)

/-- The result of placing, point by point: our stone at the play point unless the move is suicide;
another point is emptied when it is dead, or when the move is suicide and it is in our group. -/
theorem rules_apply {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) (x : Pt) :
    (rules n b me p).1 x =
      if suicide n b me p ∧ x ∈ group n (after3 n b me p) p then .empty
      else if x = p then .stone me else if x ∈ deadOf n b me p then .empty else b x := by
  rw [rules_board]
  split <;> simp_all [without_apply, after3_apply hf hp he]

/-- The play point holds the mover's stone after a move, unless the move is suicide. -/
theorem play_point {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) : (rules n b me p).1 p = if suicide n b me p then .empty else .stone me := by
  have hBp : after3 n b me p p = .stone me := by rw [after3_apply hf hp he]; simp
  rw [rules_apply hf hp he]
  have : p ∈ group n (after3 n b me p) p :=
    (mem_group (framed_after3 hf hp he) (by simp [hBp])).2 (.here rfl)
  by_cases h : suicide n b me p <;> simp [h, this]

/-- Another player's stone is captured exactly when, with the new stone placed and before anything
is removed, its group touches the play point and has no liberty. -/
theorem captured_iff {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) {x : Pt} {c : Fin k} (hx : b x = .stone c) (hc : c ≠ me) :
    (rules n b me p).1 x = .empty ↔ ∃ r ∈ nbrs p, Path b (.stone c) r x ∧ ¬ Lib (placed b p) r := by
  have hfp := framed_placed hf hp
  have hxp : x ≠ p := fun e => by rw [e, he] at hx; simp at hx
  have hBp : after3 n b me p p = .stone me := by rw [after3_apply hf hp he]; simp
  have notO : x ∉ group n (after3 n b me p) p := fun h => by
    have := ((mem_group (framed_after3 hf hp he) (by simp [hBp])).1 h).color
    rw [hBp, after3_apply hf hp he] at this
    split at this
    · contradiction
    · split at this
      · simp at this
      · rw [hx] at this; cases this; exact hc rfl
  rw [rules_apply hf hp he]
  simp only [notO, and_false, ↓reduceIte, hxp]
  constructor
  · intro h
    split at h
    · next hd =>
      obtain ⟨r, hr, ho, hfr, hg⟩ := mem_deadOf.1 hd
      obtain ⟨c', hc', -⟩ := isOther_iff.1 ho
      have hpath := (mem_group hfp (by simp [hc'])).1 hg
      rw [hc'] at hpath
      have hcol := hpath.color
      rw [placed_apply] at hcol; simp only [hxp, ↓reduceIte, hx] at hcol; cases hcol
      refine ⟨r, hr, (path_placed_iff hf hp he).1 hpath, fun hl => ?_⟩
      rw [← free_group_iff hfp (by simp [hc'])] at hl; simp [hl] at hfr
    · rw [hx] at h; simp at h
  · rintro ⟨r, hr, hpath, hl⟩
    have hrp : r ≠ p := fun e => by have := hpath.start; rw [e, he] at this; simp at this
    have hpr : placed b p r = .stone c := by rw [placed_apply]; simpa [hrp] using hpath.start
    have hd : x ∈ deadOf n b me p := mem_deadOf.2 ⟨r, hr, isOther_iff.2 ⟨c, hpr, hc⟩,
      by cases h : free (placed b p) (group n (placed b p) r) with
        | false => rfl
        | true => exact absurd ((free_group_iff hfp (by simp [hpr])).1 h) hl,
      (mem_group hfp (by simp [hpr])).2 (by rw [hpr]; exact (path_placed_iff hf hp he).2 hpath)⟩
    simp [hd]

/-- The mover's stone is removed exactly when no other player's group beside the play point loses
its last liberty to it, and the mover's own group, with the stone placed, has no liberty. -/
theorem suicide_iff {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) :
    (rules n b me p).1 p = .empty ↔
      (∀ r ∈ nbrs p, ∀ c, b r = .stone c → c ≠ me → Lib (placed b p) r) ∧
      ¬ Lib (except b p (.stone me)) p := by
  have hfp := framed_placed hf hp
  have hfB := framed_after3 (me := me) hf hp he
  have hBp : after3 n b me p p = .stone me := by rw [after3_apply hf hp he]; simp
  have hD : deadOf n b me p = [] ↔ ∀ r ∈ nbrs p, ∀ c, b r = .stone c → c ≠ me → Lib (placed b p) r := by
    constructor
    · intro h r hr c hb hc
      have hrp : r ≠ p := fun e => by rw [e, he] at hb; simp at hb
      have hpr : placed b p r = .stone c := by rw [placed_apply]; simpa [hrp] using hb
      apply (free_group_iff hfp (by simp [hpr])).1
      cases hfr : free (placed b p) (group n (placed b p) r) with
      | true => rfl
      | false =>
        have : r ∈ deadOf n b me p := mem_deadOf.2 ⟨r, hr, isOther_iff.2 ⟨c, hpr, hc⟩, hfr,
          (mem_group hfp (by simp [hpr])).2 (.here rfl)⟩
        simp [h] at this
    · intro h
      apply List.eq_nil_iff_forall_not_mem.2
      intro x hx
      obtain ⟨r, hr, ho, hfr, -⟩ := mem_deadOf.1 hx
      obtain ⟨c, hc, hne⟩ := isOther_iff.1 ho
      have hrp : r ≠ p := fun e => by rw [e, placed_apply] at hc; simp at hc
      have hbr : b r = .stone c := by rw [placed_apply] at hc; simpa [hrp] using hc
      have := (free_group_iff hfp (by simp [hc])).2 (h r hr c hbr hne)
      simp [this] at hfr
  have hB : deadOf n b me p = [] → after3 n b me p = except b p (.stone me) := fun h => by
    funext x; rw [after3_apply hf hp he]; simp [h, except, Excepting.exceptAt]
  rw [play_point hf hp he, ← hD]
  constructor
  · intro h
    split at h
    · next hs =>
      simp only [suicide, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hs
      refine ⟨hs.1, fun hl => ?_⟩
      rw [← hB hs.1, ← free_group_iff hfB (by simp [hBp])] at hl
      simp [hl] at hs
    · simp at h
  · rintro ⟨h0, hl⟩
    have : suicide n b me p = true := by
      simp only [suicide, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true']
      refine ⟨h0, ?_⟩
      cases hfr : free (after3 n b me p) (group n (after3 n b me p) p) with
      | false => rfl
      | true => rw [free_group_iff hfB (by simp [hBp]), hB h0] at hfr; exact absurd hfr hl
    simp [this]

/-- Only the play point gains anything: any other point keeps what it held or is emptied. -/
theorem frame {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) {x : Pt} (hx : x ≠ p) :
    (rules n b me p).1 x = b x ∨ (rules n b me p).1 x = .empty := by
  rw [rules_apply hf hp he]
  by_cases h1 : suicide n b me p = true ∧ x ∈ group n (after3 n b me p) p
  · simp [h1]
  · by_cases h2 : x ∈ deadOf n b me p <;> simp [h1, hx, h2]

/-- No stone appears except the mover's, at the play point. -/
theorem no_new_stone {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) {x : Pt} {c : Fin k} (h : (rules n b me p).1 x = .stone c) :
    b x = .stone c ∨ (x = p ∧ c = me) := by
  by_cases hx : x = p
  · rw [hx, play_point hf hp he] at h; split at h <;> simp_all
  · rcases frame hf hp he hx (me := me) with h' | h'
    · exact .inl (h' ▸ h)
    · rw [h'] at h; simp at h

/-! ## Losses

Each player's losses grow by exactly the stones of theirs that left the board. -/

theorem pts_nodup : (pts n).Nodup := by
  unfold pts List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun y _ => List.pairwise_map.2 (List.nodup_range.imp fun h e => h (by simp at e; omega)), ?_⟩
  exact List.nodup_range.imp fun h a ha b hb e => by
    simp only [List.mem_map] at ha hb
    obtain ⟨_, -, rfl⟩ := ha; obtain ⟨_, -, rfl⟩ := hb
    simp at e; omega

/-- Counting over a list without repeats, restricted to the members of another, counts over
that other. -/
theorem countP_mem {α : Type} [DecidableEq α] {L g : List α} (hL : L.Nodup) (hg : g.Nodup)
    (hs : ∀ x ∈ g, x ∈ L) (q : α → Bool) :
    L.countP (fun x => q x && decide (x ∈ g)) = g.countP q := by
  rw [← List.countP_filter]
  apply List.Perm.countP_eq
  apply (List.perm_ext_iff_of_nodup (hL.sublist List.filter_sublist) hg).2
  intro x; simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs x h, h⟩⟩

/-- Five counts that agree point by point agree over a list. -/
theorem countP_sum {α : Type} (L : List α) (a b c d e : α → Bool)
    (h : ∀ x, (if a x then 1 else 0) + (if b x then 1 else 0) + (if c x then 1 else 0) =
      (if d x then 1 else 0) + (if e x then 1 else 0)) :
    L.countP a + L.countP b + L.countP c = L.countP d + L.countP e := by
  induction L with
  | nil => simp
  | cons x xs ih => have := h x; simp only [List.countP_cons]; omega

/-- How many stones of player `c` a board holds on its playable points. -/
def count (n : Nat) (b : Pt → Cell k) (c : Fin k) : Nat := (pts n).countP fun x => b x == .stone c

theorem rules_losses (b : Pt → Cell k) (me : Fin k) (p : Pt) (c : Fin k) : (rules n b me p).2 c =
    ((deadOf n b me p).filter (placed b p · == .stone c)).length +
      if suicide n b me p && c == me then (group n (after3 n b me p) p).length else 0 := rfl

/-- What player `c` has on the board after a move and has lost by it is what they had before, plus
the stone placed when `c` is the mover. -/
theorem count_rules {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) (c : Fin k) :
    count n (rules n b me p).1 c + (rules n b me p).2 c = count n b c + if c = me then 1 else 0 := by
  have hfB := framed_after3 (me := me) hf hp he
  have hBp : after3 n b me p p = .stone me := by rw [after3_apply hf hp he]; simp
  have hO := group_nodup hfB (by simp [hBp] : after3 n b me p p ≠ .border)
  have memO : ∀ x, x ∈ group n (after3 n b me p) p ↔ Path (after3 n b me p) (.stone me) p x := by
    intro x; rw [mem_group hfB (by simp [hBp]), hBp]
  have hD : (deadOf n b me p).Nodup := nodup_eraseDups _
  have hDin : ∀ x ∈ deadOf n b me p, x ∈ pts n := fun x hx => by
    obtain ⟨c, _, _, hb, _⟩ := dead_stone hf hp he hx; exact mem_pts.2 (hf x (by simp [hb]))
  have hOin : ∀ x ∈ group n (after3 n b me p) p, x ∈ pts n := fun x hx =>
    mem_pts.2 (hfB x (by rw [((memO x).1 hx).color]; simp))
  have hpin : p ∈ pts n := mem_pts.2 hp
  -- the dead counted over the board are the dead listed
  have e1 : (pts n).countP (fun x => (b x == .stone c) && decide (x ∈ deadOf n b me p)) =
      ((deadOf n b me p).filter (placed b p · == .stone c)).length := by
    rw [countP_mem pts_nodup hD hDin, ← List.countP_eq_length_filter]
    apply List.countP_congr; intro x hx
    obtain ⟨_, _, hxp, _, _⟩ := dead_stone hf hp he hx
    simp [placed_apply, hxp]
  have e2 : (pts n).countP (fun x => (suicide n b me p && c == me) && decide (x ∈ group n (after3 n b me p) p)) =
      if suicide n b me p && c == me then (group n (after3 n b me p) p).length else 0 := by
    rw [countP_mem pts_nodup hO hOin]; split <;> simp_all
  have e3 : (pts n).countP (fun x => decide (c = me) && decide (x ∈ [p])) = if c = me then 1 else 0 := by
    rw [countP_mem pts_nodup (by simp) (by simpa using hpin)]; by_cases h : c = me <;> simp [h]
  have hsD : suicide n b me p = true → deadOf n b me p = [] := fun h => by
    simp only [suicide, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.1
  have hOx : ∀ x, x ∈ group n (after3 n b me p) p → x ≠ p → b x = .stone me ∧ x ∉ deadOf n b me p := by
    intro x hx hxp
    have := ((memO x).1 hx).color
    rw [after3_apply hf hp he] at this; simp only [hxp, ↓reduceIte] at this
    split at this
    · simp at this
    · exact ⟨this, by assumption⟩
  have hpO : p ∈ group n (after3 n b me p) p := (memO p).2 (.here hBp)
  have key := countP_sum (pts n) (fun x => (rules n b me p).1 x == .stone c)
    (fun x => (b x == .stone c) && decide (x ∈ deadOf n b me p))
    (fun x => (suicide n b me p && c == me) && decide (x ∈ group n (after3 n b me p) p))
    (fun x => b x == .stone c) (fun x => decide (c = me) && decide (x ∈ [p])) (by
      intro x
      rw [rules_apply hf hp he]
      by_cases hs : suicide n b me p = true
      · have hD0 := hsD hs
        by_cases hxO : x ∈ group n (after3 n b me p) p
        · by_cases hxp : x = p
          · subst hxp; by_cases h : c = me <;> simp [hs, hxO, he, h, hD0]
          · have := (hOx x hxO hxp).1
            by_cases h : c = me
            · subst h; simp [hs, hxO, hxp, this, hD0]
            · simp [hs, hxO, hxp, this, hD0, Ne.symm h, h]
        · by_cases hxp : x = p
          · exact absurd (hxp ▸ hpO) hxO
          · simp [hs, hxO, hxp, hD0]
      · have hs' : suicide n b me p = false := by simpa using hs
        by_cases hxp : x = p
        · subst hxp
          have : x ∉ deadOf n b me x := fun h => by obtain ⟨_, _, h', _, _⟩ := dead_stone hf hp he h; exact h' rfl
          by_cases h : c = me
          · subst h; simp [hs', he, this]
          · simp [hs', he, this, Ne.symm h, h]
        · by_cases hxD : x ∈ deadOf n b me p
          · simp [hs', hxp, hxD]
          · simp [hs', hxp, hxD])
  unfold count; rw [rules_losses, ← e1, ← e2, ← e3]
  have : (pts n).countP (fun x => (b x == .stone c) && decide (x ∈ deadOf n b me p)) =
    (pts n).countP (fun x => (b x == .stone c) && decide (x ∈ deadOf n b me p)) := rfl
  omega

/-! ## One move of the game

A position's board is read as a function of points. A position is well formed when its board is a
board of side `n` with its border, and its losses have one entry per player; `start` is, and
`play` keeps it so. For a well-formed position whose every group has a liberty, a stone placed on
an empty point gives a position where every group has a liberty, the border unchanged, every
other point kept or emptied, no stone new but the mover's at the play point, and each player's
losses grown by exactly the stones of theirs that left the board. -/

/-- A board read as a function of points. -/
def cells (b : Board k) : Pt → Cell k := fun p => get b p.1 p.2

theorem get_tabulate (f : Pt → Cell k) (x y : Nat) :
    get (tabulate n f) x y = if Inside n (x, y) then f (x, y) else .border := by
  unfold get tabulate Inside
  by_cases hy : y < n + 2
  · by_cases hx : x < n + 2
    · simp [Array.getD, hx, hy]
    · simp [Array.getD, hx, hy]; omega
  · simp [Array.getD, hy]; omega

/-- On a framed function, reading the board it tabulates gives it back. -/
theorem cells_tabulate {f : Pt → Cell k} (hf : Framed n f) : cells (tabulate n f) = f := by
  funext q; obtain ⟨x, y⟩ := q
  simp only [cells, get_tabulate]
  split
  · rfl
  · next h => exact (Classical.byContradiction fun hne => h (hf _ (Ne.symm hne |>.symm))).symm

theorem framed_tabulate (f : Pt → Cell k) : Framed n (cells (tabulate n f)) := by
  intro q hq; obtain ⟨x, y⟩ := q
  simp only [cells, get_tabulate] at hq; split at hq
  · assumption
  · exact absurd rfl hq

/-- The board after placing is framed. -/
theorem framed_rules {b : Pt → Cell k} {me : Fin k} {p : Pt} (hf : Framed n b) (hp : Inside n p)
    (he : b p = .empty) : Framed n (rules n b me p).1 := by
  have hfB := framed_after3 (me := me) hf hp he
  have hBp : after3 n b me p p = .stone me := by rw [after3_apply hf hp he]; simp
  intro x hx
  rw [rules_apply hf hp he] at hx
  split at hx
  · next h => exact hfB x (by rw [((mem_group hfB (by simp [hBp])).1 h.2).color, hBp]; simp)
  · split at hx
    · next h => exact h ▸ hp
    · split at hx
      · next h => obtain ⟨_, _, _, hb, _⟩ := dead_stone hf hp he h; exact hf x (by simp [hb])
      · exact hf x hx

/-- A well-formed position. -/
structure WellFormed (s : State n k) : Prop where
  framed : Framed n (cells s.board)
  board : s.board = tabulate n (cells s.board)
  losses : s.losses.size = k

theorem start_wellFormed : WellFormed (start n k) := by
  have hf : Framed n (fun q : Pt => if Inside n q then (Cell.empty : Cell (k + 1)) else .border) := by
    intro q hq; simp only at hq; split at hq
    · assumption
    · exact absurd rfl hq
  have hc : cells (start n k).board = fun q => if Inside n q then .empty else .border := by
    funext q; obtain ⟨x, y⟩ := q; simp [start, emptyBoard, cells, get_tabulate]
  refine ⟨?_, ?_, by simp [start]⟩
  · rw [hc]; exact hf
  · rw [hc]; simp only [start, emptyBoard, tabulate]
    congr; funext y; congr; funext x; split <;> simp_all [Inside]

/-- The board after placing at column `x`, row `y`, read as a function: the rules' board. -/
theorem cells_play {s : State n k} (hw : WellFormed s) {x y : Fin n} (hl : legal s (.place x y)) :
    cells (play s (.place x y)).board = (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).1 :=
  cells_tabulate (framed_rules hw.framed (by simp [Inside]; omega) hl)

theorem play_wellFormed {s : State n k} (hw : WellFormed s) (mv : Move n) (hl : legal s mv) :
    WellFormed (play s mv) := by
  cases mv with
  | pass => exact ⟨hw.framed, hw.board, hw.losses⟩
  | place x y =>
    have h := cells_play hw hl
    refine ⟨?_, ?_, by simp [play, hw.losses]⟩
    · rw [h]; exact framed_rules hw.framed (by simp [Inside]; omega) hl
    · rw [h]; rfl

/-- The laws of placing a stone, for every board size and every number of players. -/
theorem place_laws {s : State n k} (hw : WellFormed s) (ha : Alive (cells s.board)) {x y : Fin n}
    (hl : legal s (.place x y)) :
    let s' := play s (.place x y)
    let p : Pt := (x.val + 1, y.val + 1)
    Alive (cells s'.board) ∧
    (∀ q, ¬ Inside n q → cells s'.board q = cells s.board q) ∧
    (∀ q, q ≠ p → cells s'.board q = cells s.board q ∨ cells s'.board q = .empty) ∧
    (∀ q c, cells s'.board q = .stone c → cells s.board q = .stone c ∨ (q = p ∧ c = s.toMove)) ∧
    (∀ c : Fin k, s'.losses.getD c.val 0 + count n (cells s'.board) c =
      s.losses.getD c.val 0 + count n (cells s.board) c + if c = s.toMove then 1 else 0) := by
  intro s' p
  have hp : Inside n p := by simp [p, Inside]; omega
  have hb := cells_play hw hl
  have hf' := (play_wellFormed hw _ hl).framed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hb]; exact alive_rules hw.framed hp hl ha
  · intro q hq
    have h1 := Classical.byContradiction fun h => hq (hf' q h)
    have h2 := Classical.byContradiction fun h => hq (hw.framed q h)
    rw [h1, h2]
  · intro q hq; rw [hb]; exact frame hw.framed hp hl hq
  · intro q c h; rw [hb] at h; exact no_new_stone hw.framed hp hl h
  · intro c
    have := count_rules (me := s.toMove) hw.framed hp hl c
    rw [hb]
    show (s.losses.mapIdx fun i l => l + if h : i < k then (rules n (cells s.board) s.toMove p).2 ⟨i, h⟩ else 0).getD c.val 0 + _ = _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, hw.losses, c.isLt,
      Array.getElem?_eq_getElem, Option.map_some, Option.getD_some, ↓reduceDIte]
    simp only [p] at this
    have hc : (rules n (cells s.board) s.toMove p).2 ⟨c.val, c.isLt⟩ =
      (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).2 c := rfl
    rw [hc]
    omega

end GoServer.Board
