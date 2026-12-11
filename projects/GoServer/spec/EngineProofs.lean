import spec.BoardChecks
import spec.BoardProofs

namespace GoServer.Board
open LeanFM.Session

set_option linter.unusedSectionVars false

variable {n k : Nat}

/-! ## Boards and scratch boards as arrays of rows -/

section arrays
variable {α : Type}

/-- Reading row `y`, column `x`, with a default off the stored rows. -/
def at2 (b : Array (Array α)) (d : α) (x y : Nat) : α := (b.getD y #[]).getD x d

/-- Writing row `y`, column `x`; nothing off the stored rows. -/
def mod2 (b : Array (Array α)) (x y : Nat) (c : α) : Array (Array α) := b.modify y (·.setIfInBounds x c)

/-- Rows of side `n` plus the border. -/
def Shaped (n : Nat) (b : Array (Array α)) : Prop := b.size = n + 2 ∧ ∀ i (h : i < b.size), b[i].size = n + 2

theorem at2_mod2 {b : Array (Array α)} {d c : α} {x y u v : Nat} (hs : Shaped n b) (hx : x < n + 2)
    (hy : y < n + 2) : at2 (mod2 b x y c) d u v = if u = x ∧ v = y then c else at2 b d u v := by
  unfold at2 mod2
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hv : v = y
  · subst hv
    have hy' : v < b.size := by rw [hs.1]; exact hy
    simp only [Array.getElem?_eq_getElem hy', ↓reduceIte, Option.map_some, Option.getD_some]
    rw [Array.getElem?_setIfInBounds]
    by_cases hu : u = x
    · subst hu; have := hs.2 v hy'; simp [this, hx]
    · simp [Ne.symm hu, hu]
  · simp [Ne.symm hv, hv]

theorem shaped_mod2 {b : Array (Array α)} {c : α} {x y : Nat} (hs : Shaped n b) : Shaped n (mod2 b x y c) := by
  refine ⟨by simp [mod2, hs.1], fun i h => ?_⟩
  simp only [mod2, Array.getElem_modify]
  have h' : i < b.size := by simpa [mod2] using h
  split <;> simp [hs.2 i h']

end arrays

/-! ## Regions through unmarked stones

A search with a scratch board visits the stones of its colour reachable without passing a marked
point. That region is a path on the board with the marked points masked out as border. -/

/-- The board with the marked points read as border. -/
def mask (F : Pt → Cell k) (M : Pt → Bool) : Pt → Cell k := fun q => if M q = true then .border else F q

theorem mask_eq {F : Pt → Cell k} {M : Pt → Bool} {col : Cell k} (hcol : col ≠ .border) {q : Pt} :
    mask F M q = col ↔ M q = false ∧ F q = col := by
  unfold mask; split
  · next h => simp only [h, Bool.true_eq_false, false_and, iff_false]; exact fun e => hcol e.symm
  · next h => simp [h]

theorem framed_mask {F : Pt → Cell k} (hF : Framed n F) (M : Pt → Bool) : Framed n (mask F M) := by
  intro q hq; unfold mask at hq; split at hq
  · exact absurd rfl hq
  · exact hF q hq

/-- One search, as a link of the chain: what it marks is what was marked, or its region. -/
def Link (F : Pt → Cell k) (col : Cell k) (T T' : Pt → Bool) (w : Pt) : Prop :=
  ∀ q, T' q = true ↔ T q = true ∨ Path (mask F T) col w q

/-- The four searches from a stone's neighbours, after marking it, mark exactly what was marked and
the stone's region. -/
theorem chain {F : Pt → Cell k} {col : Cell k} (hcol : col ≠ .border) {v : Pt} {T T1 T2 T3 T4 T5 : Pt → Bool}
    (hv : mask F T v = col) (h1 : ∀ q, T1 q = true ↔ T q = true ∨ q = v)
    (h2 : Link F col T1 T2 (v.1 - 1, v.2)) (h3 : Link F col T2 T3 (v.1 + 1, v.2))
    (h4 : Link F col T3 T4 (v.1, v.2 - 1)) (h5 : Link F col T4 T5 (v.1, v.2 + 1)) :
    ∀ q, T5 q = true ↔ T q = true ∨ Path (mask F T) col v q := by
  -- the links only add
  have m1 : ∀ q, T q = true → T1 q = true := fun q h => (h1 q).2 (.inl h)
  have m2 : ∀ q, T1 q = true → T2 q = true := fun q h => (h2 q).2 (.inl h)
  have m3 : ∀ q, T2 q = true → T3 q = true := fun q h => (h3 q).2 (.inl h)
  have m4 : ∀ q, T3 q = true → T4 q = true := fun q h => (h4 q).2 (.inl h)
  have m5 : ∀ q, T4 q = true → T5 q = true := fun q h => (h5 q).2 (.inl h)
  -- a path avoiding more marks avoids fewer
  have tr : ∀ {T' : Pt → Bool} {w q : Pt}, (∀ z, T z = true → T' z = true) →
      Path (mask F T') col w q → Path (mask F T) col w q := fun hsub h =>
    h.transfer fun z hz => by
      have := (mask_eq hcol).1 hz.color
      exact (mask_eq hcol).2 ⟨by cases e : T z <;> simp_all [hsub z], this.2⟩
  have reach : ∀ {T' : Pt → Bool} {w q : Pt}, (∀ z, T z = true → T' z = true) → w ∈ nbrs v →
      Path (mask F T') col w q → Path (mask F T) col v q := fun hsub hw h =>
    (Path.step (.here hv) hw (tr hsub h).start).trans (tr hsub h)
  have hw : ∀ {w}, w = (v.1 - 1, v.2) ∨ w = (v.1 + 1, v.2) ∨ w = (v.1, v.2 - 1) ∨ w = (v.1, v.2 + 1) →
      w ∈ nbrs v := by
    intro w h; obtain ⟨x, y⟩ := v; simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false]; exact h
  intro q
  constructor
  · intro h
    rcases (h5 q).1 h with h | h
    · rcases (h4 q).1 h with h | h
      · rcases (h3 q).1 h with h | h
        · rcases (h2 q).1 h with h | h
          · rcases (h1 q).1 h with h | h
            · exact .inl h
            · exact .inr (by subst h; exact .here hv)
          · exact .inr (reach m1 (hw (.inl rfl)) h)
        · exact .inr (reach (fun z hz => m2 z (m1 z hz)) (hw (.inr (.inl rfl))) h)
      · exact .inr (reach (fun z hz => m3 z (m2 z (m1 z hz))) (hw (.inr (.inr (.inl rfl)))) h)
    · exact .inr (reach (fun z hz => m4 z (m3 z (m2 z (m1 z hz)))) (hw (.inr (.inr (.inr rfl)))) h)
  · rintro (h | h)
    · exact m5 q (m4 q (m3 q (m2 q (m1 q h))))
    -- where a point of the region came from: the stone, or one of the four searches
    have src : ∀ u, T5 u = true → T u = false → u = v ∨ Path (mask F T1) col (v.1 - 1, v.2) u ∨
        Path (mask F T2) col (v.1 + 1, v.2) u ∨ Path (mask F T3) col (v.1, v.2 - 1) u ∨
        Path (mask F T4) col (v.1, v.2 + 1) u := by
      intro u hu hT
      rcases (h5 u).1 hu with hu | hu
      · rcases (h4 u).1 hu with hu | hu
        · rcases (h3 u).1 hu with hu | hu
          · rcases (h2 u).1 hu with hu | hu
            · rcases (h1 u).1 hu with hu | hu
              · simp [hT] at hu
              · exact .inl hu
            · exact .inr (.inl hu)
          · exact .inr (.inr (.inl hu))
        · exact .inr (.inr (.inr (.inl hu)))
      · exact .inr (.inr (.inr (.inr hu)))
    -- a point not marked at a link and holding the colour unmasked
    have open_at : ∀ {T' : Pt → Bool} {z : Pt}, mask F T z = col → T' z = false → mask F T' z = col :=
      fun hz h => (mask_eq hcol).2 ⟨h, ((mask_eq hcol).1 hz).2⟩
    induction h with
    | here _ => exact m5 v (m4 v (m3 v (m2 v ((h1 v).2 (.inr rfl)))))
    | @step u u' hu hn hc ih =>
      have hTu : T u = false := ((mask_eq hcol).1 hu.color).1
      rcases src u ih hTu with e | hp | hp | hp | hp
      · subst e
        obtain ⟨x, y⟩ := u
        simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with e | e | e | e <;> subst e
        · cases hz : T1 (x - 1, y)
          · exact m5 _ (m4 _ (m3 _ ((h2 _).2 (.inr (.here (open_at hc hz))))))
          · exact m5 _ (m4 _ (m3 _ (m2 _ hz)))
        · cases hz : T2 (x + 1, y)
          · exact m5 _ (m4 _ ((h3 _).2 (.inr (.here (open_at hc hz)))))
          · exact m5 _ (m4 _ (m3 _ hz))
        · cases hz : T3 (x, y - 1)
          · exact m5 _ ((h4 _).2 (.inr (.here (open_at hc hz))))
          · exact m5 _ (m4 _ hz)
        · cases hz : T4 (x, y + 1)
          · exact (h5 _).2 (.inr (.here (open_at hc hz)))
          · exact m5 _ hz
      · cases hz : T1 u'
        · exact m5 _ (m4 _ (m3 _ ((h2 _).2 (.inr (.step hp hn (open_at hc hz))))))
        · exact m5 _ (m4 _ (m3 _ (m2 _ hz)))
      · cases hz : T2 u'
        · exact m5 _ (m4 _ ((h3 _).2 (.inr (.step hp hn (open_at hc hz)))))
        · exact m5 _ (m4 _ (m3 _ hz))
      · cases hz : T3 u'
        · exact m5 _ ((h4 _).2 (.inr (.step hp hn (open_at hc hz))))
        · exact m5 _ (m4 _ hz)
      · cases hz : T4 u'
        · exact (h5 _).2 (.inr (.step hp hn (open_at hc hz)))
        · exact m5 _ hz

/-- Where a point marked by the four searches came from: it was marked, it is the stone, or one of
the searches reached it. -/
theorem chain_src {F : Pt → Cell k} {col : Cell k} {v : Pt} {T T1 T2 T3 T4 T5 : Pt → Bool}
    (h1 : ∀ q, T1 q = true ↔ T q = true ∨ q = v)
    (h2 : Link F col T1 T2 (v.1 - 1, v.2)) (h3 : Link F col T2 T3 (v.1 + 1, v.2))
    (h4 : Link F col T3 T4 (v.1, v.2 - 1)) (h5 : Link F col T4 T5 (v.1, v.2 + 1)) {u : Pt}
    (hu : T5 u = true) : T u = true ∨ u = v ∨ Path (mask F T1) col (v.1 - 1, v.2) u ∨
      Path (mask F T2) col (v.1 + 1, v.2) u ∨ Path (mask F T3) col (v.1, v.2 - 1) u ∨
      Path (mask F T4) col (v.1, v.2 + 1) u := by
  rcases (h5 u).1 hu with hu | hu
  · rcases (h4 u).1 hu with hu | hu
    · rcases (h3 u).1 hu with hu | hu
      · rcases (h2 u).1 hu with hu | hu
        · exact ((h1 u).1 hu).elim .inl (.inr ∘ .inl)
        · exact .inr (.inr (.inl hu))
      · exact .inr (.inr (.inr (.inl hu)))
    · exact .inr (.inr (.inr (.inr (.inl hu))))
  · exact .inr (.inr (.inr (.inr (.inr hu))))

/-! ## The search -/

/-- The points a scratch board marks. -/
def marks (s : Scratch) : Pt → Bool := fun q => seen s q.1 q.2

theorem marks_see {s : Scratch} {x y : Nat} (hs : Shaped n s) (hx : x < n + 2) (hy : y < n + 2) (q : Pt) :
    marks (see s x y) q = true ↔ marks s q = true ∨ q = (x, y) := by
  obtain ⟨u, v⟩ := q
  show at2 (mod2 s x y true) false u v = true ↔ at2 s false u v = true ∨ (u, v) = (x, y)
  rw [at2_mod2 hs hx hy]; by_cases h : u = x ∧ v = y
  · simp [h]
  · simp only [h, ↓reduceIte]
    constructor
    · exact .inl
    · rintro (h' | h')
      · exact h'
      · simp only [Prod.mk.injEq] at h'; exact absurd h' h

/-- How many playable points hold `col` unmarked. -/
def unmarked (n : Nat) (F : Pt → Cell k) (col : Cell k) (M : Pt → Bool) : Nat :=
  (pts n).countP fun q => F q == col && !M q

theorem unmarked_mono {F : Pt → Cell k} {col : Cell k} {M M' : Pt → Bool}
    (h : ∀ q, M q = true → M' q = true) : unmarked n F col M' ≤ unmarked n F col M := by
  apply List.countP_mono_left; intro q _ hq
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hq ⊢
  exact ⟨hq.1, by cases e : M q <;> simp_all [h q]⟩

theorem unmarked_mark {F : Pt → Cell k} {col : Cell k} {M M' : Pt → Bool} {v : Pt} (hv : Inside n v)
    (hFv : F v = col) (hMv : M v = false) (h : ∀ q, M' q = true ↔ M q = true ∨ q = v) :
    unmarked n F col M' + 1 = unmarked n F col M := by
  unfold unmarked
  have e := countP_mem (L := pts n) (g := [v]) pts_nodup (by simp)
    (fun x hx => by simp at hx; exact hx ▸ mem_pts.2 hv) (fun _ => true)
  have := countP_sum (pts n) (fun q => F q == col && !M' q) (fun q => true && decide (q ∈ [v])) (fun _ => false)
    (fun q => F q == col && !M q) (fun _ => false) (by
      intro q
      by_cases hq : q = v
      · subst hq; have := (h q).2 (.inr rfl); simp [hFv, hMv, this]
      · have : M' q = M q := by
          have := h q
          cases e : M q <;> cases e' : M' q <;> simp_all
        simp [hq, this])
  simp at e this; omega

/-- A path avoiding more marks, from a neighbour, extends to one avoiding fewer, from the stone. -/
theorem reach_back {F : Pt → Cell k} {col : Cell k} (hcol : col ≠ .border) {T T' : Pt → Bool} {v w q : Pt}
    (hv : mask F T v = col) (hsub : ∀ z, T z = true → T' z = true) (hw : w ∈ nbrs v)
    (h : Path (mask F T') col w q) : Path (mask F T) col v q := by
  have tr : Path (mask F T) col w q := h.transfer fun z hz => by
    have := (mask_eq hcol).1 hz.color
    exact (mask_eq hcol).2 ⟨by cases e : T z <;> simp_all [hsub z], this.2⟩
  exact (Path.step (.here hv) hw tr.start).trans tr

/-- The four searches find a liberty exactly when the stone's region touches an empty point. -/
theorem chain_lib {F : Pt → Cell k} {col : Cell k} (hcol : col ≠ .border) {v : Pt} {T T1 T2 T3 T4 T5 : Pt → Bool}
    (hv : mask F T v = col) (h1 : ∀ q, T1 q = true ↔ T q = true ∨ q = v)
    (h2 : Link F col T1 T2 (v.1 - 1, v.2)) (h3 : Link F col T2 T3 (v.1 + 1, v.2))
    (h4 : Link F col T3 T4 (v.1, v.2 - 1)) (h5 : Link F col T4 T5 (v.1, v.2 + 1)) :
    let A := fun (T' : Pt → Bool) (w : Pt) =>
      F w = .empty ∨ ∃ m e, Path (mask F T') col w m ∧ e ∈ nbrs m ∧ F e = .empty
    (A T1 (v.1 - 1, v.2) ∨ A T2 (v.1 + 1, v.2) ∨ A T3 (v.1, v.2 - 1) ∨ A T4 (v.1, v.2 + 1)) ↔
      ∃ m e, Path (mask F T) col v m ∧ e ∈ nbrs m ∧ F e = .empty := by
  intro A
  have m1 : ∀ q, T q = true → T1 q = true := fun q h => (h1 q).2 (.inl h)
  have m2 : ∀ q, T1 q = true → T2 q = true := fun q h => (h2 q).2 (.inl h)
  have m3 : ∀ q, T2 q = true → T3 q = true := fun q h => (h3 q).2 (.inl h)
  have m4 : ∀ q, T3 q = true → T4 q = true := fun q h => (h4 q).2 (.inl h)
  obtain ⟨x, y⟩ := v
  have hw : ∀ {w}, w = (x - 1, y) ∨ w = (x + 1, y) ∨ w = (x, y - 1) ∨ w = (x, y + 1) → w ∈ nbrs (x, y) := by
    intro w h; simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false]; exact h
  have side : ∀ {T' : Pt → Bool} {w : Pt}, (∀ z, T z = true → T' z = true) → w ∈ nbrs (x, y) → A T' w →
      ∃ m e, Path (mask F T) col (x, y) m ∧ e ∈ nbrs m ∧ F e = .empty := by
    intro T' w hsub hwn h
    rcases h with h | ⟨m, e, hp, hen, hee⟩
    · exact ⟨(x, y), w, .here hv, hwn, h⟩
    · exact ⟨m, e, reach_back hcol hv hsub hwn hp, hen, hee⟩
  constructor
  · rintro (h | h | h | h)
    · exact side m1 (hw (.inl rfl)) h
    · exact side (fun z hz => m2 z (m1 z hz)) (hw (.inr (.inl rfl))) h
    · exact side (fun z hz => m3 z (m2 z (m1 z hz))) (hw (.inr (.inr (.inl rfl)))) h
    · exact side (fun z hz => m4 z (m3 z (m2 z (m1 z hz)))) (hw (.inr (.inr (.inr rfl)))) h
  · rintro ⟨m, e, hp, hen, hee⟩
    have hm5 := (chain hcol hv h1 h2 h3 h4 h5 m).2 (.inr hp)
    have hTm : T m = false := ((mask_eq hcol).1 hp.color).1
    rcases chain_src h1 h2 h3 h4 h5 hm5 with h | h | h | h | h | h
    · simp [hTm] at h
    · subst h
      simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at hen
      rcases hen with e' | e' | e' | e' <;> subst e'
      · exact .inl (.inl hee)
      · exact .inr (.inl (.inl hee))
      · exact .inr (.inr (.inl (.inl hee)))
      · exact .inr (.inr (.inr (.inl hee)))
    · exact .inl (.inr ⟨m, e, h, hen, hee⟩)
    · exact .inr (.inl (.inr ⟨m, e, h, hen, hee⟩))
    · exact .inr (.inr (.inl (.inr ⟨m, e, h, hen, hee⟩)))
    · exact .inr (.inr (.inr (.inr ⟨m, e, h, hen, hee⟩)))

/-- A group that only grows by what is newly marked, twice. -/
theorem grow_trans {G G' G'' : List Pt} {M M' M'' : Pt → Bool} (hM : ∀ q, M q = true → M' q = true)
    (hM' : ∀ q, M' q = true → M'' q = true) (_hG : ∀ q ∈ G, M q = true)
    (h1 : ∀ q, q ∈ G' ↔ q ∈ G ∨ (M' q = true ∧ M q = false))
    (h2 : ∀ q, q ∈ G'' ↔ q ∈ G' ∨ (M'' q = true ∧ M' q = false)) :
    ∀ q, q ∈ G'' ↔ q ∈ G ∨ (M'' q = true ∧ M q = false) := by
  intro q; rw [h2, h1]
  constructor
  · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact .inl h
    · exact .inr ⟨hM' q h, h'⟩
    · exact .inr ⟨h, by cases e : M q <;> simp_all [hM q]⟩
  · rintro (h | ⟨h, h'⟩)
    · exact .inl (.inl h)
    · cases e : M' q
      · exact .inr ⟨h, rfl⟩
      · exact .inl (.inr ⟨rfl, h'⟩)

theorem visit_empty {b : Board k} {col : Cell k} {fuel x y : Nat} {s : Search} (h : get b x y = .empty) :
    visit b col (fuel + 1) x y s = { s with liberty := true } := by
  simp [visit, h]

theorem visit_stop {b : Board k} {col : Cell k} {fuel x y : Nat} {s : Search} (h : get b x y ≠ .empty)
    (h' : (get b x y != col || seen s.scratch x y) = true) : visit b col (fuel + 1) x y s = s := by
  have : (get b x y == .empty) = false := by simpa using h
  simp only [visit, this, h']; rfl

theorem visit_go {b : Board k} {col : Cell k} {fuel x y : Nat} {s : Search} (h : get b x y ≠ .empty)
    (h' : (get b x y != col || seen s.scratch x y) = false) : visit b col (fuel + 1) x y s =
      visit b col fuel x (y + 1) (visit b col fuel x (y - 1) (visit b col fuel (x + 1) y
        (visit b col fuel (x - 1) y { s with scratch := see s.scratch x y, group := (x, y) :: s.group }))) := by
  have : (get b x y == .empty) = false := by simpa using h
  simp only [visit, this, h']; rfl

/-- What one visit does, given more fuel than unmarked stones of its colour: it marks exactly the
region of `(x, y)`, adds to the group exactly what it marks, and finds a liberty exactly when the
point is empty or its region touches an empty point. -/
theorem visit_spec (b : Board k) (col : Cell k) (hF : Framed n (cells b)) (hb : col ≠ .border)
    (he : col ≠ .empty) : ∀ (fuel x y : Nat) (s : Search), Shaped n s.scratch →
    (∀ q ∈ s.group, marks s.scratch q = true) → s.group.Nodup →
    unmarked n (cells b) col (marks s.scratch) < fuel →
    Shaped n (visit b col fuel x y s).scratch ∧
    Link (cells b) col (marks s.scratch) (marks (visit b col fuel x y s).scratch) (x, y) ∧
    (∀ q, q ∈ (visit b col fuel x y s).group ↔ q ∈ s.group ∨
      (marks (visit b col fuel x y s).scratch q = true ∧ marks s.scratch q = false)) ∧
    (visit b col fuel x y s).group.Nodup ∧
    ((visit b col fuel x y s).liberty = true ↔ s.liberty = true ∨ cells b (x, y) = .empty ∨
      ∃ m e, Path (mask (cells b) (marks s.scratch)) col (x, y) m ∧ e ∈ nbrs m ∧ cells b e = .empty)
  | 0, _, _, _, _, _, _, hU => absurd hU (Nat.not_lt_zero _)
  | fuel + 1, x, y, s, hs, hg, hn, hU => by
    have nopath : mask (cells b) (marks s.scratch) (x, y) ≠ col →
        ∀ q, ¬ Path (mask (cells b) (marks s.scratch)) col (x, y) q := fun h q hp => h hp.start
    have hcxy : cells b (x, y) = get b x y := rfl
    have keep : ∀ (lib : Bool), mask (cells b) (marks s.scratch) (x, y) ≠ col →
        (lib = true ↔ s.liberty = true ∨ cells b (x, y) = .empty) →
        Shaped n s.scratch ∧ Link (cells b) col (marks s.scratch) (marks s.scratch) (x, y) ∧
        (∀ q, q ∈ s.group ↔ q ∈ s.group ∨ (marks s.scratch q = true ∧ marks s.scratch q = false)) ∧
        s.group.Nodup ∧ (lib = true ↔ s.liberty = true ∨ cells b (x, y) = .empty ∨
          ∃ m e, Path (mask (cells b) (marks s.scratch)) col (x, y) m ∧ e ∈ nbrs m ∧ cells b e = .empty) := by
      intro lib hm hl
      refine ⟨hs, fun q => ⟨.inl, fun h => h.elim id fun h => absurd h (nopath hm q)⟩,
        fun q => ⟨.inl, fun h => h.elim id fun h => by simp [h.1] at h⟩, hn, ?_⟩
      rw [hl]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inl h)
      · rintro (h | h | ⟨m, -, hp, -⟩)
        · exact .inl h
        · exact .inr h
        · exact absurd hp (nopath hm m)
    by_cases hE : get b x y = .empty
    · rw [visit_empty hE]
      exact keep true (fun h => by rw [mask_eq hb, hcxy, hE] at h; exact he h.2.symm) (by simp [hcxy, hE])
    · cases hS : (get b x y != col || seen s.scratch x y)
      · rw [visit_go hE hS]
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hS
        obtain ⟨hcol, hseen⟩ := hS
        have hcol : cells b (x, y) = col := hcol
        have hseen : marks s.scratch (x, y) = false := hseen
        have hv : mask (cells b) (marks s.scratch) (x, y) = col := (mask_eq hb).2 ⟨hseen, hcol⟩
        have hin : Inside n (x, y) := hF _ (by rw [hcol]; exact hb)
        have hx : x < n + 2 := by have := hin; simp [Inside] at this; omega
        have hy : y < n + 2 := by have := hin; simp [Inside] at this; omega
        -- the stone marked and joined to the group
        let s1 : Search := { s with scratch := see s.scratch x y, group := (x, y) :: s.group }
        have hs1 : Shaped n s1.scratch := shaped_mod2 hs
        have hm1 : ∀ q, marks s1.scratch q = true ↔ marks s.scratch q = true ∨ q = (x, y) :=
          marks_see hs hx hy
        have hg1 : ∀ q ∈ s1.group, marks s1.scratch q = true := by
          intro q hq
          rcases List.mem_cons.1 hq with e | e
          · exact (hm1 q).2 (.inr e)
          · exact (hm1 q).2 (.inl (hg q e))
        have hn1 : s1.group.Nodup := List.nodup_cons.2 ⟨fun h => by simp [hg _ h] at hseen, hn⟩
        have hU1 : unmarked n (cells b) col (marks s1.scratch) < fuel := by
          have := unmarked_mark hin hcol hseen hm1; omega
        have hG1 : ∀ q, q ∈ s1.group ↔ q ∈ s.group ∨ (marks s1.scratch q = true ∧ marks s.scratch q = false) := by
          intro q; simp only [s1, List.mem_cons]
          constructor
          · rintro (e | e)
            · subst e; exact .inr ⟨(hm1 _).2 (.inr rfl), hseen⟩
            · exact .inl e
          · rintro (e | ⟨e, e'⟩)
            · exact .inr e
            · rcases (hm1 q).1 e with e | e
              · simp [e] at e'
              · exact .inl e
        -- the four searches
        have step : ∀ (x' y' : Nat) (t : Search), Shaped n t.scratch → (∀ q ∈ t.group, marks t.scratch q = true) →
            t.group.Nodup → unmarked n (cells b) col (marks t.scratch) < fuel →
            (∀ q ∈ (visit b col fuel x' y' t).group, marks (visit b col fuel x' y' t).scratch q = true) ∧
            unmarked n (cells b) col (marks (visit b col fuel x' y' t).scratch) < fuel := by
          intro x' y' t hst hgt hnt hUt
          obtain ⟨-, hl, hG, -, -⟩ := visit_spec b col hF hb he fuel x' y' t hst hgt hnt hUt
          refine ⟨fun q hq => ?_, Nat.lt_of_le_of_lt (unmarked_mono fun q h => (hl q).2 (.inl h)) hUt⟩
          rcases (hG q).1 hq with h | h
          · exact (hl q).2 (.inl (hgt q h))
          · exact h.1
        let s2 := visit b col fuel (x - 1) y s1
        obtain ⟨hs2, hl2, hG2, hn2, hlib2⟩ := visit_spec b col hF hb he fuel (x - 1) y s1 hs1 hg1 hn1 hU1
        obtain ⟨hg2, hU2⟩ := step (x - 1) y s1 hs1 hg1 hn1 hU1
        let s3 := visit b col fuel (x + 1) y s2
        obtain ⟨hs3, hl3, hG3, hn3, hlib3⟩ := visit_spec b col hF hb he fuel (x + 1) y s2 hs2 hg2 hn2 hU2
        obtain ⟨hg3, hU3⟩ := step (x + 1) y s2 hs2 hg2 hn2 hU2
        let s4 := visit b col fuel x (y - 1) s3
        obtain ⟨hs4, hl4, hG4, hn4, hlib4⟩ := visit_spec b col hF hb he fuel x (y - 1) s3 hs3 hg3 hn3 hU3
        obtain ⟨hg4, hU4⟩ := step x (y - 1) s3 hs3 hg3 hn3 hU3
        obtain ⟨hs5, hl5, hG5, hn5, hlib5⟩ := visit_spec b col hF hb he fuel x (y + 1) s4 hs4 hg4 hn4 hU4
        have mono : ∀ {T T' : Pt → Bool} {w : Pt}, Link (cells b) col T T' w → ∀ q, T q = true → T' q = true :=
          fun h q hq => (h q).2 (.inl hq)
        refine ⟨hs5, chain hb hv hm1 hl2 hl3 hl4 hl5, ?_, hn5, ?_⟩
        · have g2 := grow_trans (fun q h => (hm1 q).2 (.inl h)) (mono hl2) hg hG1 hG2
          have g3 := grow_trans (fun q h => mono hl2 q ((hm1 q).2 (.inl h))) (mono hl3) hg g2 hG3
          have g4 := grow_trans (fun q h => mono hl3 q (mono hl2 q ((hm1 q).2 (.inl h)))) (mono hl4) hg g3 hG4
          exact grow_trans (fun q h => mono hl4 q (mono hl3 q (mono hl2 q ((hm1 q).2 (.inl h))))) (mono hl5) hg g4 hG5
        · have hlib := chain_lib hb hv hm1 hl2 hl3 hl4 hl5
          simp only at hlib
          rw [hlib5, hlib4, hlib3, hlib2, ← hlib]
          have hne : cells b (x, y) ≠ .empty := hE
          constructor
          · rintro ((((h | h) | h) | h) | h)
            · exact .inl h
            · exact .inr (.inr (.inl h))
            · exact .inr (.inr (.inr (.inl h)))
            · exact .inr (.inr (.inr (.inr (.inl h))))
            · exact .inr (.inr (.inr (.inr (.inr h))))
          · rintro (h | h | h | h | h | h)
            · exact .inl (.inl (.inl (.inl h)))
            · exact absurd h hne
            · exact .inl (.inl (.inl (.inr h)))
            · exact .inl (.inl (.inr h))
            · exact .inl (.inr h)
            · exact .inr h
      · rw [visit_stop hE hS]
        refine keep s.liberty (fun h => ?_) (by simp [hcxy, hE])
        rw [mask_eq hb] at h
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hS
        rcases hS with hS | hS
        · exact hS (hcxy ▸ h.2)
        · have : marks s.scratch (x, y) = true := hS
          simp [this] at h

/-! ## A search from an unmarked stone, when the marks are whole groups -/

/-- Marks that are whole groups of stones: a marked point holds a stone, and what it reaches
through its colour is marked. -/
def WholeGroups (F : Pt → Cell k) (M : Pt → Bool) : Prop :=
  ∀ q, M q = true → (F q ≠ .border ∧ F q ≠ .empty) ∧ ∀ r, Path F (F q) q r → M r = true

/-- From an unmarked stone, when the marks are whole groups, the marks are never in the way. -/
theorem mask_whole {F : Pt → Cell k} {M : Pt → Bool} {col : Cell k} (hF : Framed n F) (hcol : col ≠ .border)
    (hM : WholeGroups F M) {v q : Pt} (hv : M v = false) :
    Path (mask F M) col v q ↔ Path F col v q := by
  constructor
  · intro h; exact h.transfer fun z hz => ((mask_eq hcol).1 hz.color).2
  · intro h
    refine h.transfer fun z hz => (mask_eq hcol).2 ⟨?_, hz.color⟩
    cases e : M z
    · rfl
    · have := (hM z e).2 v (by rw [hz.color]; exact hz.symm hF hcol)
      simp [this] at hv

theorem marks_fresh (q : Pt) : marks (fresh n) q = false := by
  obtain ⟨x, y⟩ := q
  show ((Array.replicate (n + 2) (Array.replicate (n + 2) false)).getD y #[]).getD x false = false
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp [Array.getElem?_replicate]; split <;> simp

theorem shaped_fresh : Shaped n (fresh n) := by
  refine ⟨by simp [fresh], fun i h => ?_⟩; simp [fresh]

theorem unmarked_lt (F : Pt → Cell k) (col : Cell k) (M : Pt → Bool) : unmarked n F col M < n * n + 1 := by
  have := List.countP_le_length (p := fun q => F q == col && !M q) (l := pts n)
  rw [length_pts] at this; unfold unmarked; omega

/-- A search from an unmarked stone, when the marks are whole groups: it marks the stone's group
as well, lists exactly that group, and finds a liberty exactly when the group has one. -/
theorem search_spec {b : Board k} {scratch : Scratch} {x y : Nat} (hF : Framed n (cells b))
    (hs : Shaped n scratch) (hM : WholeGroups (cells b) (marks scratch)) (hv : marks scratch (x, y) = false)
    (hst : cells b (x, y) ≠ .border ∧ cells b (x, y) ≠ .empty) :
    Shaped n (search n b scratch x y).scratch ∧
    (∀ q, marks (search n b scratch x y).scratch q = true ↔ marks scratch q = true ∨ q ∈ group n (cells b) (x, y)) ∧
    (∀ q, q ∈ (search n b scratch x y).group ↔ q ∈ group n (cells b) (x, y)) ∧ (search n b scratch x y).group.Nodup ∧
    ((search n b scratch x y).liberty = free (cells b) (group n (cells b) (x, y))) := by
  have hr : search n b scratch x y =
      visit b (cells b (x, y)) (n * n + 1) x y { scratch, group := [], liberty := false } := rfl
  rw [hr]
  have hcol := hst.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := visit_spec b (cells b (x, y)) hF hst.1 hst.2 (n * n + 1) x y
    { scratch, group := [], liberty := false } hs (by simp) (by simp) (unmarked_lt _ _ _)
  have hreg : ∀ q, Path (mask (cells b) (marks scratch)) (cells b (x, y)) (x, y) q ↔ q ∈ group n (cells b) (x, y) :=
    fun q => (mask_whole hF hcol hM hv).trans (mem_group hF hcol).symm
  refine ⟨h1, fun q => (h2 q).trans (by rw [hreg]), fun q => ?_, h4, ?_⟩
  · rw [h3 q]; simp only [List.not_mem_nil, false_or]
    constructor
    · intro h; exact (hreg q).1 (((h2 q).1 h.1).resolve_left (by simp [h.2]))
    · intro h
      have hq := (hreg q).2 h
      refine ⟨(h2 q).2 (.inr hq), ?_⟩
      cases e : marks scratch q
      · rfl
      · have hq' := (mem_group hF hcol).1 h
        have := (hM q e).2 (x, y) (by rw [hq'.color]; exact hq'.symm hF hcol); simp [this] at hv
  · apply Bool.eq_iff_iff.2
    rw [h5, free_group_iff hF hcol]
    simp only [Bool.false_eq_true, false_or, Lib]
    constructor
    · rintro (h | ⟨m, e, hp, hen, hee⟩)
      · exact absurd h hst.2
      · exact ⟨m, e, (mask_whole hF hcol hM hv).1 hp, hen, hee⟩
    · rintro ⟨m, e, hp, hen, hee⟩
      exact .inr ⟨m, e, (mask_whole hF hcol hM hv).2 hp, hen, hee⟩

/-! ## Marking the dead -/

/-- Two stones joined through their colour have one group, with or without a liberty. -/
theorem same_group {F : Pt → Cell k} (hF : Framed n F) {r w : Pt} (hr : F r ≠ .border)
    (h : Path F (F r) r w) :
    (∀ q, q ∈ group n F w ↔ q ∈ group n F r) ∧ free F (group n F w) = free F (group n F r) := by
  have hw : F w = F r := h.color
  have hw' : F w ≠ .border := hw ▸ hr
  have e : ∀ q, q ∈ group n F w ↔ q ∈ group n F r := by
    intro q; rw [mem_group hF hw', mem_group hF hr, hw]
    exact ⟨fun h' => h.trans h', fun h' => (h.symm hF hr).trans h'⟩
  refine ⟨e, Bool.eq_iff_iff.2 ?_⟩
  rw [free_group_iff hF hw', free_group_iff hF hr]
  simp only [Lib, hw]
  constructor
  · rintro ⟨m, e', hp, hen, hee⟩; exact ⟨m, e', h.trans hp, hen, hee⟩
  · rintro ⟨m, e', hp, hen, hee⟩; exact ⟨m, e', (h.symm hF hr).trans hp, hen, hee⟩

/-- What marking has found after the neighbours `Ns`: the marks are the groups of the other
players' stones among them, the dead those of them with no liberty, each listed once, and each
player's losses grown by their dead. -/
structure MarkInv (F : Pt → Cell k) (me : Fin k) (losses0 : Array Nat) (Ns : List Pt) (j : Marks k) : Prop where
  shaped : Shaped n j.scratch
  marks_iff : ∀ q, marks j.scratch q = true ↔ ∃ r ∈ Ns, isOther me F r = true ∧ q ∈ group n F r
  dead_iff : ∀ q, q ∈ j.dead ↔
    ∃ r ∈ Ns, isOther me F r = true ∧ free F (group n F r) = false ∧ q ∈ group n F r
  nodup : j.dead.Nodup
  size : j.losses.size = losses0.size
  losses : ∀ c : Fin k, j.losses.getD c.val 0 = losses0.getD c.val 0 + (j.dead.filter (F · == .stone c)).length

theorem MarkInv.whole {F : Pt → Cell k} {me : Fin k} {losses0 : Array Nat} {Ns : List Pt} {j : Marks k}
    (hF : Framed n F) (h : MarkInv (n := n) F me losses0 Ns j) : WholeGroups F (marks j.scratch) := by
  intro q hq
  obtain ⟨r, hrN, ho, hg⟩ := (h.marks_iff q).1 hq
  obtain ⟨c, hc, -⟩ := isOther_iff.1 ho
  have hp := (mem_group hF (by simp [hc])).1 hg
  refine ⟨by rw [hp.color, hc]; simp, fun r' hr' => (h.marks_iff r').2 ⟨r, hrN, ho, ?_⟩⟩
  exact (mem_group hF (by simp [hc])).2 (hp.trans (by rw [← hp.color]; exact hr'))

theorem markInv_nil (F : Pt → Cell k) (me : Fin k) (losses0 : Array Nat) :
    MarkInv (n := n) F me losses0 [] { scratch := fresh n, dead := [], losses := losses0 } :=
  ⟨shaped_fresh, fun q => by simp [marks_fresh], fun q => by simp, by simp, rfl, fun c => by simp⟩

theorem markInv_step {b : Board k} {me : Fin k} {losses0 : Array Nat} {Ns : List Pt} {j : Marks k}
    (hk : losses0.size = k) (hF : Framed n (cells b)) (h : MarkInv (n := n) (cells b) me losses0 Ns j) (w : Pt) :
    MarkInv (n := n) (cells b) me losses0 (Ns ++ [w]) (markDead n b me j w.1 w.2) := by
  have hw : cells b w = get b w.1 w.2 := rfl
  -- a neighbour that adds nothing
  have same : (isOther me (cells b) w = true → ∃ r ∈ Ns, isOther me (cells b) r = true ∧
      (∀ q, q ∈ group n (cells b) w ↔ q ∈ group n (cells b) r) ∧
      free (cells b) (group n (cells b) w) = free (cells b) (group n (cells b) r)) →
      MarkInv (n := n) (cells b) me losses0 (Ns ++ [w]) j := by
    intro hsame
    refine ⟨h.shaped, fun q => ?_, fun q => ?_, h.nodup, h.size, h.losses⟩
    · rw [h.marks_iff]
      constructor
      · rintro ⟨r, hr, ho, hg⟩; exact ⟨r, by simp [hr], ho, hg⟩
      · rintro ⟨r, hr, ho, hg⟩
        rcases List.mem_append.1 hr with hr | hr
        · exact ⟨r, hr, ho, hg⟩
        · simp at hr; subst hr
          obtain ⟨r', hr', ho', he, -⟩ := hsame ho
          exact ⟨r', hr', ho', (he q).1 hg⟩
    · rw [h.dead_iff]
      constructor
      · rintro ⟨r, hr, ho, hfr, hg⟩; exact ⟨r, by simp [hr], ho, hfr, hg⟩
      · rintro ⟨r, hr, ho, hfr, hg⟩
        rcases List.mem_append.1 hr with hr | hr
        · exact ⟨r, hr, ho, hfr, hg⟩
        · simp at hr; subst hr
          obtain ⟨r', hr', ho', he, hfe⟩ := hsame ho
          exact ⟨r', hr', ho', hfe ▸ hfr, (he q).1 hg⟩
  unfold markDead
  split
  · next c hc =>
    have hcw : cells b w = .stone c := hc
    split
    · next hS =>
      refine same fun ho => ?_
      obtain ⟨c', hc', hne⟩ := isOther_iff.1 ho
      rw [hcw] at hc'; cases hc'
      simp only [Bool.or_eq_true, beq_iff_eq] at hS
      rcases hS with hS | hS
      · exact absurd hS hne
      · obtain ⟨r, hr, ho', hg⟩ := (h.marks_iff w).1 hS
        obtain ⟨cr, hcr, -⟩ := isOther_iff.1 ho'
        have hp := (mem_group hF (by simp [hcr])).1 hg
        obtain ⟨he, hfe⟩ := same_group hF (by simp [hcr]) hp
        exact ⟨r, hr, ho', he, hfe⟩
    · next hS =>
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hS
      obtain ⟨hne, hseen⟩ := hS
      have hseen : marks j.scratch w = false := hseen
      have ho : isOther me (cells b) w = true := isOther_iff.2 ⟨c, hcw, hne⟩
      have hst : cells b w ≠ .border ∧ cells b w ≠ .empty := by simp [hcw]
      obtain ⟨hs1, hm1, hg1, hn1, hl1⟩ := search_spec (x := w.1) (y := w.2) hF h.shaped (h.whole hF) hseen hst
      have marks' : ∀ q, marks (search n b j.scratch w.1 w.2).scratch q = true ↔
          ∃ r ∈ Ns ++ [w], isOther me (cells b) r = true ∧ q ∈ group n (cells b) r := by
        intro q; rw [hm1, h.marks_iff]
        constructor
        · rintro (⟨r, hr, ho', hg⟩ | hg)
          · exact ⟨r, by simp [hr], ho', hg⟩
          · exact ⟨w, by simp, ho, hg⟩
        · rintro ⟨r, hr, ho', hg⟩
          rcases List.mem_append.1 hr with hr | hr
          · exact .inl ⟨r, hr, ho', hg⟩
          · simp at hr; subst hr; exact .inr hg
      dsimp only
      split
      · next hlib =>
        refine ⟨hs1, marks', fun q => ?_, h.nodup, h.size, h.losses⟩
        rw [h.dead_iff]
        constructor
        · rintro ⟨r, hr, ho', hfr, hg⟩; exact ⟨r, by simp [hr], ho', hfr, hg⟩
        · rintro ⟨r, hr, ho', hfr, hg⟩
          rcases List.mem_append.1 hr with hr | hr
          · exact ⟨r, hr, ho', hfr, hg⟩
          · simp at hr; subst hr; rw [← hl1, hlib] at hfr; simp at hfr
      · next hlib =>
        have hlib : free (cells b) (group n (cells b) w) = false := by rw [← hl1]; simpa using hlib
        -- every stone of the group holds player c's colour
        have hcol : ∀ q ∈ (search n b j.scratch w.1 w.2).group, cells b q = .stone c := by
          intro q hq; have := ((mem_group hF hst.1).1 ((hg1 q).1 hq)).color; rwa [hcw] at this
        refine ⟨hs1, marks', fun q => ?_, ?_, by simp [h.size], fun c' => ?_⟩
        · simp only [List.mem_append]; rw [hg1, h.dead_iff]
          constructor
          · rintro (hg | ⟨r, hr, ho', hfr, hg⟩)
            · exact ⟨w, by simp, ho, hlib, hg⟩
            · exact ⟨r, by simp [hr], ho', hfr, hg⟩
          · rintro ⟨r, hr, ho', hfr, hg⟩
            rcases hr with hr | hr
            · exact .inr ⟨r, hr, ho', hfr, hg⟩
            · simp at hr; subst hr; exact .inl hg
        · refine List.nodup_append.2 ⟨hn1, h.nodup, fun a ha d hd e => ?_⟩
          subst e
          -- a dead point is marked, so its group is marked, and w with it
          obtain ⟨r, hr, ho', -, hg⟩ := (h.dead_iff a).1 hd
          have hm : marks j.scratch a = true := (h.marks_iff a).2 ⟨r, hr, ho', hg⟩
          have hp := (mem_group hF hst.1).1 ((hg1 a).1 ha)
          have := ((h.whole hF) a hm).2 w (by rw [hp.color]; exact hp.symm hF hst.1)
          simp [this] at hseen
        · rw [List.filter_append, List.length_append]
          have hl := h.losses c'
          have hfilt : ((search n b j.scratch w.1 w.2).group.filter (cells b · == .stone c')).length =
              if c' = c then (search n b j.scratch w.1 w.2).group.length else 0 := by
            split
            · next e => subst e; rw [List.filter_eq_self.2]; intro q hq; simp [hcol q hq]
            · next e =>
              rw [List.filter_eq_nil_iff.2]
              · rfl
              · intro q hq; simp only [hcol q hq, beq_iff_eq, Cell.stone.injEq]; exact fun h => e h.symm
          rw [hfilt]
          have hsz : c'.val < j.losses.size := by rw [h.size, hk]; exact c'.isLt
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hsz] at hl ⊢
          by_cases e : c' = c
          · subst e; simp at hl ⊢; omega
          · have : c.val ≠ c'.val := fun h => e (Fin.ext h).symm
            simp [this, e] at hl ⊢; omega
  · next hnot =>
    refine same fun ho => ?_
    obtain ⟨c', hc', -⟩ := isOther_iff.1 ho
    exact absurd hc' (hnot c')

/-! ## The engine's boards -/

theorem cells_put {B : Board k} {u v : Nat} {c : Cell k} (hs : Shaped n B) (hu : u < n + 2) (hv : v < n + 2) :
    cells (put B u v c) = except (cells B) (u, v) c := by
  funext q; obtain ⟨a, d⟩ := q
  show at2 (mod2 B u v c) .border a d = _
  rw [at2_mod2 hs hu hv]
  simp only [except, Excepting.exceptAt, Prod.mk.injEq]; rfl

theorem shaped_put {B : Board k} {u v : Nat} {c : Cell k} (hs : Shaped n B) : Shaped n (put B u v c) :=
  shaped_mod2 hs

theorem clear_spec {L : List Pt} : ∀ {B : Board k}, Shaped n B → (∀ q ∈ L, Inside n q) →
    Shaped n (clear B L) ∧ cells (clear B L) = without (cells B) L := by
  induction L with
  | nil => intro B hs _; exact ⟨hs, by funext q; simp [clear, without_apply]⟩
  | cons a L ih =>
    intro B hs hin
    have ha := hin a (by simp)
    have hu : a.1 < n + 2 := by have := ha; simp [Inside] at this; omega
    have hv : a.2 < n + 2 := by have := ha; simp [Inside] at this; omega
    obtain ⟨h1, h2⟩ := ih (B := put B a.1 a.2 .empty) (shaped_put hs) (fun q hq => hin q (by simp [hq]))
    refine ⟨h1, ?_⟩
    have : clear B (a :: L) = clear (put B a.1 a.2 .empty) L := rfl
    rw [this, h2, cells_put hs hu hv]
    funext q; simp only [without_apply, except, Excepting.exceptAt, List.mem_cons]
    by_cases h : q ∈ L <;> by_cases h' : q = a <;> simp [h, h']

theorem shaped_tabulate (f : Pt → Cell k) : Shaped n (tabulate n f) :=
  ⟨by simp [tabulate], fun i h => by simp [tabulate]⟩

/-- A board of the right shape whose border holds only border is the board it tabulates. -/
theorem board_ext {B : Board k} (hs : Shaped n B) (hf : Framed n (cells B)) : B = tabulate n (cells B) := by
  apply Array.ext
  · simp [tabulate, hs.1]
  · intro i h1 h2
    apply Array.ext
    · simp [tabulate, hs.2 i h1]
    · intro j h3 h4
      have hi : i < n + 2 := hs.1 ▸ h1
      have hj : j < n + 2 := hs.2 i h1 ▸ h3
      simp only [tabulate, Array.getElem_ofFn]
      have hget : cells B (j, i) = B[i][j] := by
        show (B.getD i #[]).getD j .border = _
        simp [Array.getD, h1, h3]
      split
      · next hin => exact hget.symm
      · next hin =>
        rw [← hget]
        exact Classical.byContradiction fun hne => hin (by have := hf (j, i) (Ne.symm hne |>.symm); simpa [Inside] using this)

/-! ## The engine is the rules -/

/-- Two lists without repeats and with the same members agree on every count. -/
theorem filter_length_eq {l l' : List Pt} (hn : l.Nodup) (hn' : l'.Nodup) (h : ∀ q, q ∈ l ↔ q ∈ l')
    (P : Pt → Bool) : (l.filter P).length = (l'.filter P).length :=
  (((List.perm_ext_iff_of_nodup hn hn').2 h).filter P).length_eq

theorem length_eq_of_mem {l l' : List Pt} (hn : l.Nodup) (hn' : l'.Nodup) (h : ∀ q, q ∈ l ↔ q ∈ l') :
    l.length = l'.length := ((List.perm_ext_iff_of_nodup hn hn').2 h).length_eq

theorem without_congr {F : Pt → Cell k} {l l' : List Pt} (h : ∀ q, q ∈ l ↔ q ∈ l') :
    without F l = without F l' := by
  funext q; simp only [without_apply, h q]

/-- The engine's placement is the rules' move: the same board, losses, turn and passes, on every
well-formed position and legal placement of every board size and number of players. -/
theorem place_eq_play {s : State n k} (hw : WellFormed s) (x y : Fin n) (hl : legal s (.place x y)) :
    place s (x.val + 1) (y.val + 1) = play s (.place x y) := by
  have hp : Inside n (x.val + 1, y.val + 1) := by simp [Inside]; omega
  have hX : x.val + 1 < n + 2 := by omega
  have hY : y.val + 1 < n + 2 := by omega
  have he : cells s.board (x.val + 1, y.val + 1) = .empty := hl
  have hs0 : Shaped n s.board := by rw [hw.board]; exact shaped_tabulate _
  have hk : s.losses.size = k := hw.losses
  have hc1 : cells (put s.board (x.val + 1) (y.val + 1) .next) = placed (cells s.board) (x.val + 1, y.val + 1) := by
    rw [cells_put hs0 hX hY]; rfl
  have hF1 : Framed n (cells (put s.board (x.val + 1) (y.val + 1) .next)) := hc1 ▸ framed_placed hw.framed hp
  have hinv : MarkInv (n := n) (cells (put s.board (x.val + 1) (y.val + 1) .next)) s.toMove s.losses
      ([] ++ [(x.val + 1 - 1, y.val + 1)] ++ [(x.val + 1 + 1, y.val + 1)] ++ [(x.val + 1, y.val + 1 - 1)] ++
        [(x.val + 1, y.val + 1 + 1)])
      (markDead n (put s.board (x.val + 1) (y.val + 1) .next) s.toMove
        (markDead n (put s.board (x.val + 1) (y.val + 1) .next) s.toMove
          (markDead n (put s.board (x.val + 1) (y.val + 1) .next) s.toMove
            (markDead n (put s.board (x.val + 1) (y.val + 1) .next) s.toMove
              { scratch := fresh n, dead := [], losses := s.losses } (x.val + 1 - 1) (y.val + 1))
            (x.val + 1 + 1) (y.val + 1))
          (x.val + 1) (y.val + 1 - 1))
        (x.val + 1) (y.val + 1 + 1)) :=
    markInv_step hk hF1 (markInv_step hk hF1 (markInv_step hk hF1 (markInv_step hk hF1
      (markInv_nil _ s.toMove s.losses) _) _) _) _
  have hs1 : Shaped n (put s.board (x.val + 1) (y.val + 1) .next) := shaped_put hs0
  unfold place; dsimp only
  generalize put s.board (x.val + 1) (y.val + 1) .next = b1 at hc1 hF1 hinv hs1 ⊢
  generalize markDead n b1 s.toMove _ (x.val + 1) (y.val + 1 + 1) = j at hinv ⊢
  -- what marking found is the rules' dead
  have hD : ∀ q, q ∈ j.dead ↔ q ∈ deadOf n (cells s.board) s.toMove (x.val + 1, y.val + 1) := by
    intro q; rw [hinv.dead_iff, mem_deadOf, ← hc1]
    have : ∀ r, r ∈ [] ++ [(x.val + 1 - 1, y.val + 1)] ++ [(x.val + 1 + 1, y.val + 1)] ++
        [(x.val + 1, y.val + 1 - 1)] ++ [(x.val + 1, y.val + 1 + 1)] ↔ r ∈ nbrs (x.val + 1, y.val + 1) := by
      intro r; simp [nbrs]
    simp only [this]
  have hDin : ∀ q ∈ j.dead, Inside n q := fun q hq => by
    obtain ⟨_, _, _, hb, _⟩ := dead_stone hw.framed hp he ((hD q).1 hq)
    exact hw.framed q (by simp [hb])
  -- removing the dead and placing our stone gives the rules' board before step 5
  obtain ⟨hs2, hc2⟩ := clear_spec hs1 hDin
  have hs3 : Shaped n (put (clear b1 j.dead) (x.val + 1) (y.val + 1) (.stone s.toMove)) := shaped_put hs2
  have hc3 : cells (put (clear b1 j.dead) (x.val + 1) (y.val + 1) (.stone s.toMove)) =
      after3 n (cells s.board) s.toMove (x.val + 1, y.val + 1) := by
    rw [cells_put hs2 hX hY, hc2, hc1, without_congr hD]; rfl
  generalize put (clear b1 j.dead) (x.val + 1) (y.val + 1) (.stone s.toMove) = b3 at hs3 hc3 ⊢
  have hF3 : Framed n (cells b3) := hc3 ▸ framed_after3 hw.framed hp he
  have hBp : cells b3 (x.val + 1, y.val + 1) = .stone s.toMove := by
    rw [hc3, after3_apply hw.framed hp he]; simp
  obtain ⟨-, -, hog, hon, hol⟩ := search_spec (b := b3) (scratch := fresh n) (x := x.val + 1) (y := y.val + 1)
    hF3 shaped_fresh (fun q h => by simp [marks_fresh] at h) (marks_fresh _) (by simp [hBp])
  rw [hc3] at hog hol
  -- what step 5 decides is the rules' suicide
  have hDnil : (deadOf n (cells s.board) s.toMove (x.val + 1, y.val + 1)).isEmpty = j.dead.isEmpty := by
    cases e : j.dead with
    | nil => simp only [List.isEmpty_nil]; apply List.isEmpty_iff.2; apply List.eq_nil_iff_forall_not_mem.2
             intro q hq; have := (hD q).2 hq; simp [e] at this
    | cons a l => simp only [List.isEmpty_cons]; apply Bool.eq_false_iff.2; intro h
                  have := (hD a).1 (by simp [e]); simp [List.isEmpty_iff.1 h] at this
  have hsui : suicide n (cells s.board) s.toMove (x.val + 1, y.val + 1) =
      (j.dead.isEmpty && !(search n b3 (fresh n) (x.val + 1) (y.val + 1)).liberty) := by
    rw [suicide, hDnil, hol]
  have hjl : ∀ c : Fin k, j.losses[c.val]'(by rw [hinv.size, hk]; exact c.isLt) =
      s.losses[c.val]'(by rw [hk]; exact c.isLt) + (j.dead.filter (cells b1 · == .stone c)).length := by
    intro c; have := hinv.losses c
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show c.val < j.losses.size by rw [hinv.size, hk]; exact c.isLt),
      Array.getElem?_eq_getElem (show c.val < s.losses.size by rw [hk]; exact c.isLt), Option.getD_some] at this
    exact this
  have hdl : ∀ c : Fin k, (j.dead.filter (cells b1 · == .stone c)).length =
      ((deadOf n (cells s.board) s.toMove (x.val + 1, y.val + 1)).filter
        (placed (cells s.board) (x.val + 1, y.val + 1) · == .stone c)).length := by
    intro c; rw [hc1]; exact filter_length_eq hinv.nodup (nodup_eraseDups _) hD _
  have hown : (search n b3 (fresh n) (x.val + 1) (y.val + 1)).group.length =
      (group n (after3 n (cells s.board) s.toMove (x.val + 1, y.val + 1)) (x.val + 1, y.val + 1)).length :=
    length_eq_of_mem hon (group_nodup (framed_after3 hw.framed hp he) (by rw [← hc3, hBp]; simp)) hog
  have hR := rules_board n (cells s.board) s.toMove (x.val + 1, y.val + 1)
  have hRF := framed_rules (me := s.toMove) hw.framed hp he
  show _ = State.mk (tabulate n (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).1)
    (s.losses.mapIdx (fun i l => l + if h : i < k then (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).2 ⟨i, h⟩ else 0))
    (nextPlayer s.toMove) (Array.replicate k false)
  -- the losses agree index by index once the dead and our group are counted alike
  have hlosses : ∀ (L : Array Nat) (extra : Fin k → Nat) (hL : L.size = k),
      (∀ c : Fin k, L[c.val]'(by rw [hL]; exact c.isLt) = j.losses[c.val]'(by rw [hinv.size, hk]; exact c.isLt) + extra c) →
      (∀ c : Fin k, extra c = if suicide n (cells s.board) s.toMove (x.val + 1, y.val + 1) && c == s.toMove then
        (group n (after3 n (cells s.board) s.toMove (x.val + 1, y.val + 1)) (x.val + 1, y.val + 1)).length else 0) →
      L = s.losses.mapIdx (fun i l => l + if h : i < k then (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).2 ⟨i, h⟩ else 0) := by
    intro L extra hL hLc hex
    apply Array.ext
    · simp [hL, hk]
    · intro i h1 h2
      have hi : i < k := hL ▸ h1
      rw [Array.getElem_mapIdx, hLc ⟨i, hi⟩, hjl ⟨i, hi⟩, hex ⟨i, hi⟩, hdl ⟨i, hi⟩]
      simp only [hi, ↓reduceDIte, rules_losses]
      omega
  by_cases hE : j.dead.isEmpty = true
  · by_cases hL : (search n b3 (fresh n) (x.val + 1) (y.val + 1)).liberty = true
    · have hs : suicide n (cells s.board) s.toMove (x.val + 1, y.val + 1) = false := by simp [hsui, hL]
      simp only [hE, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, State.mk.injEq, and_true]
      have hcE : cells b3 = (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).1 := by rw [hR, hs, hc3]; rfl
      refine ⟨by rw [board_ext hs3 (hcE ▸ hRF), hcE], hlosses j.losses (fun _ => 0) (by rw [hinv.size, hk])
        (fun c => by simp) (fun c => by simp [hs])⟩
    · have hs : suicide n (cells s.board) s.toMove (x.val + 1, y.val + 1) = true := by simp [hsui, hE, hL]
      simp only [hE, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, State.mk.injEq, and_true]
      have hin : ∀ q ∈ (search n b3 (fresh n) (x.val + 1) (y.val + 1)).group, Inside n q := fun q hq => by
        have hq' := (hog q).1 hq
        rw [← hc3] at hq'
        have := ((mem_group hF3 (by simp [hBp])).1 hq').color
        exact hF3 q (by rw [this, hBp]; simp)
      obtain ⟨hs4, hc4⟩ := clear_spec hs3 hin
      have hcE : cells (clear b3 (search n b3 (fresh n) (x.val + 1) (y.val + 1)).group) =
          (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).1 := by
        rw [hR, hs, hc4, hc3, without_congr hog]; rfl
      refine ⟨by rw [board_ext hs4 (hcE ▸ hRF), hcE], hlosses _
        (fun c => if c = s.toMove then (search n b3 (fresh n) (x.val + 1) (y.val + 1)).group.length else 0)
        (by simp [hinv.size, hk]) (fun c => ?_) (fun c => ?_)⟩
      · simp only [Array.getElem_modify]
        by_cases e : c = s.toMove
        · subst e; simp
        · have : s.toMove.val ≠ c.val := fun h => e (Fin.ext h).symm
          simp [this, e]
      · by_cases e : c = s.toMove
        · subst e; simp [hs, hown]
        · simp [e]
  · have hs : suicide n (cells s.board) s.toMove (x.val + 1, y.val + 1) = false := by simp [hsui, hE]
    simp only [hE, Bool.not_false, ↓reduceIte, State.mk.injEq, and_true]
    have hcE : cells b3 = (rules n (cells s.board) s.toMove (x.val + 1, y.val + 1)).1 := by rw [hR, hs, hc3]; rfl
    refine ⟨by rw [board_ext hs3 (hcE ▸ hRF), hcE], hlosses j.losses (fun _ => 0) (by rw [hinv.size, hk])
      (fun c => by simp) (fun c => by simp [hs])⟩

/-! ## The laws of a move, for every board -/

/-- On a framed board, `valid` is `Alive`. -/
theorem valid_iff {b : Board k} (hf : Framed n (cells b)) : valid n b = true ↔ Alive (cells b) := by
  unfold valid Alive
  rw [List.all_eq_true]
  constructor
  · intro h q c hq
    have hin := mem_pts.2 (hf q (by simp [hq]))
    have := h q hin
    dsimp only at this
    simp only [cells] at hq
    rw [hq] at this
    exact (free_group_iff hf (by simp [cells, hq])).1 this
  · intro h q _
    split
    · next c hq => exact (free_group_iff hf (by simp [cells, hq])).2 (h q c hq)
    · rfl

theorem move_laws_hold : MoveLawsHold := by
  intro n k s x y hb hk hv hl
  have hw : WellFormed s := ⟨by rw [hb]; exact framed_tabulate _, hb, hk⟩
  have ha := (valid_iff hw.framed).1 hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := place_laws hw ha hl
  have hw' := play_wellFormed hw _ hl
  unfold lawsHold
  rw [place_eq_play hw x y hl]
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨(valid_iff hw'.framed).2 h1, fun q _ => ?_⟩, fun q _ => ?_⟩, fun q _ => ?_⟩, fun c _ => ?_⟩
  · by_cases hq : Inside n q
    · obtain ⟨a, b⟩ := q
      simp only [Inside] at hq
      simp only [points, List.contains_iff_mem, List.mem_flatMap, List.mem_map, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq]
      exact .inl ⟨b - 1, by omega, a - 1, by omega, by simp only [Prod.mk.injEq]; omega⟩
    · have := h2 q hq; simp only [cells] at this; simp [this]
  · by_cases e : q = (x.val + 1, y.val + 1)
    · simp [e]
    · rcases h3 q e with h | h <;> simp only [cells] at h <;> simp [h]
  · split
    · next c hq =>
      rcases h4 q c hq with h | ⟨e, e'⟩
      · simp only [cells] at h; simp [h]
      · simp [e, e']
    · rfl
  · have := h5 c
    simp only [count, cells] at this
    simp only [stones, beq_iff_eq]
    exact this

end GoServer.Board
