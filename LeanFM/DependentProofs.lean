import LeanFM.Generated.LeanFMMcpTypes

/-! Proofs for selfhost.session.dependent about LeanFM's own page bound: the checking constructor
session_types generated for LeanFMMcp builds a typed page only when its offset is within the count the
view was shown, and refuses every page past it. They hold for every count and every offset, which no
model exploring finitely many values could show. -/
namespace LeanFM.DependentProofs
open LeanFMMcpTypes

/-- A page `Page.within` accepts is the raw page, unchanged, and within the count. -/
theorem page_within_accepts (s : Shown) (raw : Page) (w : Page.Within s) :
    Page.within s raw = .ok w → w.val = raw ∧ raw.offset ≤ s.count := by
  unfold Page.within
  split
  · intro h; cases h; exact ⟨rfl, by assumption⟩
  · intro h; cases h

/-- A page past the count is refused: `Page.within` never builds one. -/
theorem page_within_refuses (s : Shown) (raw : Page) (past : s.count < raw.offset) :
    ∃ e, Page.within s raw = .error e := by
  unfold Page.within
  split
  · omega
  · exact ⟨_, rfl⟩

/-- Both, the requirement's evidence: what `Page.within` builds keeps its bound, and past the count it
builds nothing. -/
theorem page_bound (s : Shown) (raw : Page) :
    (∀ w, Page.within s raw = .ok w → w.val = raw ∧ raw.offset ≤ s.count) ∧
    (s.count < raw.offset → ∃ e, Page.within s raw = .error e) :=
  ⟨page_within_accepts s raw, page_within_refuses s raw⟩

end LeanFM.DependentProofs
