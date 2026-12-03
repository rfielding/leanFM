/-! # Independent threads compose (clause selfhost.session.threads-compose)

Threads that share no state run as the interleaving of their machines: each step of the whole is one
thread's step, the others staying where they are. Over that product this proves, for every number of
threads, that whether the whole can always end is decided by each thread alone: the product of `b + 1`
threads can always end exactly when the product of `b` can and the added thread can. So checking each
thread's own machine is the check, and the interleaved product, whose states multiply, need not be
built. The same holds of an always or a possibly about one thread's own states.

Shared state is what this leaves out: a step of one thread that changes what another may do (a lock,
a counter, a pool of connections) is not an interleaving of independent machines, and adding a thread
can then break what held for fewer. No theorem here speaks of such threads. -/

namespace LeanFM.CompositionProofs

/-- A thread's machine: where it starts, its steps, and where it may end. -/
structure Sys (S : Type) where
  init : S
  step : S → S → Prop
  done : S → Prop

/-- Reached from `a` in zero or more steps of `r`. -/
inductive Reach {S : Type} (r : S → S → Prop) : S → S → Prop
  | refl (a : S) : Reach r a a
  | tail {a b c : S} : Reach r a b → r b c → Reach r a c

theorem Reach.trans {S : Type} {r : S → S → Prop} {a b c : S} (h1 : Reach r a b) (h2 : Reach r b c) :
    Reach r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

/-- Two threads interleaved: a step of the whole is a step of one of them, the other unchanged; it
starts where both start and may end where both may. -/
def prod {S T : Type} (A : Sys S) (B : Sys T) : Sys (S × T) where
  init := (A.init, B.init)
  step p q := (A.step p.1 q.1 ∧ q.2 = p.2) ∨ (B.step p.2 q.2 ∧ q.1 = p.1)
  done p := A.done p.1 ∧ B.done p.2

/-- From `s` some path reaches a state where the machine may end (EF stop). -/
def CanEnd {S : Type} (A : Sys S) (s : S) : Prop := ∃ s', Reach A.step s s' ∧ A.done s'

/-- From every state reached from the start, the machine can still end (AG EF stop). -/
def AlwaysCanEnd {S : Type} (A : Sys S) : Prop := ∀ s, Reach A.step A.init s → CanEnd A s

/-- A predicate holds in every state reached from the start (AG p). -/
def Always {S : Type} (A : Sys S) (P : S → Prop) : Prop := ∀ s, Reach A.step A.init s → P s

/-- Some state reached from the start satisfies a predicate (EF p). -/
def Possibly {S : Type} (A : Sys S) (P : S → Prop) : Prop := ∃ s, Reach A.step A.init s ∧ P s

variable {S T : Type} {A : Sys S} {B : Sys T}

/-- What the whole reaches, each thread reaches on its own. -/
theorem reach_split {p q : S × T} (h : Reach (prod A B).step p q) :
    Reach A.step p.1 q.1 ∧ Reach B.step p.2 q.2 := by
  induction h with
  | refl => exact ⟨.refl _, .refl _⟩
  | tail _ hs ih =>
    rcases hs with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨.tail ih.1 ha, hb ▸ ih.2⟩
    · exact ⟨ha ▸ ih.1, .tail ih.2 hb⟩

/-- A run of the first thread is a run of the whole, the second waiting. -/
theorem reach_left {a a' : S} (b : T) (h : Reach A.step a a') : Reach (prod A B).step (a, b) (a', b) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (Or.inl ⟨hs, rfl⟩)

/-- A run of the second thread is a run of the whole, the first waiting. -/
theorem reach_right (a : S) {b b' : T} (h : Reach B.step b b') : Reach (prod A B).step (a, b) (a, b') := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (Or.inr ⟨hs, rfl⟩)

/-- The whole reaches a pair exactly when each thread reaches its part: interleaving adds no state
and loses none. -/
theorem reach_prod_iff {a a' : S} {b b' : T} :
    Reach (prod A B).step (a, b) (a', b') ↔ Reach A.step a a' ∧ Reach B.step b b' :=
  ⟨reach_split, fun ⟨ha, hb⟩ => (reach_left b ha).trans (reach_right a' hb)⟩

/-- Two threads can always end together exactly when each can always end alone. -/
theorem always_can_end_prod : AlwaysCanEnd (prod A B) ↔ AlwaysCanEnd A ∧ AlwaysCanEnd B := by
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun t ht => ?_⟩
    · obtain ⟨⟨x, y⟩, hr, hd⟩ := h (s, B.init) (reach_prod_iff.2 ⟨hs, .refl _⟩)
      exact ⟨x, (reach_prod_iff.1 hr).1, hd.1⟩
    · obtain ⟨⟨x, y⟩, hr, hd⟩ := h (A.init, t) (reach_prod_iff.2 ⟨.refl _, ht⟩)
      exact ⟨y, (reach_prod_iff.1 hr).2, hd.2⟩
  · rintro ⟨ha, hb⟩ ⟨s, t⟩ hst
    obtain ⟨hs, ht⟩ := reach_prod_iff.1 hst
    obtain ⟨s', hs', hds⟩ := ha s hs
    obtain ⟨t', ht', hdt⟩ := hb t ht
    exact ⟨(s', t'), reach_prod_iff.2 ⟨hs', ht'⟩, hds, hdt⟩

/-- An always about the first thread's own states holds of the whole exactly when it holds of that
thread alone. -/
theorem always_left (P : S → Prop) : Always (prod A B) (fun p => P p.1) ↔ Always A P :=
  ⟨fun h s hs => h (s, B.init) (reach_prod_iff.2 ⟨hs, .refl _⟩),
   fun h _ hst => h _ (reach_split hst).1⟩

/-- A possibly about the first thread's own states holds of the whole exactly when it holds of that
thread alone. -/
theorem possibly_left (P : S → Prop) : Possibly (prod A B) (fun p => P p.1) ↔ Possibly A P :=
  ⟨fun ⟨_, hs, hp⟩ => ⟨_, (reach_split hs).1, hp⟩,
   fun ⟨s, hs, hp⟩ => ⟨(s, B.init), reach_prod_iff.2 ⟨hs, .refl _⟩, hp⟩⟩

/-- Two threads can end (EF done) exactly when each can, from where it starts. -/
theorem can_end_prod : CanEnd (prod A B) (prod A B).init ↔ CanEnd A A.init ∧ CanEnd B B.init := by
  constructor
  · rintro ⟨⟨x, y⟩, hr, hd⟩
    exact ⟨⟨x, (reach_prod_iff.1 hr).1, hd.1⟩, ⟨y, (reach_prod_iff.1 hr).2, hd.2⟩⟩
  · rintro ⟨⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩⟩
    exact ⟨(x, y), reach_prod_iff.2 ⟨hx, hy⟩, hdx, hdy⟩

/-! ## Any number of threads: from `b` to `b + 1`

The threads of a protocol are machines over one type of state (a place in a protocol). `b` of them
interleaved is the product of the first with the interleaving of the rest, so adding a thread is one
more use of the two-thread theorem: induction on the list. -/

/-- The state of `l`'s threads interleaved: one place for each. -/
def States (S : Type) : List (Sys S) → Type
  | [] => Unit
  | _ :: r => S × States S r

/-- `l`'s threads interleaved; no threads at all is one state, where it may end. -/
def prodAll : (l : List (Sys S)) → Sys (States S l)
  | [] => { init := (), step := fun _ _ => False, done := fun _ => True }
  | A :: r => prod A (prodAll r)

/-- No threads can always end. -/
theorem always_can_end_nil : AlwaysCanEnd (prodAll ([] : List (Sys S))) :=
  fun s _ => ⟨s, .refl _, trivial⟩

/-- Adding a thread: `b + 1` threads can always end exactly when the added one can and the other `b`
can together. -/
theorem always_can_end_cons (A : Sys S) (r : List (Sys S)) :
    AlwaysCanEnd (prodAll (A :: r)) ↔ AlwaysCanEnd A ∧ AlwaysCanEnd (prodAll r) :=
  always_can_end_prod

/-- Any number of independent threads can always end together exactly when every one of them can
always end on its own machine. -/
theorem always_can_end_all (l : List (Sys S)) :
    AlwaysCanEnd (prodAll l) ↔ ∀ A ∈ l, AlwaysCanEnd A := by
  induction l with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => always_can_end_nil⟩
  | cons A r ih =>
    rw [always_can_end_cons, ih]
    constructor
    · rintro ⟨ha, hr⟩ B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · exact ha
      · exact hr B hB
    · intro h
      exact ⟨h A (List.mem_cons_self ..), fun B hB => h B (List.mem_cons_of_mem _ hB)⟩

/-- Any number of independent threads can end together exactly when each can end on its own machine. -/
theorem can_end_all (l : List (Sys S)) :
    CanEnd (prodAll l) (prodAll l).init ↔ ∀ A ∈ l, CanEnd A A.init := by
  induction l with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => ⟨(), .refl _, trivial⟩⟩
  | cons A r ih =>
    show CanEnd (prod A (prodAll r)) (prod A (prodAll r)).init ↔ _
    rw [can_end_prod, ih]
    constructor
    · rintro ⟨ha, hr⟩ B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · exact ha
      · exact hr B hB
    · intro h
      exact ⟨h A (List.mem_cons_self ..), fun B hB => h B (List.mem_cons_of_mem _ hB)⟩

/-- The evidence session_ctl names when it decides that a protocol of several threads can always end
from each thread's own machine: the two-thread theorems, the step from `b` to `b + 1`, and the
theorem for any number of threads. -/
theorem composition :
    (∀ {S T : Type} (A : Sys S) (B : Sys T), AlwaysCanEnd (prod A B) ↔ AlwaysCanEnd A ∧ AlwaysCanEnd B) ∧
    (∀ {S T : Type} (A : Sys S) (B : Sys T) (P : S → Prop), Always (prod A B) (fun p => P p.1) ↔ Always A P) ∧
    (∀ {S T : Type} (A : Sys S) (B : Sys T) (P : S → Prop), Possibly (prod A B) (fun p => P p.1) ↔ Possibly A P) ∧
    (∀ {S : Type} (A : Sys S) (r : List (Sys S)),
      AlwaysCanEnd (prodAll (A :: r)) ↔ AlwaysCanEnd A ∧ AlwaysCanEnd (prodAll r)) ∧
    (∀ {S : Type} (l : List (Sys S)), AlwaysCanEnd (prodAll l) ↔ ∀ A ∈ l, AlwaysCanEnd A) ∧
    (∀ {S : Type} (l : List (Sys S)), CanEnd (prodAll l) (prodAll l).init ↔ ∀ A ∈ l, CanEnd A A.init) :=
  ⟨fun _ _ => always_can_end_prod, fun _ _ P => always_left P, fun _ _ P => possibly_left P,
   always_can_end_cons, always_can_end_all, can_end_all⟩

end LeanFM.CompositionProofs
