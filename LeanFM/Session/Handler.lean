import LeanFM.Session.HandlerExplore

/-! # Writing a handler in TLA+'s vocabulary

Clause `selfhost.session.handler-library`. A protocol orders the messages between roles; under it,
each role handles one incoming message at a time and sends a reply. Share memory by communicating
leaves that a pure function per message, so it needs no TLA+ relation over interleaved steps. This
file gives the handful of TLA+ words that make such a function read like a TLA+ action:

* an `Action` is enabled on some messages in some states, and then gives the next state and reply;
* `enabled` is TLA+'s ENABLED, `Action.first` its disjunction of actions (taken in order),
  `unchanged` its UNCHANGED, `except` its EXCEPT, and Lean's `guard` its enabling condition;
* `handler` closes an action into the step a protocol binds with `handled by`: a message no
  action enables keeps the state and gets the refusal reply, proved once here as `handler_cases`;
* `Action.sending` adds the messages sent to other roles, and `quietly` makes a refusal send
  none: a handler's result is then the next state, the reply and the outgoing list, the form
  `handled by` checks against the messages the protocol has the role send;
* a `Model` is TLC's configuration (start, offered messages, constraint, invariant), and
  `Model.explore` runs `exploreHandler` on it. -/

namespace LeanFM.Session

/-- An action of a role: in state `σ`, on incoming message `ι`, either not enabled (`none`) or
the next state and the outgoing reply `ρ`. -/
abbrev Action (σ ι ρ : Type) := σ → ι → Option (σ × ρ)

variable {σ ι ρ : Type}

/-- TLA+'s ENABLED: whether the action can take a step in `s` on `m`. -/
def enabled (a : Action σ ι ρ) (s : σ) (m : ι) : Bool := (a s m).isSome

/-- TLA+'s UNCHANGED: keep the state and send `r`. Always enabled. -/
def unchanged (r : ρ) : Action σ ι ρ := fun s _ => some (s, r)

/-- The first enabled action of the list: TLA+'s `A \/ B \/ ...`, made deterministic by order. -/
def Action.first (as : List (Action σ ι ρ)) : Action σ ι ρ :=
  fun s m => as.foldl (fun acc a => acc.or (a s m)) none

/-- TLA+'s `[a EXCEPT ![i] = v]` on an array: `a` with element `i` replaced by `v`; an index out
of range changes nothing. -/
def except {α : Type} (a : Array α) (i : Nat) (v : α) : Array α := a.setIfInBounds i v

/-- The handler step a protocol binds with `handled by`: `a`'s step when it is enabled, otherwise
the state kept and `otherwise`'s reply (the refusal). -/
def handler (a : Action σ ι ρ) (otherwise : σ → ι → ρ) (s : σ) (m : ι) : σ × ρ :=
  match a s m with
  | some step => step
  | none => (s, otherwise s m)

/-- What a handler did: `a`'s step, or nothing enabled, the state kept and the refusal sent. -/
theorem handler_cases (a : Action σ ι ρ) (o : σ → ι → ρ) (s s' : σ) (m : ι) (r : ρ)
    (h : handler a o s m = (s', r)) :
    a s m = some (s', r) ∨ (a s m = none ∧ s' = s ∧ r = o s m) := by
  unfold handler at h
  cases e : a s m with
  | some step => rw [e] at h; dsimp only at h; exact .inl (by rw [h])
  | none =>
    rw [e] at h
    simp only [Prod.mk.injEq] at h
    exact .inr ⟨rfl, h.1.symm, h.2.symm⟩

/-- A message no action enables keeps the state. -/
theorem handler_refused_keeps (a : Action σ ι ρ) (o : σ → ι → ρ) (s : σ) (m : ι)
    (h : a s m = none) : (handler a o s m).1 = s := by
  simp [handler, h]

/-- Folding `Option.or` keeps an answer once found, and finds one exactly when an action is enabled. -/
theorem first_foldl (as : List (Action σ ι ρ)) (s : σ) (m : ι) (acc : Option (σ × ρ)) :
    (as.foldl (fun acc a => acc.or (a s m)) acc).isSome = (acc.isSome || as.any (enabled · s m)) := by
  induction as generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, List.any_cons, enabled]
    cases acc <;> cases a s m <;> simp [Option.or]

/-- `Action.first` is enabled exactly when one of its actions is. -/
theorem first_enabled (as : List (Action σ ι ρ)) (s : σ) (m : ι) :
    enabled (Action.first as) s m = as.any (enabled · s m) := by
  have := first_foldl as s m none
  simp only [Option.isSome_none, Bool.false_or] at this
  exact this

/-- `a` with its outgoing messages: `f` gives the messages sent to other roles from the state
before, the message and the state after. Enabled exactly when `a` is. -/
def Action.sending {ω : Type} (a : Action σ ι ρ) (f : σ → ι → σ → List ω) :
    Action σ ι (ρ × List ω) :=
  fun s m => (a s m).map fun (s', r) => (s', (r, f s m s'))

/-- A refusal that sends no outgoing message. -/
def quietly {ω : Type} (o : σ → ι → ρ) : σ → ι → ρ × List ω := fun s m => (o s m, [])

/-- A message no action enables sends nothing to the other roles. -/
theorem handler_refused_sends_nothing {ω : Type} (a : Action σ ι ρ) (f : σ → ι → σ → List ω)
    (o : σ → ι → ρ) (s : σ) (m : ι) (h : a s m = none) :
    (handler (a.sending f) (quietly o) s m).2.2 = [] := by
  simp [handler, Action.sending, quietly, h]

/-- TLC's configuration of one handler: the step, where it starts, the messages offered in each
state, the constraint (a state outside it is checked, not expanded) and the invariant. -/
structure Model (σ ι ρ : Type) where
  next : σ → ι → σ × ρ
  init : σ
  offered : σ → List ι
  constraint : σ → Bool := fun _ => true
  invariant : σ → Bool := fun _ => true

/-- Explore the model as TLC would: `fires` is the reply whose possibility is checked, `bound`
caps the states (selfhost.session.handler-explore). -/
def Model.explore [BEq σ] [Hashable σ] (M : Model σ ι ρ) (fires : ρ → Bool) (bound : Nat) :
    HandlerExplored σ :=
  exploreHandler M.next M.offered M.constraint M.invariant fires M.init bound

end LeanFM.Session
