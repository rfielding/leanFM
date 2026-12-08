import LeanFM.Session.Handler

/-! Tests for the handler library (selfhost.session.handler-library, decision
session-handler-library): a bank account, small enough to count by hand. -/

namespace LeanFM.Session.HandlerLibraryTests
open LeanFM.Session

inductive Msg | deposit (n : Nat) | withdraw (n : Nat) | audit
  deriving DecidableEq
inductive Reply | done | refused (why : String)
  deriving DecidableEq

/-- A deposit is always enabled. -/
def deposit : Action Nat Msg Reply
  | s, .deposit n => some (s + n, .done)
  | _, _ => none

/-- A withdrawal is enabled only with enough money. -/
def withdraw : Action Nat Msg Reply
  | s, .withdraw n => do guard (n ≤ s); pure (s - n, .done)
  | _, _ => none

def account : Nat → Msg → Nat × Reply :=
  handler (Action.first [deposit, withdraw]) (fun _ _ => .refused "not enough money")

#guard enabled withdraw 5 (.withdraw 3)
#guard !enabled withdraw 2 (.withdraw 3)
#guard account 5 (.withdraw 3) == (2, .done)
#guard account 2 (.withdraw 3) == (2, .refused "not enough money")
#guard account 2 (.deposit 3) == (5, .done)
-- the first enabled action wins; a catch-all after it is taken only when nothing else is enabled
#guard (Action.first [deposit, unchanged .done]) 1 (.deposit 1) == some (2, .done)
#guard (Action.first [deposit, unchanged (.refused "no")]) 1 .audit == some (1, .refused "no")
#guard (Action.first ([] : List (Action Nat Msg Reply))) 1 .audit == none
#guard enabled (Action.first [deposit, withdraw]) 0 .audit == false
-- EXCEPT replaces one element; out of range it changes nothing
#guard except #[1, 2, 3] 1 9 == #[1, 9, 3]
#guard except #[1, 2, 3] 5 9 == #[1, 2, 3]

-- a refused withdrawal keeps the balance, from the library's law
example : (account 2 (.withdraw 3)).1 = 2 :=
  handler_refused_keeps (Action.first [deposit, withdraw]) _ 2 (Msg.withdraw 3) rfl

-- outgoing messages: a deposit tells the auditor, a refusal tells no one
inductive Note | changed (balance : Nat)
  deriving DecidableEq
def audited : Nat → Msg → Nat × Reply × List Note :=
  handler ((Action.first [deposit, withdraw]).sending fun _ _ s' => [.changed s'])
    (quietly fun _ _ => .refused "not enough money")
#guard audited 2 (.deposit 3) == (5, .done, [.changed 5])
#guard audited 2 (.withdraw 3) == (2, .refused "not enough money", [])
#guard enabled ((Action.first [deposit, withdraw]).sending fun _ _ s' => [Note.changed s']) 0 .audit == false
example : (audited 2 (.withdraw 3)).2.2 = [] :=
  handler_refused_sends_nothing (Action.first [deposit, withdraw]) _ _ 2 (Msg.withdraw 3) rfl

/-- TLC's configuration: deposits and withdrawals of 1, the balance capped at 3 by the constraint. -/
def model : Model Nat Msg Reply :=
  { next := account, init := 0, offered := fun _ => [.deposit 1, .withdraw 1],
    constraint := (· < 3), invariant := (· ≤ 3) }

#guard let r := model.explore (· == .done) 100
  r.states == 4 && r.failures == 0 && r.complete
-- withdraw is possible: some step answers done for a withdrawal, and one is refused (at 0)
#guard (model.explore (· != .done) 100).fired == 1

end LeanFM.Session.HandlerLibraryTests
