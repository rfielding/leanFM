/-! Actors below the protocol (the book's chapter "Actors, State and Proof"). Plain Lean, no LeanFM:
`lean book/examples/ActorShop.lean`, which `make check` runs, so every `#guard` and theorem below
stays true. The book prints the parts between the markers.

PlaceOrder's protocol fixes the order of messages: the Shop sends Charge, the Bank answers Charged.
Below the protocol, each role holds state and handles one message at a time. This file is that layer
for the Bank: its state, its handler, the world of actors and messages in flight, and the steps that
world can take. The protocol makes one step per message a role receives or sends; the deployment
adds one step per condition its links carry: a link that may duplicate a message makes a duplicate
step, and a link that may lose one makes a lose step. Then one invariant, at three levels of
evidence: a bounded search that finds a naive Bank charging twice, the same search finding nothing
for the idempotent Bank, and a proof, by one case per step, that the idempotent Bank never charges
twice for any number of orders, prices or duplicates. -/

namespace ActorShop

-- @book begin state
/-- The Shop's quoted price for an order. A `where c.amount = p.amount` clause in the protocol
becomes this: the Shop only ever charges what it quoted. -/
def price (order : Nat) : Nat := 10 * order + 5

/-- A message in flight between the Shop and the Bank. -/
inductive Msg where
  | charge (order amount : Nat)
  | charged (order : Nat)
deriving DecidableEq, Repr

/-- The Bank's state: the orders it has debited, and the money it has taken. -/
structure Bank where
  debited : List Nat
  total : Nat
deriving DecidableEq, Repr

/-- Everything below the protocol: the Bank's state and the network. -/
structure World where
  bank : Bank
  inflight : List Msg
deriving DecidableEq, Repr

def init : World := { bank := { debited := [], total := 0 }, inflight := [] }
-- @book end state

-- @book begin handlers
/-- The handler a developer writes: what one Charge does to the Bank. Idempotent, so a Charge
delivered twice debits once. -/
def Bank.onCharge (b : Bank) (order amount : Nat) : Bank :=
  if order ∈ b.debited then b
  else { debited := order :: b.debited, total := b.total + amount }

/-- The handler someone writes first: it trusts that each Charge arrives once. -/
def Bank.onChargeNaive (b : Bank) (order amount : Nat) : Bank :=
  { debited := order :: b.debited, total := b.total + amount }
-- @book end handlers

-- @book begin steps
/-- The steps of the world. `send` and `receive` come from the protocol (one per message);
`duplicate` and `lose` come from the deployment (one per condition its link carries). -/
inductive Step (handler : Bank → Nat → Nat → Bank) : World → World → Prop where
  | send (w : World) (order : Nat) :
      Step handler w { w with inflight := .charge order (price order) :: w.inflight }
  | receive (w : World) (order amount : Nat) (h : Msg.charge order amount ∈ w.inflight) :
      Step handler w { bank := handler w.bank order amount,
                       inflight := .charged order :: w.inflight.erase (.charge order amount) }
  | duplicate (w : World) (m : Msg) (h : m ∈ w.inflight) :
      Step handler w { w with inflight := m :: w.inflight }
  | lose (w : World) (m : Msg) (h : m ∈ w.inflight) :
      Step handler w { w with inflight := w.inflight.erase m }
-- @book end steps

-- @book begin invariant
/-- Never charge twice, and charge exactly what was quoted: each order is debited at most once, and
the money taken is the sum of the debited orders' prices. -/
def Inv (w : World) : Prop :=
  w.bank.debited.Nodup ∧
  w.bank.total = (w.bank.debited.map price).sum ∧
  ∀ order amount, Msg.charge order amount ∈ w.inflight → amount = price order
-- @book end invariant

/-- The same claim as a function, for the bounded search. -/
def inv (w : World) : Bool :=
  w.bank.debited.eraseDups.length == w.bank.debited.length &&
  w.bank.total == (w.bank.debited.map price).sum

-- @book begin search
/-- A bounded search: every world reachable in `depth` steps with orders 1 and 2, as TLC would
explore it at fixed constants. Each step a function of the world: the same four kinds as `Step`. -/
def successors (handler : Bank → Nat → Nat → Bank) (w : World) : List World :=
  let sends := [1, 2].map fun o => { w with inflight := .charge o (price o) :: w.inflight }
  let receives := w.inflight.filterMap fun
    | .charge o a => some { bank := handler w.bank o a,
                            inflight := .charged o :: w.inflight.erase (.charge o a) }
    | _ => none
  let dups := w.inflight.map fun m => { w with inflight := m :: w.inflight }
  let losses := w.inflight.map fun m => { w with inflight := w.inflight.erase m }
  sends ++ receives ++ dups ++ losses

def reach (handler : Bank → Nat → Nat → Bank) : Nat → List World
  | 0 => [init]
  | n + 1 => let ws := reach handler n; ws ++ ws.flatMap (successors handler)

/-- The first world within `depth` steps that breaks the invariant, if any. -/
def counterexample (handler : Bank → Nat → Nat → Bank) (depth : Nat) : Option World :=
  (reach handler depth).find? (fun w => !inv w)

-- The naive Bank: a Charge duplicated in flight is debited twice, found in four steps.
#guard (counterexample Bank.onChargeNaive 4).isSome
-- The idempotent Bank: nothing found within four steps (tested, not proved).
#guard (counterexample Bank.onCharge 4).isNone
-- @book end search

theorem mem_erase_of_mem {l : List Msg} {a m : Msg} (h : m ∈ l.erase a) : m ∈ l :=
  List.mem_of_mem_erase h

-- @book begin proof
theorem inv_init : Inv init := by
  simp [Inv, init]

/-- One case per step. Each case is a short argument about one handler and one message. -/
theorem inv_step {w w' : World} (hw : Inv w) (s : Step Bank.onCharge w w') : Inv w' := by
  obtain ⟨hnd, htot, hamt⟩ := hw
  cases s with
  | send order =>
    refine ⟨hnd, htot, ?_⟩
    intro o a hm
    simp only [List.mem_cons, Msg.charge.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · rfl
    · exact hamt o a hm
  | receive order amount h =>
    have hp : amount = price order := hamt order amount h
    unfold Bank.onCharge
    split
    · refine ⟨hnd, htot, ?_⟩
      intro o a hm
      simp only [List.mem_cons, reduceCtorEq, false_or] at hm
      exact hamt o a (mem_erase_of_mem hm)
    · rename_i hnot
      refine ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_, ?_⟩
      · simp [htot, hp, Nat.add_comm]
      · intro o a hm
        simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        exact hamt o a (mem_erase_of_mem hm)
  | duplicate m h =>
    refine ⟨hnd, htot, ?_⟩
    intro o a hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hamt o a h
    · exact hamt o a hm
  | lose m h =>
    exact ⟨hnd, htot, fun o a hm => hamt o a (mem_erase_of_mem hm)⟩

/-- Every reachable world keeps the invariant: induction over any number of steps. -/
inductive Reachable : World → Prop where
  | init : Reachable init
  | step {w w'} : Reachable w → Step Bank.onCharge w w' → Reachable w'

theorem never_charged_twice {w : World} (r : Reachable w) : Inv w := by
  induction r with
  | init => exact inv_init
  | step _ s ih => exact inv_step ih s
-- @book end proof

end ActorShop
