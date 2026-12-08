import LeanFM.Session

/-! The counter's protocol: `Add` is answered by `Added` or `AddRefused`, and handled by
`Counter.onAdd` (spec/Counter.lean). An added amount is also told to the watcher, `Changed`: a
message the server sends because of `Add` to a role other than its sender, so the handler's
outgoing message. -/

namespace CounterProtocol
open LeanFM.Session

structure Add where
  amount : Nat
structure Added where ok : Bool
structure AddRefused where why : String
structure Changed where count : Nat

protocol CounterP (Person, Server, Watcher) {
  m: Add from Person to Server handled by Counter.onAdd;
  choice { Added from Server to Person cause m; Changed from Server to Watcher cause m; }
  or { AddRefused from Server to Person cause m; }
}

end CounterProtocol
