import LeanFM.Session

/-! The counter's protocol: `Add` is answered by `Added` or `AddRefused`, and handled by
`Counter.onAdd` (spec/Counter.lean). -/

namespace CounterProtocol
open LeanFM.Session

structure Add where
  amount : Nat
structure Added where ok : Bool
structure AddRefused where why : String

protocol CounterP (Person, Server) {
  m: Add from Person to Server handled by Counter.onAdd;
  choice { Added from Server to Person cause m; } or { AddRefused from Server to Person cause m; }
}

end CounterProtocol
