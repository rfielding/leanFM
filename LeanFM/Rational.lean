/-!
# Exact fractions (selfhost.logic.overlay)

The probabilities and delays of overlays and of session text, as reduced fractions. It imports
nothing, so the session language can carry weights without depending on the checker; the name stays
`LeanFM.Overlay.Q`, where every caller already finds it.
-/

namespace LeanFM.Overlay

structure Q where
  num : Nat
  den : Nat
deriving Repr, Inhabited, BEq

namespace Q
def norm (num den : Nat) : Q :=
  if den == 0 then ⟨0, 1⟩ else
  let g := Nat.gcd num den
  if g == 0 then ⟨0, 1⟩ else ⟨num / g, den / g⟩
def zero : Q := ⟨0, 1⟩
def one : Q := ⟨1, 1⟩
def mul (a b : Q) : Q := norm (a.num * b.num) (a.den * b.den)
def add (a b : Q) : Q := norm (a.num * b.den + b.num * a.den) (a.den * b.den)
def le (a b : Q) : Bool := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Bool := a.num * b.den < b.num * a.den
def text (q : Q) : String := if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"
/-- Decimal rendering with `digits` places, rounded half up. -/
def decimal (q : Q) (digits : Nat := 4) : String :=
  let scale := 10 ^ digits
  let scaled := (q.num * scale * 2 + q.den) / (q.den * 2)
  let whole := scaled / scale
  let frac := toString (scaled % scale)
  let padded := String.ofList (List.replicate (digits - frac.length) '0') ++ frac
  if digits == 0 then toString whole else s!"{whole}.{padded}"
end Q

end LeanFM.Overlay
