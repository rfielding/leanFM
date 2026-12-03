import LeanFM.CTL

/-! Seeded random cases for the second CTL checker (clause selfhost.mcp.logic.checker): each line
is a model (states 0..n-1, each one's successors, deadlocks allowed, and two atoms a and b), a
formula over the six constructors, and the states LeanFM.CTL.label gives for it. scripts/ctl_tiny.py
labels the same cases with its own checker and compares (make ctl-tiny-check). Run as
`lake env lean --run scripts/lean/CtlTinyCases.lean [count]`. -/

open LeanFM

/-- A formula over the six constructors, with two atoms. -/
inductive F where
  | a | b
  | neg (p : F)
  | and (p q : F)
  | ex (p : F)
  | eu (p q : F)
  | au (p q : F)

structure Model where
  n : Nat
  succ : Array (List Nat)
  a : Array Bool
  b : Array Bool

def F.ctl (m : Model) : F → CTL Nat
  | .a => .atom fun s => m.a[s]!
  | .b => .atom fun s => m.b[s]!
  | .neg p => .neg (p.ctl m)
  | .and p q => .and (p.ctl m) (q.ctl m)
  | .ex p => .ex (p.ctl m)
  | .eu p q => .eu (p.ctl m) (q.ctl m)
  | .au p q => .au (p.ctl m) (q.ctl m)

def F.json : F → String
  | .a => "[\"a\"]"
  | .b => "[\"b\"]"
  | .neg p => s!"[\"neg\",{p.json}]"
  | .and p q => s!"[\"and\",{p.json},{q.json}]"
  | .ex p => s!"[\"ex\",{p.json}]"
  | .eu p q => s!"[\"eu\",{p.json},{q.json}]"
  | .au p q => s!"[\"au\",{p.json},{q.json}]"

/-- The next value of a linear congruential generator, and a number below `k` from it. -/
def step (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
def pick (x k : Nat) : Nat × Nat := let y := step x; (y, (y / 65536) % k)

def genF (x : Nat) : Nat → F × Nat
  | 0 => let (y, i) := pick x 2; (if i == 0 then .a else .b, y)
  | d + 1 =>
    let (y, i) := pick x 7
    match i with
    | 0 => (.a, y)
    | 1 => (.b, y)
    | 2 => let (p, y) := genF y d; (.neg p, y)
    | 3 => let (p, y) := genF y d; let (q, y) := genF y d; (.and p q, y)
    | 4 => let (p, y) := genF y d; (.ex p, y)
    | 5 => let (p, y) := genF y d; let (q, y) := genF y d; (.eu p q, y)
    | _ => let (p, y) := genF y d; let (q, y) := genF y d; (.au p q, y)

def genModel (x : Nat) : Model × Nat := Id.run do
  let (x, n') := pick x 5
  let n := n' + 1
  let mut x := x
  let mut succ : Array (List Nat) := #[]
  let mut a : Array Bool := #[]
  let mut b : Array Bool := #[]
  for _ in [0:n] do
    let mut out : List Nat := []
    for t in [0:n] do
      let (y, k) := pick x 3
      x := y
      if k == 0 then out := out ++ [t]
    succ := succ.push out
    let (y, k) := pick x 2
    x := y
    a := a.push (k == 0)
    let (y, k) := pick x 2
    x := y
    b := b.push (k == 0)
  return ({ n, succ, a, b }, x)

def listJson (l : List Nat) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"
def boolsJson (l : Array Bool) : String := "[" ++ ",".intercalate (l.toList.map fun v => if v then "true" else "false") ++ "]"

def main (args : List String) : IO Unit := do
  let count := (args.head?.bind String.toNat?).getD 300
  let mut x := 20261202
  for _ in [0:count] do
    let (m, y) := genModel x
    let (f, y) := genF y 3
    x := y
    let states := List.range m.n
    let label := CTL.label states (fun s => m.succ[s]!) (f.ctl m)
    IO.println ("{\"n\":" ++ toString m.n ++ ",\"succ\":[" ++ ",".intercalate (m.succ.toList.map listJson) ++
      "],\"a\":" ++ boolsJson m.a ++ ",\"b\":" ++ boolsJson m.b ++ ",\"formula\":" ++ f.json ++
      ",\"label\":" ++ listJson label ++ "}")
