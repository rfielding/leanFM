import TlaExamples.Model

/-! Transliterated from specifications/Bakery-Boulangerie of github.com/tlaplus/Examples (MIT
licence): Bakery.tla (its PlusCal translation) as MCBakery.tla instantiates it (N = 2, Nat
overridden by 0..2, ISpec: every state satisfying Inv is initial), and Boulanger.tla as
MCBoulanger.tla does (N = 3, Nat overridden by 0..3, Spec, CONSTRAINT StateConstraint).
Processes are 1..N, stored at index p - 1; a set of processes is a bit mask with bit p - 1; pc is
0 ncs, 1 e1, 2 e2, 3 e3, 4 e4, 5 w1, 6 w2, 7 cs, 8 exit; `previous` is stored plus one (0 is -1). -/

namespace TlaExamples.BakeryBoulangerie
open LeanFM.Inductive

structure St where
  num : List Nat
  flag : List Bool
  pc : List Nat
  unchecked : List Nat
  max : List Nat
  nxt : List Nat
  previous : List Nat

def bit (p : Nat) : Nat := 2 ^ (p - 1)
def mem (p m : Nat) : Bool := m &&& bit p ≠ 0
def procs (N : Nat) : List Nat := List.range' 1 N
def without (m p : Nat) : Nat := if mem p m then m ^^^ bit p else m
def allBut (N self : Nat) : Nat := (2 ^ N - 1) ^^^ bit self

def prec (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 = b.1 && a.2 < b.2)

def g (l : List Nat) (p : Nat) : Nat := l[p - 1]!
def st (l : List α) (p : Nat) (v : α) : List α := l.set (p - 1) v

/-- One process's steps; `boul` selects Boulanger.tla's e3, e4, w1 and w2. -/
def step (boul : Bool) (N maxNat self : Nat) (s : St) : List St :=
  let go (s : St) (l : Nat) : St := { s with pc := st s.pc self l }
  let nat := List.range (maxNat + 1)
  match g s.pc self with
  | 0 => [go s 1]
  | 1 => [go { s with flag := st s.flag self !s.flag[self - 1]! } 1,
          go { s with flag := st s.flag self true, unchecked := st s.unchecked self (allBut N self),
                      max := st s.max self 0 } 2]
  | 2 =>
    let u := g s.unchecked self
    if u ≠ 0 then
      ((procs N).filter (mem · u)).map fun i =>
        go { s with unchecked := st s.unchecked self (u ^^^ bit i),
                    max := if g s.num i > g s.max self then st s.max self (g s.num i) else s.max } 2
    else [go s 3]
  | 3 =>
    (nat.map fun k => go { s with num := st s.num self k } 3) ++
    (if boul then [go { s with num := st s.num self (g s.max self + 1) } 4]
     else (nat.filter (· > g s.max self)).map fun i => go { s with num := st s.num self i } 4)
  | 4 =>
    [go { s with flag := st s.flag self !s.flag[self - 1]! } 4,
     go { s with flag := st s.flag self false,
                 unchecked := st s.unchecked self
                   (if boul ∧ g s.num self = 1 then bit self - 1 else allBut N self) } 5]
  | 5 =>
    let u := g s.unchecked self
    if u ≠ 0 then
      ((procs N).filter fun i => mem i u && !s.flag[i - 1]!).map fun i =>
        go { s with nxt := st s.nxt self i, previous := if boul then st s.previous self 0 else s.previous } 6
    else [go s 7]
  | 6 =>
    let n := g s.nxt self
    let pass := g s.num n = 0 || prec (g s.num self, self) (g s.num n, n) ||
      (boul && g s.previous self ≠ 0 && g s.num n + 1 ≠ g s.previous self)
    if !boul then
      if pass then [go { s with unchecked := st s.unchecked self (without (g s.unchecked self) n) } 5] else []
    else if pass then
      let u := without (g s.unchecked self) n
      [go { s with unchecked := st s.unchecked self u } (if u = 0 then 7 else 5)]
    else [go { s with previous := st s.previous self (g s.num n + 1) } 6]
  | 7 => [go s 8]
  | 8 => (nat.map fun k => go { s with num := st s.num self k } 8) ++ [go { s with num := st s.num self 0 } 0]
  | _ => []

def mutualExclusion (N : Nat) (s : St) : Bool :=
  (procs N).all fun i => (procs N).all fun j => i = j || !(g s.pc i = 7 && g s.pc j = 7)

def typeOK (N maxNat : Nat) (s : St) : Bool :=
  s.num.all (· ≤ maxNat) && s.unchecked.all (· < 2 ^ N) && s.max.all (· ≤ maxNat) &&
  s.nxt.all (fun n => 1 ≤ n && n ≤ N) && s.pc.all (· ≤ 8) && s.previous.all (· ≤ maxNat + 1)

def before (boul : Bool) (s : St) (i j : Nat) : Bool :=
  let pj := g s.pc j
  g s.num i > 0 &&
  (pj ∈ [0, 1, 8] ||
   (pj = 2 && (mem i (g s.unchecked j) || g s.max j ≥ g s.num i ||
     (boul && j > i && g s.max j + 1 = g s.num i))) ||
   (pj = 3 && (g s.max j ≥ g s.num i || (boul && j > i && g s.max j + 1 = g s.num i))) ||
   (pj ∈ [4, 5, 6] && prec (g s.num i, i) (g s.num j, j) && (!(pj ∈ [5, 6]) || mem i (g s.unchecked j))) ||
   (boul && g s.num i = 1 && i < j))

def iinv (boul : Bool) (N : Nat) (s : St) : Bool :=
  (procs N).all fun i =>
    let p := g s.pc i
    let n := g s.nxt i
    (!boul || !(p ∈ [0, 1, 2]) || g s.num i = 0) &&
    (!(p ∈ [4, 5, 6, 7]) || g s.num i ≠ 0) &&
    (!(p ∈ [2, 3]) || s.flag[i - 1]!) &&
    (p ≠ 6 || n ≠ i) &&
    (!(p ∈ (if boul then [2, 5, 6] else [5, 6])) || !mem i (g s.unchecked i)) &&
    (!(p ∈ [5, 6]) || ((procs N).all fun j => mem j (g s.unchecked i) || j = i || before boul s i j)) &&
    (!(p = 6 && ((g s.pc n = 2 && !mem i (g s.unchecked n)) || g s.pc n = 3)) || g s.max n ≥ g s.num i) &&
    (!boul || !(p = 6 && g s.previous i ≠ 0 && g s.previous i ≠ g s.num n + 1 && g s.pc n ∈ [4, 5, 6, 7]) ||
      before boul s i n) &&
    (p ≠ 7 || ((procs N).all fun j => j = i || before boul s i j))

def key (s : St) : String := s!"{s.num}|{s.flag}|{s.pc}|{s.unchecked}|{s.max}|{s.nxt}|{s.previous}"

/-- Every value of one process's variables in Bakery's TypeOK (Nat as 0..maxNat). -/
def locals (N maxNat : Nat) : List (Nat × Bool × Nat × Nat × Nat × Nat) :=
  let nat := List.range (maxNat + 1)
  nat.flatMap fun num => [false, true].flatMap fun f => (List.range 9).flatMap fun pc =>
    (List.range (2 ^ N)).flatMap fun u => nat.flatMap fun m => (procs N).map fun n => (num, f, pc, u, m, n)

def tuples : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, xs => (tuples k xs).flatMap fun l => xs.map (· :: l)

def bakery (N maxNat : Nat) : Search St where
  init := (tuples N (locals N maxNat)).filterMap fun l =>
    let s : St := ⟨l.map (·.1), l.map (·.2.1), l.map (·.2.2.1), l.map (·.2.2.2.1), l.map (·.2.2.2.2.1),
      l.map (·.2.2.2.2.2), l.map fun _ => 0⟩
    if iinv false N s then some s else none
  actions := (procs N).map fun p => (s!"p({p})", step false N maxNat p)
  key := key

def boulanger (N maxNat : Nat) : Search St where
  init := [⟨(procs N).map (fun _ => 0), (procs N).map (fun _ => false), (procs N).map (fun _ => 0),
    (procs N).map (fun _ => 0), (procs N).map (fun _ => 0), (procs N).map (fun _ => 1), (procs N).map (fun _ => 0)⟩]
  actions := (procs N).map fun p => (s!"p({p})", step true N maxNat p)
  key := key

def models : List Model :=
  [Model.ofSearch "Bakery-Boulangerie" "MCBakery.tla" "MCBakery.cfg" (bakery 2 2)
    [("MutualExclusion", mutualExclusion 2), ("TypeOK", typeOK 2 2),
     ("Inv", fun s => typeOK 2 2 s && iinv false 2 s)] (deadlock := false) (manifest := some 655200)
    (note := "ISpec: the initial states are every state of TypeOK (Nat as 0..2) satisfying IInv.")]

end TlaExamples.BakeryBoulangerie
-- not included: MCBoulanger.cfg: TLC cannot parse it here (Boulanger.tla extends TLAPS) and the manifest records no count; explore of `boulanger 3 3` under StateConstraint passed 2 GB in three minutes, so `boulanger` is transliterated but not compared
