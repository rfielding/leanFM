import TlaExamples.Model

/-! Transliterated from specifications/locks_auxiliary_vars of github.com/tlaplus/Examples (MIT licence):
Lock.tla (the PlusCal lock of two processes), Peterson.tla (Peterson's algorithm), and LockHS.tla, the
lock with the history variable h_turn and the stuttering variable s of Stuttering.tla (two stuttering
steps after each l1). Processes 1..2 are the list indices 0 and 1. -/

namespace TlaExamples.LocksAuxiliaryVars
open LeanFM.Inductive

/-- The two processes, as list indices (process p of the TLA+ is index p - 1). -/
def procs : List Nat := [0, 1]

def other (p : Nat) : Nat := 1 - p

/-! ## Lock -/

structure Lock where
  pc : List String
  lock : Nat

def lockStep (s : Lock) (p : Nat) : List Lock :=
  match s.pc[p]! with
  | "l0" => [{ s with pc := s.pc.set p "l1" }]
  | "l1" => if s.lock = 1 then [{ pc := s.pc.set p "cs", lock := 0 }] else []
  | "cs" => [{ s with pc := s.pc.set p "l2" }]
  | "l2" => [{ pc := s.pc.set p "l0", lock := 1 }]
  | _ => []

def lockSpec : Search Lock where
  init := [⟨["l0", "l0"], 1⟩]
  actions := [("proc", fun s => procs.flatMap (lockStep s))]
  key := fun s => s!"{s.pc},{s.lock}"

def lockcs (pc : List String) (i : Nat) : Bool := pc[i]! = "cs" || pc[i]! = "l2"

def lockTypeOK (s : Lock) : Bool :=
  (s.lock = 0 || s.lock = 1) && s.pc.all (· ∈ ["l0", "l1", "cs", "l2"])

def lockInv (pc : List String) (lock : Nat) : Bool :=
  procs.all (fun i => procs.all fun j => i = j || !(lockcs pc i && lockcs pc j)) &&
  (!(procs.any (lockcs pc)) || lock = 0)

/-! ## Peterson -/

structure Peterson where
  pc : List String
  c : List Bool
  /-- 1 or 2, as in the TLA+. -/
  turn : Nat

def petersonStep (s : Peterson) (p : Nat) : List Peterson :=
  match s.pc[p]! with
  | "a0" => [{ s with pc := s.pc.set p "a1" }]
  | "a1" => [{ s with pc := s.pc.set p "a2", c := s.c.set p true }]
  | "a2" => [{ s with pc := s.pc.set p "a3", turn := other p + 1 }]
  | "a3" => if !s.c[other p]! || s.turn = p + 1 then [{ s with pc := s.pc.set p "cs" }] else []
  | "cs" => [{ s with pc := s.pc.set p "a4" }]
  | "a4" => [{ s with pc := s.pc.set p "a0", c := s.c.set p false }]
  | _ => []

def petersonSpec : Search Peterson where
  init := [⟨["a0", "a0"], [false, false], 1⟩]
  actions := [("proc", fun s => procs.flatMap (petersonStep s))]
  key := fun s => s!"{s.pc},{s.c},{s.turn}"

def petersonTypeOK (s : Peterson) : Bool :=
  (s.turn = 1 || s.turn = 2) && s.pc.all (· ∈ ["a0", "a1", "a2", "a3", "cs", "a4"])

def petersonInv (s : Peterson) : Bool :=
  let lcs := fun i => s.pc[i]! = "cs" || s.pc[i]! = "a4"
  procs.all (fun p => s.c[p]! = (s.pc[p]! ∈ ["a2", "a3", "cs", "a4"])) &&
  procs.all (fun p => !lcs p || s.turn = p + 1 || s.pc[other p]! ∈ ["a0", "a1", "a2"]) &&
  procs.all (fun i => procs.all fun j => i = j || !(lcs i && lcs j))

/-! ## LockHS -/

structure LockHS where
  pc : List String
  lock : Nat
  /-- 1 or 2, as in the TLA+. -/
  hTurn : Nat
  /-- `none` is top; `some (ctxt, val)` the record [id |-> "l1", ctxt |-> ctxt, val |-> val]
  (ctxt the list index of the process). -/
  st : Option (Nat × Nat)

/-- NoStutter(NoHistoryChange(A)) for the lock's actions other than l1. -/
def noStutter (s : LockHS) (p : Nat) : List LockHS :=
  if s.st.isSome then [] else
  let l : Lock := ⟨s.pc, s.lock⟩
  if s.pc[p]! = "l1" then [] else
  (lockStep l p).map fun t => { s with pc := t.pc, lock := t.lock }

/-- l1HS(self): PostStutter(l1(self), "l1", self, 1, 2, LAMBDA j : j-1) with the history update. -/
def l1HS (s : LockHS) (p : Nat) : List LockHS :=
  let hist := fun (st' : Option (Nat × Nat)) =>
    match st' with
    | some (_, 1) => other p + 1
    | _ => s.hTurn
  match s.st with
  | none =>
    if s.pc[p]! = "l1" && s.lock = 1 then
      let st' := some (p, 2)
      [{ pc := s.pc.set p "cs", lock := 0, st := st', hTurn := hist st' }]
    else []
  | some (ctxt, val) =>
    if ctxt = p then
      let st' := if val = 1 then none else some (ctxt, val - 1)
      [{ s with st := st', hTurn := hist st' }]
    else []

def lockHSSpec : Search LockHS where
  init := [⟨["l0", "l0"], 1, 1, none⟩]
  actions := [("procHS", fun s => procs.flatMap fun p => noStutter s p ++ l1HS s p)]
  key := fun s => s!"{s.pc},{s.lock},{s.hTurn},{s.st}"

def typeOKHS (s : LockHS) : Bool :=
  lockTypeOK ⟨s.pc, s.lock⟩ && (s.hTurn = 1 || s.hTurn = 2) &&
  match s.st with
  | none => true
  | some (c, v) => c ≤ 1 && (v = 1 || v = 2)

def invHS (s : LockHS) : Bool :=
  procs.all (fun p => match s.st with
    | some (c, _) => c ≠ p || s.pc[p]! = "cs"
    | none => true) &&
  procs.all fun p =>
    let lhs := s.pc[p]! = "l2" || (s.pc[p]! = "cs" && s.st.isNone) ||
      (match s.st with | some (c, v) => c = p && v = 1 | none => false)
    !lhs || s.hTurn = other p + 1

def models : List Model :=
  [Model.ofSearch "locks_auxiliary_vars" "Lock.tla" "Lock.cfg" lockSpec
    [("TypeOK", lockTypeOK), ("LockInv", fun s => lockInv s.pc s.lock)] (manifest := some 12),
   Model.ofSearch "locks_auxiliary_vars" "LockHS.tla" "LockHS.cfg" lockHSSpec
    [("TypeOKHS", typeOKHS), ("InvHS", invHS), ("LockInv", fun s => lockInv s.pc s.lock)]
    (manifest := some 28) (note := "PROPERTIES Spec and PSpec (temporal) are not checked"),
   Model.ofSearch "locks_auxiliary_vars" "Peterson.tla" "Peterson.cfg" petersonSpec
    [("TypeOK", petersonTypeOK), ("Inv", petersonInv)] (manifest := some 42)
    (note := "PROPERTY LSpec (temporal) is not checked")]

end TlaExamples.LocksAuxiliaryVars
