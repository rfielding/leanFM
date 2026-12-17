import TlaExamples.Model

/-! Transliterated from specifications/byihive of github.com/tlaplus/Examples (MIT licence):
VoucherLifeCycle.tla with V = {v1, v2, v3}, and VoucherIssue.tla, VoucherCancel.tla,
VoucherRedeem.tla and VoucherTransfer.tla with three vouchers and three parties on each side.
The four two-phase-commit modules share one shape and are written once, `twoPhase`: a party on side
A (holders, or source holders) and on side B (issuers, collectors, destination holders) is 0 in its
initial state, 1 prepared, 2 committed (holding, cancelled, redeemed, transferred) and 3 aborted; a
voucher is 0 in its state before the commit and 1 after (`vState` and `vlcState` move together). -/

namespace TlaExamples.Byihive
open LeanFM.Inductive

/-! ## VoucherLifeCycle: 0 phantom/init, 1 valid/working, 2 redeemed/done, 3 cancelled/done -/

structure LC where
  vState : List Nat
  vlcState : List Nat

def lifeCycle (nV : Nat) : Search LC where
  init := [⟨List.replicate nV 0, List.replicate nV 0⟩]
  actions :=
    [("Issue", fun s => (List.range nV).filterMap fun v =>
        if s.vState[v]! = 0 && s.vlcState[v]! = 0 then some ⟨s.vState.set v 1, s.vlcState.set v 1⟩ else none),
     ("Redeem", fun s => (List.range nV).filterMap fun v =>
        if s.vState[v]! = 1 && s.vlcState[v]! = 1 then some ⟨s.vState.set v 2, s.vlcState.set v 2⟩ else none),
     ("Transfer", fun s => (List.range nV).filterMap fun v => if s.vState[v]! = 1 then some s else none),
     ("Cancel", fun s => (List.range nV).filterMap fun v =>
        if s.vState[v]! = 1 && s.vlcState[v]! = 1 then some ⟨s.vState.set v 3, s.vlcState.set v 2⟩ else none)]
  key := fun s => s!"{s.vState}{s.vlcState}"

def vTypeOK (s : LC) : Bool := s.vState.all (· ≤ 3) && s.vlcState.all (· ≤ 2)

def vConsistent (s : LC) : Bool :=
  (List.range s.vState.length).all fun v =>
    let st := s.vState[v]!
    let lc := s.vlcState[v]!
    (lc = 2 && (st = 2 || st = 3)) || (lc = 0 && st = 0) || (lc = 1 && st = 1)

/-! ## The two-phase-commit modules -/

structure St where
  vState : List Nat
  vlcState : List Nat
  aState : List Nat
  bState : List Nat
  vtpDone : Bool
  /-- `vtp?Prepared` over A's parties then B's. -/
  prepared : List Bool
  /-- The "Prepared" messages sent by A's parties and by B's. -/
  msgA : List Bool
  msgB : List Bool
  /-- The commit message ("Issue", "Cancel", "Redeem" or "Transfer") and "Abort". -/
  msgCommit : Bool
  msgAbort : Bool

/-- `changesVoucher`: the commit moves the voucher on (false for VoucherTransfer, whose vouchers stay
valid and working). -/
def twoPhase (nV n : Nat) (changesVoucher : Bool) : Search St where
  init := [⟨List.replicate nV 0, List.replicate nV 0, List.replicate n 0, List.replicate n 0, false,
            List.replicate (2 * n) false, List.replicate n false, List.replicate n false, false, false⟩]
  actions :=
    let vInit := fun (s : St) => s.vState.all (· = 0) && s.vlcState.all (· = 0)
    [("VTPCommit", fun s => (List.range nV).filterMap fun v =>
        if s.vState[v]! = 0 && s.vlcState[v]! = 0 && !s.vtpDone && s.prepared.all id then
          some { s with vtpDone := true, msgCommit := true,
                        vState := if changesVoucher then s.vState.set v 1 else s.vState,
                        vlcState := if changesVoucher then s.vlcState.set v 1 else s.vlcState }
        else none),
     ("VTPAbort", fun s => (List.range nV).filterMap fun v =>
        if s.vState[v]! = 0 && s.vlcState[v]! = 0 && !s.vtpDone then
          some { s with vtpDone := true, msgAbort := true }
        else none),
     -- VTPRcvPrepared(h, i) for h, i in A ∪ B: only an A party sends the first message and only a B
     -- party the second
     ("VTPRcvPrepared", fun s => (List.range n).flatMap fun h => (List.range n).filterMap fun i =>
        if vInit s && !s.vtpDone && s.msgA[h]! && s.msgB[i]! then
          some { s with prepared := (s.prepared.set h true).set (n + i) true }
        else none),
     ("APrepare", fun s => (List.range n).filterMap fun h =>
        if vInit s && s.aState[h]! = 0 then
          some { s with aState := s.aState.set h 1, msgA := s.msgA.set h true } else none),
     ("AChooseToAbort", fun s => (List.range n).filterMap fun h =>
        if vInit s && s.aState[h]! = 0 then some { s with aState := s.aState.set h 3 } else none),
     ("ARcvAbortMsg", fun s => (List.range n).filterMap fun h =>
        if vInit s && s.aState[h]! = 0 && s.msgAbort then some { s with aState := s.aState.set h 3 }
        else none),
     ("ARcvCommitMsg", fun s => (List.range n).filterMap fun h =>
        if s.aState[h]! = 0 && s.msgCommit then some { s with aState := s.aState.set h 2 } else none),
     ("BPrepare", fun s => (List.range n).filterMap fun i =>
        if vInit s && s.bState[i]! = 0 then
          some { s with bState := s.bState.set i 1, msgB := s.msgB.set i true } else none),
     ("BChooseToAbort", fun s => (List.range n).filterMap fun i =>
        if vInit s && s.bState[i]! = 0 then some { s with bState := s.bState.set i 3 } else none),
     ("BRcvAbortMsg", fun s => (List.range n).filterMap fun i =>
        if vInit s && s.bState[i]! = 0 && s.msgAbort then some { s with bState := s.bState.set i 3 }
        else none),
     ("BRcvCommitMsg", fun s => (List.range n).filterMap fun i =>
        if s.bState[i]! = 0 && s.msgCommit then some { s with bState := s.bState.set i 2 } else none)]
  key := fun s =>
    s!"{s.vState}{s.vlcState}{s.aState}{s.bState}{s.vtpDone}{s.prepared}{s.msgA}{s.msgB}{s.msgCommit}{s.msgAbort}"

def vtpTypeOK (s : St) : Bool :=
  s.vState.all (· ≤ 1) && s.vlcState.all (· ≤ 1) && s.aState.all (· ≤ 3) && s.bState.all (· ≤ 3)

def vtpConsistent (s : St) : Bool :=
  s.aState.all fun a => s.bState.all fun b => !(a = 2 && b = 3) && !(a = 3 && b = 2)

def tp (module : String) (changesVoucher : Bool) (states : Nat) (note := "") : Model :=
  Model.ofSearch "byihive" s!"{module}.tla" s!"{module}.cfg" (twoPhase 3 3 changesVoucher)
    [("VTPTypeOK", vtpTypeOK), ("VTPConsistent", vtpConsistent)] (deadlock := false)
    (manifest := some states) (note := note)

def models : List Model :=
  [tp "VoucherCancel" true 4199,
   tp "VoucherIssue" true 4199 (note := "PROPERTY VSpec (refinement) is temporal and not checked by explore."),
   Model.ofSearch "byihive" "VoucherLifeCycle.tla" "VoucherLifeCycle.cfg" (lifeCycle 3)
    [("VTypeOK", vTypeOK), ("VConsistent", vConsistent)] (deadlock := false) (manifest := some 64),
   tp "VoucherRedeem" true 4199,
   tp "VoucherTransfer" false 4197]

end TlaExamples.Byihive
