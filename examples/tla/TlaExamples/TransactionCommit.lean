import TlaExamples.Model

/-! Transliterated from specifications/transaction_commit of github.com/tlaplus/Examples (MIT licence):
TCommit.tla (TCommit.cfg), TwoPhase.tla (TwoPhase.cfg) and 2PCwithBTM.tla (2PCwithBTM.cfg, the PlusCal
translation with its `pc`). A function over the resource managers is a list indexed by them. -/

namespace TlaExamples.TransactionCommit
open LeanFM.Inductive

/-- Indices of `n` resource managers. -/
def rms (n : Nat) : List Nat := List.range n

/-! ### TCommit, RM = {r1, r2, r3} -/

structure TC where
  rmState : List String

def tcommit (n : Nat) : Search TC where
  init := [⟨List.replicate n "working"⟩]
  actions :=
    let canCommit (s : TC) := s.rmState.all (· ∈ ["prepared", "committed"])
    let notCommitted (s : TC) := s.rmState.all (· ≠ "committed")
    [("Prepare", fun s => (rms n).filterMap fun r =>
        if s.rmState[r]! = "working" then some ⟨s.rmState.set r "prepared"⟩ else none),
     ("Decide", fun s => (rms n).flatMap fun r =>
        (if s.rmState[r]! = "prepared" ∧ canCommit s then [⟨s.rmState.set r "committed"⟩] else []) ++
        (if s.rmState[r]! ∈ ["working", "prepared"] ∧ notCommitted s then [⟨s.rmState.set r "aborted"⟩]
         else []))]
  key := fun s => s!"{s.rmState}"

def tcConsistent (s : TC) : Bool :=
  !(s.rmState.any (· = "aborted") && s.rmState.any (· = "committed"))

/-! ### TwoPhase, RM = {r1, r2, r3} -/

structure TP where
  rmState : List String
  tmState : String
  tmPrepared : List Bool
  /-- `prepared[rm]`: the message [type |-> "Prepared", rm |-> rm] is in msgs. -/
  prepared : List Bool
  commitMsg : Bool
  abortMsg : Bool

def twoPhase (n : Nat) : Search TP where
  init := [⟨List.replicate n "working", "init", List.replicate n false, List.replicate n false, false, false⟩]
  actions :=
    [("TMCommit", fun s =>
        if s.tmState = "init" ∧ s.tmPrepared.all id then [{ s with tmState := "committed", commitMsg := true }]
        else []),
     ("TMAbort", fun s => if s.tmState = "init" then [{ s with tmState := "aborted", abortMsg := true }] else []),
     ("TMRcvPrepared", fun s => (rms n).filterMap fun r =>
        if s.tmState = "init" ∧ s.prepared[r]! = true then some { s with tmPrepared := s.tmPrepared.set r true }
        else none),
     ("RMPrepare", fun s => (rms n).filterMap fun r =>
        if s.rmState[r]! = "working" then
          some { s with rmState := s.rmState.set r "prepared", prepared := s.prepared.set r true }
        else none),
     ("RMChooseToAbort", fun s => (rms n).filterMap fun r =>
        if s.rmState[r]! = "working" then some { s with rmState := s.rmState.set r "aborted" } else none),
     ("RMRcvCommitMsg", fun s => (rms n).filterMap fun r =>
        if s.commitMsg then some { s with rmState := s.rmState.set r "committed" } else none),
     ("RMRcvAbortMsg", fun s => (rms n).filterMap fun r =>
        if s.abortMsg then some { s with rmState := s.rmState.set r "aborted" } else none)]
  key := fun s => s!"{s.rmState}|{s.tmState}|{s.tmPrepared}|{s.prepared}|{s.commitMsg}|{s.abortMsg}"

def tpTypeOK (s : TP) : Bool :=
  s.rmState.all (· ∈ ["working", "prepared", "committed", "aborted"]) &&
  s.tmState ∈ ["init", "committed", "aborted"]

/-! ### 2PCwithBTM, RM = {rm1, rm2, rm3}, RMMAYFAIL = TMMAYFAIL = TRUE -/

structure BTM where
  rmState : List String
  tmState : String
  /-- pc of each RM process. -/
  pcRM : List String
  /-- pc of TManager (process 0) and BTManager (process 10). -/
  pcTM : String
  pcBTM : String

def btm (n : Nat) (rmMayFail tmMayFail : Bool) : Search BTM where
  init := [⟨List.replicate n "working", "init", List.replicate n "RS", "TS", "BTS"⟩]
  actions :=
    let canCommit (s : BTM) := s.rmState.all (· = "prepared") || s.rmState.any (· = "committed")
    let canAbort (s : BTM) := s.rmState.any (· ∈ ["aborted", "failed"]) && !s.rmState.any (· = "committed")
    [("TS", fun s => if s.pcTM ≠ "TS" then [] else
        (if canCommit s then [{ s with pcTM := "TC" }] else []) ++
        (if canAbort s then [{ s with pcTM := "TA" }] else [])),
     ("TC", fun s => if s.pcTM = "TC" then [{ s with tmState := "commit", pcTM := "F1" }] else []),
     ("F1", fun s => if s.pcTM = "F1" then
        [{ s with tmState := if tmMayFail then "hidden" else s.tmState, pcTM := "Done" }] else []),
     ("TA", fun s => if s.pcTM = "TA" then [{ s with tmState := "abort", pcTM := "F2" }] else []),
     ("F2", fun s => if s.pcTM = "F2" then
        [{ s with tmState := if tmMayFail then "hidden" else s.tmState, pcTM := "Done" }] else []),
     ("BTS", fun s => if s.pcBTM ≠ "BTS" then [] else
        (if canCommit s ∧ s.tmState = "hidden" then [{ s with pcBTM := "BTC" }] else []) ++
        (if canAbort s ∧ s.tmState = "hidden" then [{ s with pcBTM := "BTA" }] else [])),
     ("BTC", fun s => if s.pcBTM = "BTC" then [{ s with tmState := "commit", pcBTM := "Done" }] else []),
     ("BTA", fun s => if s.pcBTM = "BTA" then [{ s with tmState := "abort", pcBTM := "Done" }] else []),
     ("RS", fun s => (rms n).flatMap fun r =>
        if s.pcRM[r]! ≠ "RS" then [] else
        if s.rmState[r]! ∈ ["working", "prepared"] then
          let set (v : String) : BTM := { s with rmState := s.rmState.set r v }
          (if s.rmState[r]! = "working" then [set "prepared"] else []) ++
          (if s.tmState = "commit" then [set "committed"] else []) ++
          (if s.rmState[r]! = "working" ∨ s.tmState = "abort" then [set "aborted"] else []) ++
          [if rmMayFail ∧ !s.rmState.any (· = "failed") then set "failed" else s]
        else [{ s with pcRM := s.pcRM.set r "Done" }]),
     ("Terminating", fun s =>
        if s.pcRM.all (· = "Done") ∧ s.pcTM = "Done" ∧ s.pcBTM = "Done" then [s] else [])]
  key := fun s => s!"{s.rmState}|{s.tmState}|{s.pcRM}|{s.pcTM}|{s.pcBTM}"

def btmTypeOK (s : BTM) : Bool :=
  s.rmState.all (· ∈ ["working", "prepared", "committed", "aborted", "failed"]) &&
  s.tmState ∈ ["init", "commit", "abort", "hidden"]

def btmConsistency (s : BTM) : Bool :=
  !(s.rmState.any (· = "aborted") && s.rmState.any (· = "committed"))

def models : List Model :=
  [Model.ofSearch "transaction_commit" "TCommit.tla" "TCommit.cfg" (tcommit 3)
    [("TCTypeOK", fun s => s.rmState.all (· ∈ ["working", "prepared", "committed", "aborted"])),
     ("TCConsistent", tcConsistent)] (deadlock := false) (manifest := some 34),
   Model.ofSearch "transaction_commit" "TwoPhase.tla" "TwoPhase.cfg" (twoPhase 3)
    [("TPTypeOK", tpTypeOK)] (manifest := some 288),
   Model.ofSearch "transaction_commit" "2PCwithBTM.tla" "2PCwithBTM.cfg" (btm 3 true true)
    [("TypeOK", btmTypeOK), ("Consistency", btmConsistency)] (manifest := some 1245)]

end TlaExamples.TransactionCommit

-- not included: PaxosCommit.cfg: 1321761 distinct states (manifest), too large for interpreted explore
