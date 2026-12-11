import spec.WriteRefines
import Lean.Data.Json

/-!
# The Go leader's logged steps, judged against the model

`spec/WriteRefines.lean` proves that a leader taking the model's steps refines a key-value store.
This file judges the Go code against that model, one run at a time. The Go leader logs each of its
model steps in `QuorumWrite`'s events: `Assign` (a slot given to a write), `Fsync` and a
follower's `DurableAccepted` (a durable acceptance of a slot), and `PutResult`, with the committed
prefix it answers and a digest of the listing it answers.

`checkSteps` replays those steps from the model's start. `stepEv` takes a step only when the model
allows it, and `stepEv_steps` proves each step it takes is a `Step`, so `checkSteps_reachable`
proves a run it accepts ends in a state the model reaches: everything `WriteRefines` proves of
reachable states (two durable acceptances per answered slot) holds of it. At each answer it
compares the logged digest with the digest of `listing`, whose lookups `listing_lookup` proves
equal to the model's store, so the Go code's answer is checked against the refinement mapping.

What this is: every step of a logged run checked against the model, and the theorem that such a
run is a run of the model. What it is not: a proof about every run of the Go code, which would need
a semantics of Go. A digest that agrees is evidence the listings are equal, not a proof (FNV-1a can
collide). The model covers one leader's ballot: a takeover ends the part of the run it checks, and
the answer says where.
-/

namespace PaxosKV.WriteTrace
open LeanFM.Refinement PaxosKV.WriteRefines

/-- A model step as the log records it; slots are numbered from 1, as the Go store numbers them. -/
inductive Ev where
  | assign (slot : Nat) (k : Key) (v : Val)
  | accept (slot : Nat)
  | answered (committed : Nat)
  deriving Repr

/-- The state `Step.propose` leads to. -/
def proposeTo (l : Leader) (k : Key) (v : Val) : Leader :=
  { l with log := l.log ++ [(k, v)], acks := fun i => if i = l.log.length then 0 else l.acks i }

/-- The state `Step.accept` leads to. -/
def acceptAt (l : Leader) (i : Nat) : Leader :=
  { l with acks := fun j => if j = i then l.acks i + 1 else l.acks j }

/-- The model's reachability by steps, reflexive and transitive. -/
inductive Steps : Leader → Leader → Prop
  | refl (l : Leader) : Steps l l
  | tail {l m n : Leader} : Steps l m → Step m n → Steps l n

theorem Steps.trans {a b c : Leader} (h₁ : Steps a b) (h₂ : Steps b c) : Steps a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

theorem reachable_of_steps {l l' : Leader} (h : leader.Reachable l) (hs : Steps l l') :
    leader.Reachable l' := by
  induction hs with
  | refl => exact h
  | tail _ hn ih => exact .step ih hn

/-- Answer slots one at a time until the answered prefix is `c`, each only when the model allows it. -/
def answerUpTo (l : Leader) (c : Nat) : Nat → Except String Leader
  | 0 => if l.answered = c then .ok l else .error s!"the answered prefix is {l.answered}, not {c}"
  | fuel + 1 =>
    if l.answered = c then .ok l
    else if l.answered < l.log.length ∧ 2 ≤ l.acks l.answered then
      answerUpTo { l with answered := l.answered + 1 } c fuel
    else if l.answered < l.log.length then
      .error s!"slot {l.answered + 1} is answered with {l.acks l.answered} durable acceptances; the model needs two"
    else .error s!"the answered prefix {c} passes the {l.log.length} slots assigned"

theorem answerUpTo_steps : ∀ (fuel : Nat) (l l' : Leader) (c : Nat),
    answerUpTo l c fuel = .ok l' → Steps l l' := by
  intro fuel
  induction fuel with
  | zero =>
    intro l l' c h
    simp only [answerUpTo] at h
    split at h
    · cases h; exact .refl _
    · cases h
  | succ fuel ih =>
    intro l l' c h
    simp only [answerUpTo] at h
    split at h
    · cases h; exact .refl _
    · split at h
      · rename_i hg
        exact Steps.trans (.tail (.refl _) (Step.answer l hg.1 hg.2)) (ih _ _ _ h)
      · split at h <;> cases h

/-- One logged step, taken only when the model allows it. -/
def stepEv (l : Leader) : Ev → Except String Leader
  | .assign s k v =>
    if s = l.log.length + 1 then .ok (proposeTo l k v)
    else .error s!"slot {s} is assigned after {l.log.length} slots; the model assigns slot {l.log.length + 1}"
  | .accept s =>
    if 1 ≤ s ∧ s - 1 < l.log.length ∧ l.acks (s - 1) < 3 then .ok (acceptAt l (s - 1))
    else if 1 ≤ s ∧ s - 1 < l.log.length then .error s!"slot {s} has a fourth durable acceptance; there are three replicas"
    else .error s!"slot {s} is accepted before it is assigned"
  | .answered c =>
    if l.answered ≤ c then answerUpTo l c (c - l.answered)
    else .error s!"the answered prefix goes back from {l.answered} to {c}"

/-- Every step `stepEv` takes is the model's. -/
theorem stepEv_steps {l l' : Leader} {e : Ev} (h : stepEv l e = .ok l') : Steps l l' := by
  cases e with
  | assign s k v =>
    simp only [stepEv] at h
    split at h
    · cases h; exact .tail (.refl _) (Step.propose l k v)
    · cases h
  | accept s =>
    simp only [stepEv] at h
    split at h
    · rename_i hg; cases h; exact .tail (.refl _) (Step.accept l (s - 1) hg.2.1 hg.2.2)
    · split at h <;> cases h
  | answered c =>
    simp only [stepEv] at h
    split at h
    · exact answerUpTo_steps _ _ _ _ h
    · cases h

/-- The model's start. -/
def start : Leader := { log := [], acks := fun _ => 0, answered := 0 }

/-- Replay logged steps from `l`. -/
def replay (l : Leader) : List Ev → Except String Leader
  | [] => .ok l
  | e :: es => do replay (← stepEv l e) es

theorem replay_steps : ∀ (es : List Ev) (l l' : Leader), replay l es = .ok l' → Steps l l' := by
  intro es
  induction es with
  | nil => intro l l' h; simp [replay] at h; cases h; exact .refl _
  | cons e es ih =>
    intro l l' h
    simp only [replay] at h
    cases hs : stepEv l e with
    | error _ => rw [hs] at h; cases h
    | ok m => rw [hs] at h; exact Steps.trans (stepEv_steps hs) (ih m l' h)

/-- A run the replay accepts ends in a state the model reaches; so, by `answered_is_durable`, every
answered slot has two durable acceptances. -/
theorem checkSteps_reachable {es : List Ev} {l : Leader} (h : replay start es = .ok l) :
    leader.Reachable l :=
  reachable_of_steps (.init ⟨rfl, rfl, rfl⟩) (replay_steps es start l h)

/-! ## The listing an answer carries -/

/-- The listing a list of writes builds: each key once, with the value written last. -/
def listing (ws : List (Key × Val)) : List (Key × Val) :=
  ws.foldl (fun acc w => w :: acc.filter (·.1 != w.1)) []

theorem lookup_filter_ne (acc : List (Key × Val)) (k k₀ : Key) (h : k ≠ k₀) :
    (acc.filter (·.1 != k₀)).lookup k = acc.lookup k := by
  induction acc with
  | nil => rfl
  | cons a as ih =>
    by_cases e : a.1 = k₀
    · have hk : (k == k₀) = false := by simp [h]
      simp [List.filter, e, List.lookup, hk, ih]
    · have : (a.1 != k₀) = true := by simp [e]
      simp only [List.filter, this, List.lookup]
      split <;> simp_all

theorem foldl_lookup (ws : List (Key × Val)) (acc : List (Key × Val)) (st : Store)
    (h : ∀ k, acc.lookup k = st k) (k : Key) :
    (ws.foldl (fun acc w => w :: acc.filter (·.1 != w.1)) acc).lookup k =
      (ws.foldl (fun st w => put st w.1 w.2) st) k := by
  induction ws generalizing acc st with
  | nil => exact h k
  | cons w ws ih =>
    apply ih
    intro k'
    by_cases e : k' = w.1
    · subst e; simp [List.lookup, put]
    · have : (k' == w.1) = false := by simp [e]
      simp [List.lookup, this, put, e, lookup_filter_ne _ _ _ e, h]

/-- The listing's lookups are the model's store: the digest compared is a digest of the mapping's
abstract state. -/
theorem listing_lookup (ws : List (Key × Val)) (k : Key) : (listing ws).lookup k = build ws k :=
  foldl_lookup ws [] _ (fun _ => rfl) k

/-- FNV-1a, 64 bits, over UTF-8 bytes, as the Go leader computes it. -/
def fnv (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-- Sixteen lowercase hex digits. -/
def hex16 (x : UInt64) : String :=
  let d := Nat.toDigits 16 x.toNat
  String.ofList (List.replicate (16 - d.length) '0' ++ d)

/-- The digest of a listing: its entries sorted by key, each written as the byte length of the key,
a colon, the key, the byte length of the value, a colon, the value. -/
def digest (ls : List (Key × Val)) : String :=
  let sorted := ls.mergeSort (fun a b => a.1 < b.1 || a.1 == b.1)
  hex16 (fnv (String.join (sorted.map fun (k, v) =>
    s!"{k.utf8ByteSize}:{k}{v.utf8ByteSize}:{v}")))

-- the digest of the empty listing and of one write, the values Go's test checks too
#guard digest [] == "cbf29ce484222325"
#guard digest [("k", "v")] == hex16 (fnv "1:k1:v")
#guard digest (listing [("a", "1"), ("b", "2"), ("a", "3")]) == digest [("b", "2"), ("a", "3")]

/-! ## Reading the log -/

/-- A field as a natural number, logged as a number or as a decimal string. -/
def natField (j : Lean.Json) (k : String) : Option Nat :=
  match j.getObjValD k with
  | .num n => if n.exponent = 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | .str s => s.toNat?
  | _ => none

def strField (j : Lean.Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-- What one logged event is to the model: a step, an answer to compare, a new ballot, or nothing. -/
inductive Logged where
  | step (e : Ev)
  | answer (committed : Nat) (digest : String)
  | ballot (b : Nat) (e : Ev)
  | skip

def classify (j : Lean.Json) : Except String Logged := do
  if strField j "protocol" != "QuorumWrite" then return .skip
  let f := j.getObjValD "fields"
  let need (k : String) : Except String Nat := match natField f k with
    | some n => .ok n
    | none => .error s!"event {strField j "id"} ({strField j "label"}) has no {k}"
  match strField j "label" with
  | "Assign" => return .ballot (← need "ballot") (.assign (← need "slot") (strField f "key") (strField f "value"))
  | "Fsync" => return .step (.accept (← need "slot"))
  | "DurableAccepted" => return .step (.accept (← need "slot"))
  | "PutResult" => return .answer (← need "committed") (strField f "store")
  | _ => return .skip

/-- What a check found. -/
structure Report where
  steps : Nat := 0
  answers : Nat := 0
  ballot : Option Nat := none
  stoppedAt : Option String := none
  leader : Leader := start

/-- Replay every logged step of the first leader's ballot, comparing each answer's digest with the
model's; stop at the first event of another ballot. -/
def check (lines : List String) : Except String Report := do
  let mut r : Report := {}
  for line in lines do
    if line.trimAscii.isEmpty then continue
    let j ← Lean.Json.parse line
    let id := strField j "id"
    let take (r : Report) (e : Ev) : Except String Report := do
      match stepEv r.leader e with
      | .ok l => pure { r with leader := l, steps := r.steps + 1 }
      | .error why => throw s!"event {id}: {why}"
    match ← classify j with
    | .skip => pure ()
    | .step e => r ← take r e
    | .ballot b e =>
      match r.ballot with
      | some b₀ => if b₀ != b then return { r with stoppedAt := some id } else r ← take r e
      | none => r ← take { r with ballot := some b } e
    | .answer c d =>
      r ← take r (.answered c)
      let want := digest (listing (r.leader.log.take r.leader.answered))
      if want != d then throw s!"event {id}: the answer's listing has digest {d}; the model's store after {c} slots has {want}"
      r := { r with answers := r.answers + 1 }
  return r

/-! ## The judge on small logs: a good run, and the three ways out of the model it must catch -/

def ev (label : String) (fields : String) : String :=
  "{\"type\":\"leanFM\",\"id\":\"" ++ label ++ "\",\"protocol\":\"QuorumWrite\",\"label\":\"" ++ label ++ "\",\"fields\":{" ++ fields ++ "}}"

def assignK := ev "Assign" "\"slot\":\"1\",\"key\":\"k\",\"value\":\"v\",\"ballot\":\"7\""
def fsync1 := ev "Fsync" "\"slot\":\"1\""
def durable1 := ev "DurableAccepted" "\"slot\":\"1\",\"ballot\":\"7\""
def result (store : String) := ev "PutResult" ("\"requestId\":\"w\",\"success\":true,\"slot\":\"1\",\"committed\":\"1\",\"store\":\"" ++ store ++ "\"")
def kv := digest [("k", "v")]

def verdict (lines : List String) : String := match check lines with
  | .ok r => s!"ok {r.steps} {r.answers}"
  | .error e => e

#guard verdict [assignK, fsync1, durable1, result kv] == "ok 4 1"
-- an answer after one durable acceptance
#guard verdict [assignK, fsync1, result kv] == "event PutResult: slot 1 is answered with 1 durable acceptances; the model needs two"
-- an answer whose listing is not the model's store
#guard (verdict [assignK, fsync1, durable1, result (digest [("k", "w")])]).startsWith "event PutResult: the answer's listing has digest"
-- a fourth acceptance of a slot
#guard verdict [assignK, fsync1, durable1, durable1, durable1] == "event DurableAccepted: slot 1 has a fourth durable acceptance; there are three replicas"
-- an acceptance of a slot never assigned, and a slot assigned out of order
#guard verdict [fsync1] == "event Fsync: slot 1 is accepted before it is assigned"
#guard verdict [ev "Assign" "\"slot\":\"2\",\"key\":\"k\",\"value\":\"v\",\"ballot\":\"7\""] == "event Assign: slot 2 is assigned after 0 slots; the model assigns slot 1"
-- another ballot ends what is checked
#guard match check [assignK, fsync1, durable1, result kv, ev "Assign" "\"slot\":\"2\",\"key\":\"k\",\"value\":\"v\",\"ballot\":\"8\""] with
  | .ok r => r.stoppedAt == some "Assign" && r.answers == 1 | .error _ => false

end PaxosKV.WriteTrace

open PaxosKV.WriteTrace in
def main (args : List String) : IO UInt32 := do
  let some path := args.head? | IO.eprintln "usage: WriteTrace <events.log>"; return 2
  let lines := (← IO.FS.readFile path).splitOn "\n"
  match check lines with
  | .error e => IO.eprintln s!"FAILED: the Go leader left the model: {e}"; return 1
  | .ok r =>
    let scope := match r.stoppedAt with
      | some id => s!"; checked up to event {id}, where another ballot begins (the model covers one leader)"
      | none => ""
    if r.answers == 0 then IO.eprintln "FAILED: the log has no answered write to check"; return 1
    IO.println (s!"ok: {r.steps} logged steps of the Go leader are steps of the model and its {r.answers} answers carry the model's store " ++
      s!"({r.leader.log.length} slots assigned, {r.leader.answered} answered){scope}. Tested on this run, not proved for every run.")
    return 0
