import TlaExamples.Tcp
import LeanFM.InductiveTactic

/-! # TCP: `TypeOK` of every reachable state

`MCtcp.cfg` checks `TypeOK` and `Inv` (when both networks are empty, both peers are `ESTABLISHED`
or neither is) with two peers, under its ACTION_CONSTRAINT and the NoRetransmission constraint.
`TypeOK` is proved here for every reachable state of the search *without* those constraints, so it
covers the model's states too. It is inductive as it stands: every action sets a connection state to
a literal from the eleven, and changes a queue only by taking from its front (`tail`, `drop 2`) or
appending a literal message kind; one lemma per queue operation (`netOK_*`) and one for a receive
(`recv_ok`) close every action.

`Inv` is not proved: it is not inductive, and a strengthening must describe, for each pair of
connection states, which queue contents can go with it (the handshake and the close as the two
peers see them), under the constraints; that was not attempted. -/

namespace TlaExamples.Proofs.Tcp
set_option linter.unusedSimpArgs false
open LeanFM.Inductive TlaExamples.Tcp

def msgKinds : List String := ["SYN", "SYN,ACK", "ACK", "RST", "FIN", "ACKofFIN"]

/-- Every queue is made of message kinds. -/
def NetOK (net : List (List String)) : Prop := ∀ q ∈ net, ∀ m ∈ q, m ∈ msgKinds
/-- Every connection state is one of the eleven. -/
def CsOK (cs : List String) : Prop := ∀ x ∈ cs, x ∈ states

theorem netOK_get {net : List (List String)} (h : NetOK net) (i : Nat) : ∀ m ∈ net[i]!, m ∈ msgKinds := by
  intro m hm
  by_cases hi : i < net.length
  · have e : net[i]! = net[i] := by simp [hi]
    rw [e] at hm; exact h _ (List.getElem_mem hi) m hm
  · simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hm
    exact absurd hm List.not_mem_nil

theorem netOK_set {net : List (List String)} (h : NetOK net) (i : Nat) {q : List String}
    (hq : ∀ m ∈ q, m ∈ msgKinds) : NetOK (net.set i q) := fun q' hq' m hm => by
  rcases List.mem_or_eq_of_mem_set hq' with h' | rfl
  · exact h q' h' m hm
  · exact hq m hm

theorem netOK_tail {net : List (List String)} (h : NetOK net) (i : Nat) : NetOK (net.set i net[i]!.tail) :=
  netOK_set h i fun m hm => netOK_get h i m (List.mem_of_mem_tail hm)

theorem netOK_drop {net : List (List String)} (h : NetOK net) (i : Nat) : NetOK (net.set i (net[i]!.drop 2)) :=
  netOK_set h i fun m hm => netOK_get h i m (List.mem_of_mem_drop hm)

theorem netOK_append {net : List (List String)} (h : NetOK net) (i : Nat) (a : String) (ha : a ∈ msgKinds) :
    NetOK (net.set i (net[i]! ++ [a])) :=
  netOK_set h i fun m hm => by
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact netOK_get h i m hm
    · exact ha

theorem csOK_set {cs : List String} (h : CsOK cs) (i : Nat) (c : String) (hc : c ∈ states) : CsOK (cs.set i c) :=
  fun x hx => by
    rcases List.mem_or_eq_of_mem_set hx with h' | rfl
    · exact h x h'
    · exact hc

/-- A receive keeps both parts of `TypeOK`. -/
theorem recv_ok (s : St) (hn : NetOK s.network) (hc : CsOK s.connstate) (l r : Nat) (m : String)
    (ans : Option String) (hans : ∀ a, ans = some a → a ∈ msgKinds) (c : String) (hcs : c ∈ states) :
    ∀ t ∈ recv s l r m ans c, NetOK t.network ∧ CsOK t.connstate := by
  intro t ht
  simp only [recv] at ht
  split at ht
  · simp only [List.mem_singleton] at ht; subst ht
    refine ⟨?_, csOK_set hc l c hcs⟩
    cases ans with
    | none => exact netOK_tail hn l
    | some a => exact netOK_append (netOK_tail hn l) r a (hans a rfl)
  · simp at ht

theorem step_ok : ∀ a ∈ spec.actions, ∀ s, (NetOK s.network ∧ CsOK s.connstate) →
    ∀ t ∈ a.2 s, NetOK t.network ∧ CsOK t.connstate := by
  intro a ha s ⟨hn, hc⟩ t ht
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [act, pairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ht <;>
    (try simp only [userClose] at ht)
  all_goals (try simp only [List.mem_append] at ht)
  all_goals
    repeat' (first | (rcases (ht : _ ∨ _) with ht | ht) | (rw [List.mem_append] at ht) | (split at ht))
  all_goals first
    | (simp at ht; done)
    | exact recv_ok s hn hc _ _ _ _ (by simp [msgKinds]) _ (by simp [states]) t ht
    | (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at ht
       rcases ht with rfl | rfl <;> skip)
    | skip
  all_goals (try simp only [append, setCs]) ; refine ⟨?_, ?_⟩
  all_goals first
    | exact hn
    | exact hc
    | exact csOK_set hc _ _ (by simp [states])
    | exact netOK_append hn _ _ (by simp [msgKinds])
    | exact netOK_tail hn _
    | exact netOK_append (netOK_drop hn _) _ _ (by simp [msgKinds])
    | (split <;> first | exact hn | exact netOK_append hn _ _ (by simp [msgKinds]))

/-- `TypeOK` of `MCtcp.cfg` (two peers) in every reachable state of `spec`, with or without the
config's constraints. (`Inv`, the config's other invariant, is not proved.) -/
theorem MCtcp_TypeOK : ∀ s, spec.toSpec.Reachable s → typeOK s = true := by
  intro s hs
  obtain ⟨hn, hc⟩ := invariant spec (fun s => NetOK s.network ∧ CsOK s.connstate)
    (fun s hs => by
      simp only [spec, peers, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      obtain ⟨n, rfl | rfl, rfl⟩ := hs <;> simp [NetOK, CsOK, msgKinds, states])
    step_ok s hs
  simp only [typeOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun x hx => by simpa [states] using hc x hx, fun q hq m hm => by simpa [msgKinds] using hn q hq m hm⟩

/-- info: 'TlaExamples.Proofs.Tcp.MCtcp_TypeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCtcp_TypeOK

end TlaExamples.Proofs.Tcp
