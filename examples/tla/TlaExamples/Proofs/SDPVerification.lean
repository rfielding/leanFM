import TlaExamples.SDPVerification

/-! # SDPVerification: the fixed single packet authorization admits only the user

`SDP_Attack_New_Solution_Spec/MC.cfg` (the fixed protocol, `spec true`; TLC lists 2,881 states)
checks `SPASafeLaw` (every session the SDP server accepts came from the user) and
`DataAccessSafeLaw` (no attacker TCP link is ever established). Both are proved here for every
reachable state of that model. The constants are those `MC.tla` fixes; the protocol has no
parameter to generalize. `SDP_Attack_Spec/MC.cfg` (the attacked protocol) is a violation model and
is not proved.

Neither law is inductive alone. The strengthening `Inv` pins the whole authorization exchange: the
user sends one message `u0` (at time 0), the attacker can only replay it (`r0`, same time stamp) or
spoof it (`s1`, time stamp moved on, HMAC kept), so the channel holds one of six lists; the server
accepts `u0` once, rejects `r0` as a replay because `u0` is already in `SDPSucSession` (`replay`),
and rejects `s1` because the HMAC covers the time stamp. So every firewall rule opens source port
1025, the user's (`rules`), every attacker packet has a source port of at least 2024 (`data`), no
attacker packet passes `match4` and reaches the server (`server`), the server never answers the
attacker (`achan`), and no attacker link is established (`alinks`). The proof is by cases on the
message at the head of the channel and the state of the attacker's knowledge, with each guard on
the three concrete messages decided by computation. -/

namespace TlaExamples.Proofs.SDPVerification
open LeanFM.Inductive TlaExamples.SDPVerification

/-- The one authorization message the user ever sends (UsrConnectServerEnhance, at time 0). -/
def u0 : Auth :=
  let m : Auth := ⟨clientIP, userBase + 0, sdpIP, sdpPort, clientID, 0,
    some (enc clientIP key, enc (userBase + 0 + 1) key), enc svrIP key, enc svrPort key, 0, true⟩
  { m with hmac := hmacOf true m key }
/-- The attacker's replay of it. -/
def r0 : Auth := { u0 with tstamp := u0.tstamp + 0, user := false }
/-- The attacker's spoof: the time stamp moved on, the HMAC kept. -/
def s1 : Auth := { u0 with tstamp := u0.tstamp + 1, user := false }

/-- The user's HMAC checks. -/
example : hmacOf true u0 key = u0.hmac := by decide
/-- The spoof's does not: the HMAC covers the time stamp. -/
example : hmacOf true s1 key ≠ s1.hmac := by decide
/-- The rule the server writes for the user opens source port 1025, never an attacker's port. -/
example : enc (enc (userBase + 0 + 1) key) key = 1025 := by decide

theorem u0_r0 : (u0 = r0) = False := by decide
theorem u0_s1 : (u0 = s1) = False := by decide
theorem r0_s1 : (r0 = s1) = False := by decide

/-- The strengthening: what the authorization channel, the successful sessions, the attacker's
knowledge, the firewall's rules and the links can hold. -/
structure Inv (s : St) : Prop where
  start : s.uState = 0 → s.uTstamp = 0 ∧ s.AuthChannel = [] ∧ s.SDPSucSession = [] ∧ s.AuthKnowledge = [] ∧ s.CapAuthMsg = []
  chan : s.AuthChannel = [] ∨ s.AuthChannel = [u0] ∨ s.AuthChannel = [u0, r0] ∨ s.AuthChannel = [u0, s1] ∨
    s.AuthChannel = [r0] ∨ s.AuthChannel = [s1]
  suc : s.SDPSucSession = [] ∨ s.SDPSucSession = [u0]
  replay : s.AuthChannel = [r0] → s.SDPSucSession = [u0]
  fresh : s.AuthChannel.head? = some u0 → s.SDPSucSession = []
  know : s.AuthKnowledge = [] ∨ (s.AuthKnowledge = [u0] ∧ (s.AuthChannel = [u0] ∨ (s.AuthChannel = [] ∧ s.SDPSucSession = [u0])))
  cap : s.CapAuthMsg = [] → s.AuthKnowledge = [] ∧ (s.AuthChannel = [] ∨ s.AuthChannel = [u0])
  capv : s.CapAuthMsg = [] ∨ s.CapAuthMsg = [u0]
  rules : ∀ r ∈ s.FwCtlChannel ++ s.AclRuleSet, r.sPort = 1025
  data : ∀ p ∈ s.FwDataChannel, p.user = false → 2024 ≤ p.sPort
  server : ∀ p ∈ s.sChannel, p.user = true
  achan : s.aChannel = []
  alinks : ∀ l ∈ s.aTCPLinkSet, l.established = false

theorem mem_ins {α : Type} [DecidableEq α] {x y : α} {l : List α} : x ∈ ins y l ↔ x ∈ l ∨ x = y := by
  unfold ins; split <;> simp_all <;> constructor <;> (try intro h) <;> (try rcases h with h | rfl) <;> simp_all

set_option hygiene false in
/-- The closing steps every action shares: take the step apart, then close each field of `Inv` from
the same field before (unchanged), by computation on the three messages, or by `simp_all`. -/
macro "inv_finish" : tactic => `(tactic| (
  all_goals try simp only at ht
  all_goals repeat' (first | split at ht | (obtain ⟨_, _⟩ := ht))
  all_goals try simp only [List.mem_singleton, List.not_mem_nil, List.mem_map, List.mem_filter] at ht
  all_goals (try subst ht); (try (obtain ⟨_, ht⟩ := ht; subst ht))
  all_goals constructor
  all_goals try first | with_reducible rfl | assumption
  all_goals try (simp only [List.mem_append, List.mem_singleton]; intro x hx; first | (rcases hx with hx | rfl <;> simp_all) | simp_all)
  all_goals try ((try simp only [List.nil_append, List.cons_append]); decide)
  all_goals try (simp_all [u0_r0, u0_s1, r0_s1, ackOf, mem_ins, attackerBase]; done)
  all_goals try (simp_all [u0_r0, u0_s1, r0_s1, ackOf, mem_ins, attackerBase]; omega)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Every action keeps `Inv`. -/
theorem inv_step : ∀ a ∈ (spec true).actions, ∀ s, Inv s → ∀ t ∈ a.2 s, Inv t := by
  intro a ha s hs t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [spec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ite_true] at ha
  rcases ha with ((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · -- UsrConnectServerEnhance: the user's one message, at time 0
    simp only at ht
    split at ht
    · next hg =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨e1, e2, e3, e4, e5⟩ := h1 hg.1
      simp only [List.mem_singleton] at ht; subst ht
      rw [e1, e2]
      constructor
      all_goals simp only [List.nil_append]
      all_goals try first | rfl | assumption | decide
      all_goals try (intro h; exact absurd h (by decide))
      all_goals try (simp_all; done)
      · exact fun _ => ⟨e4, Or.inr (by decide)⟩
      · intro p hp hu
        rcases List.mem_append.mp hp with hp | hp
        · exact h10 p hp hu
        · simp only [List.mem_singleton] at hp; subst hp; cases hu
    · simp at ht
  · inv_finish -- UsrReConnectServer
  · inv_finish -- UsrRcvSynAck
  · -- SDPSvrProcSpaAuthEx: which message is at the head, and whether the user's was accepted
    rcases h2 with e | e | e | e | e | e <;> rcases h3 with e3 | e3 <;> simp only [e, e3] at ht h4 h5 h6 h7 <;>
      rcases h8 with e8 | e8 <;> simp only [e8] at ht h7 <;>
      rcases h6 with e6 | ⟨e6, _⟩ <;> simp only [e6] at ht h7
    all_goals try simp only at ht
    all_goals repeat' (first | split at ht | (obtain ⟨_, _⟩ := ht))
    all_goals try (rename_i h; exact (h _ _ rfl rfl).elim)
    all_goals try (exfalso; simp at h4; done)
    all_goals try (exfalso; simp at h5; done)
    all_goals try (exfalso; simp at h6; done)
    all_goals try (exfalso; simp at h7; done)
    all_goals try (rename_i h; exact absurd h (by decide))
    all_goals try (rename_i h _; exact absurd h (by decide))
    all_goals try (rename_i h _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _ _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _ _ _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _ _ _ _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _ _ _ _ _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _ _ _ _ _ _ _; exact absurd h (by decide))
    all_goals try (rename_i h _ _ _ _ _ _ _ _ _ _; exact absurd h (by decide))
    all_goals try (rename_i hc; first | have hc' : _ = some (enc clientIP key, enc 1025 key) := hc.symm.trans (rfl : u0.cli = _) | have hc' : _ = some (enc clientIP key, enc 1025 key) := hc.symm.trans (rfl : r0.cli = _) | have hc' : _ = some (enc clientIP key, enc 1025 key) := hc.symm.trans (rfl : s1.cli = _); simp only [Option.some.injEq, Prod.mk.injEq] at hc'; obtain ⟨rfl, rfl⟩ := hc')
    all_goals inv_finish
    all_goals try (rcases hx with (hx | rfl) | hx)
    all_goals try first | exact h9 _ (Or.inl hx) | exact h9 _ (Or.inr hx) | exact h9 _ (List.mem_append_left _ hx) | exact h9 _ (List.mem_append_right _ hx) | decide
  · inv_finish -- FwProcAclCfg: the rule taken off the control channel joins the rule set
    rcases hx with hx | hx
    · exact h9.2 _ (Or.inl hx)
    · rcases mem_ins.1 hx with hx | rfl
      · exact h9.2 _ (Or.inr hx)
      · exact h9.1
  · inv_finish -- FwProcEndPointAccessEx: an attacker's packet has a port no rule lets through
    rename_i hm
    cases hu : x.user
    · have h2024 := h10.1 hu
      simp only [match4, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨r, hr, hc⟩ := hm
      have := h9 r (Or.inr hr)
      omega
    · rfl
  · -- AttackerSniffAuthChannel
    rcases h8 with e8 | e8
    · obtain ⟨e4, e2⟩ := h7 e8
      rcases e2 with e2 | e2 <;> simp only [e8, e4, e2] at ht h1 h4 h5 h6
      all_goals inv_finish
      have hk : union [] (union [] (List.filter (fun x : Auth => x.user) [u0])) = [u0] := by decide
      simp only [hk]
      exact Or.inr ⟨trivial, Or.inl trivial⟩
    · simp only [e8] at ht h7
      inv_finish
  · -- AttackerSpoofAuth
    rcases h6 with e6 | ⟨e6, e2 | ⟨e2, e3⟩⟩ <;> simp only [e6] at ht h7 <;> (try simp only [e2] at ht h1 h4 h5) <;> (try simp only [e3] at ht h3 h4 h5)
    all_goals inv_finish
  · -- AttackerReplayAuth
    rcases h6 with e6 | ⟨e6, e2 | ⟨e2, e3⟩⟩ <;> simp only [e6] at ht h7 <;> (try simp only [e2] at ht h1 h4 h5) <;> (try simp only [e3] at ht h3 h4 h5)
    all_goals inv_finish
  · inv_finish -- AttackerBrutalAttck
    rcases mem_ins.1 hx with hx | rfl
    · exact h13 _ hx
    · rfl
  · inv_finish -- AttackerSniffDataChannel
  · inv_finish -- AttackerProbeSvr
    rcases mem_ins.1 hx with hx | rfl
    · exact h13 _ hx
    · rfl
  · inv_finish -- AttackerRcvSynAck
  · inv_finish -- ServerRcvTCPSyn
  · inv_finish -- ServerRcvTcpAck
theorem inv_init : Inv init := by
  constructor <;> first | (intro _; decide) | decide | (intro _ h; simp [init] at h)

/-- `SDP_Attack_New_Solution_Spec/MC.cfg`: every reachable state satisfies `SPASafeLaw` and
`DataAccessSafeLaw`. -/
theorem MC_invariants :
    ∀ s, (spec true).toSpec.Reachable s → spaSafeLaw s = true ∧ dataAccessSafeLaw s = true := by
  intro s hs
  have h := invariant (spec true) Inv (by simp [spec, inv_init]) inv_step s hs
  refine ⟨?_, ?_⟩
  · simp only [spaSafeLaw, List.all_eq_true]
    intro m hm
    rcases h.suc with e | e <;> rw [e] at hm <;> simp at hm
    subst hm; decide
  · simp only [dataAccessSafeLaw, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact h.alinks

/--
info: 'TlaExamples.Proofs.SDPVerification.MC_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MC_invariants

end TlaExamples.Proofs.SDPVerification
