import TlaExamples.Model

/-! Transliterated from specifications/SDP_Verification of github.com/tlaplus/Examples (MIT licence):
SDP_Attack_Spec/SPA_Attack.tla (the attacked single packet authorization of a software defined
perimeter) and SDP_Attack_New_Solution_Spec/SPA_Attack_New.tla (the fixed protocol), each as its
MC.tla instantiates it: client 1 with key 44 at IP 11, attacker behind the same NAT address 11,
SDP server 12:8000, server 22:80, user ports from 1024, attacker ports from 2024, MATCH_ANY 65536,
UNKNOWN_AUTH_ID 65535.

The variables that never change (uIP, uID, Key, uSDPSvrInfo, uSvrInfo, SDPSvrState, Account,
SDPSvrInfo, FwState, aState, aIP, sState, sSvrInfo) are left out of the state; `MsgID` (always
"SPA_AUTH"), a rule's protocol and action ("TCP", "Accept") and a control message's op ("Add") are
left out of the records. `Encrypt` is exclusive or (Bitwise's `^^`), `SelLocalPort(count, base)`
is `count + base` (TLC's `CHOOSE` takes an interval's least element). Every other `CHOOSE` in the
specification picks from a set that holds one candidate in every reachable state, except the
probe's `CHOOSE x \in DataKnowledge`, where every candidate has the same address and port. -/

namespace TlaExamples.SDPVerification
open LeanFM.Inductive

def key : Nat := 44
def clientIP : Nat := 11
def clientID : Nat := 1
def sdpIP : Nat := 12
def sdpPort : Nat := 8000
def svrIP : Nat := 22
def svrPort : Nat := 80
def userBase : Nat := 1024
def attackerBase : Nat := 2024
def matchAny : Nat := 65536
def unknownAuthID : Nat := 65535

def enc (d k : Nat) : Nat := d ^^^ k

/-- An SPA_AUTH message; `cli` is `(CliIP, CliPort)`, present only in the fixed protocol. -/
structure Auth where
  sIP : Nat
  sPort : Nat
  dIP : Nat
  dPort : Nat
  clientID : Nat
  tstamp : Nat
  cli : Option (Nat × Nat)
  svrIP : Nat
  svrPort : Nat
  hmac : Nat
  user : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A TCP packet; `flg` 0 "TCP_SYN", 1 "TCP_ACK", 2 "TCP_SYN_ACK". -/
structure Pkt where
  sIP : Nat
  sPort : Nat
  dIP : Nat
  dPort : Nat
  flg : Nat
  user : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A user's link; `retrans` only in the fixed protocol. -/
structure ULink where
  sIP : Nat
  sPort : Nat
  dIP : Nat
  dPort : Nat
  established : Bool
  retrans : Option Bool
  deriving DecidableEq, Repr, Inhabited

structure ALink where
  sIP : Nat
  sPort : Nat
  dIP : Nat
  dPort : Nat
  established : Bool
  authID : Nat
  deriving DecidableEq, Repr, Inhabited

structure SLink where
  dIP : Nat
  dPort : Nat
  sIP : Nat
  sPort : Nat
  user : Bool
  established : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An ACL rule (protocol "TCP", action "Accept"). -/
structure Rule where
  sIP : Nat
  sPort : Nat
  dIP : Nat
  dPort : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What DataKnowledge holds: packets sniffed, or (after a probe) auth messages. -/
inductive Know where
  | pkt (p : Pkt)
  | auth (m : Auth)
  deriving DecidableEq, Repr, Inhabited

def Know.dIP : Know → Nat | .pkt p => p.dIP | .auth m => m.dIP
def Know.dPort : Know → Nat | .pkt p => p.dPort | .auth m => m.dPort

/-- uState: 0 "Start_Auth"; then in SPA_Attack 1 "Auth_End", 2 "Connecting", and in SPA_Attack_New
1 "Auth_End_Connecting", 2 "Auth_End_Reconnecting"; 3 "Connected" in both. Lists that are TLA+ sets
are kept without duplicates; `key` sorts their renderings. -/
structure St where
  uState : Nat
  uTstamp : Nat
  uTCPLinkSet : List ULink
  uAuthSession : List Auth
  uChannel : List Pkt
  SDPSucSession : List Auth
  ReplayCount : Nat
  SpoofCount : Nat
  ReplaySession : List Auth
  SpoofSession : List Auth
  AuthChannel : List Auth
  AclRuleSet : List Rule
  AgedRuleSet : List Rule
  DropPackets : List Pkt
  FwCtlChannel : List Rule
  FwDataChannel : List Pkt
  AuthKnowledge : List Auth
  aSession : List Auth
  aTCPLinkSet : List ALink
  sniffCount : Nat
  CapAuthMsg : List Auth
  aCounter : Nat
  DataKnowledge : List Know
  CapDataMsg : List Pkt
  aChannel : List Pkt
  sTCPLinkSet : List SLink
  sChannel : List Pkt

def ins {α : Type} [DecidableEq α] (x : α) (l : List α) : List α := if x ∈ l then l else l ++ [x]
def union {α : Type} [DecidableEq α] (a b : List α) : List α := b.foldl (fun acc x => ins x acc) a

def setKey {α : Type} [Repr α] (l : List α) : String :=
  toString ((l.map fun x => toString (repr x)).toArray.qsort (· < ·)).toList

def render (s : St) : String :=
  s!"{s.uState},{s.uTstamp},{setKey s.uTCPLinkSet},{setKey s.uAuthSession},{repr s.uChannel}," ++
  s!"{setKey s.SDPSucSession},{s.ReplayCount},{s.SpoofCount},{setKey s.ReplaySession},{setKey s.SpoofSession}," ++
  s!"{repr s.AuthChannel},{setKey s.AclRuleSet},{setKey s.AgedRuleSet},{setKey s.DropPackets}," ++
  s!"{repr s.FwCtlChannel},{repr s.FwDataChannel},{setKey s.AuthKnowledge},{setKey s.aSession}," ++
  s!"{setKey s.aTCPLinkSet},{s.sniffCount},{setKey s.CapAuthMsg},{s.aCounter},{setKey s.DataKnowledge}," ++
  s!"{setKey s.CapDataMsg},{repr s.aChannel},{setKey s.sTCPLinkSet},{repr s.sChannel}"

/-- `CalcHMAC` over the message's fields and a key. -/
def hmacOf (fixed : Bool) (m : Auth) (k : Nat) : Nat :=
  match fixed, m.cli with
  | true, some (ci, cp) => enc (m.sIP + m.clientID + m.tstamp + ci + cp + m.svrIP + m.svrPort) k
  | true, none => enc (m.sIP + m.clientID + m.tstamp + m.svrIP + m.svrPort) k
  | false, _ => enc (m.sIP + m.clientID + m.tstamp + m.svrIP + m.svrPort) k

def init : St :=
  ⟨0, 0, [], [], [], [], 0, 0, [], [], [], [], [], [], [], [], [], [], [], 0, [], 0, [], [], [], [], []⟩

/-- `HasMatchLink` / `GetMatchLink`: the links whose reverse address is the packet's. -/
def matchU (p : Pkt) (l : List ULink) : List ULink :=
  l.filter fun x => p.sIP = x.dIP && p.sPort = x.dPort && p.dIP = x.sIP && p.dPort = x.sPort
def matchA (p : Pkt) (l : List ALink) : List ALink :=
  l.filter fun x => p.sIP = x.dIP && p.sPort = x.dPort && p.dIP = x.sIP && p.dPort = x.sPort
def matchS (p : Pkt) (l : List SLink) : List SLink :=
  l.filter fun x => p.sIP = x.dIP && p.sPort = x.dPort && p.dIP = x.sIP && p.dPort = x.sPort

def ackOf (p : Pkt) (user : Bool) : Pkt := ⟨p.dIP, p.dPort, p.sIP, p.sPort, 1, user⟩

def withDrop (s : St) (x : ULink) : Bool :=
  s.DropPackets.any fun p => p.sIP = x.sIP && p.sPort = x.sPort && p.dIP = x.dIP && p.dPort = x.dPort

def match4 (p : Pkt) (acl : List Rule) : Bool :=
  acl.any fun r => p.sIP = r.sIP && p.dIP = r.dIP && r.sPort ≠ matchAny && r.sPort = p.sPort && p.dPort = r.dPort

def match3 (p : Pkt) (acl : List Rule) : Bool :=
  acl.any fun r => p.sIP = r.sIP && p.dIP = r.dIP && r.sPort = matchAny && p.dPort = r.dPort

/-- `fixed`: SPA_Attack_New rather than SPA_Attack. -/
def spec (fixed : Bool) : Search St where
  init := [init]
  actions :=
    let user : List (String × (St → List St)) :=
      if fixed then
        [("UsrConnectServerEnhance", fun s =>
            if s.uState = 0 && s.uTCPLinkSet.isEmpty then
              let t := s.uTstamp
              let port := userBase + t
              let m : Auth := ⟨clientIP, port, sdpIP, sdpPort, clientID, t,
                some (enc clientIP key, enc (port + 1) key), enc svrIP key, enc svrPort key, 0, true⟩
              let m := { m with hmac := hmacOf true m key }
              let ch := s.AuthChannel ++ [m]
              let syn : Pkt := ⟨clientIP, port + 1, svrIP, svrPort, 0, true⟩
              [{ s with uState := 1, uTstamp := t + 1, AuthChannel := ch,
                        uAuthSession := ins ch.head! s.uAuthSession,
                        uTCPLinkSet := [⟨syn.sIP, syn.sPort, syn.dIP, syn.dPort, false, some false⟩],
                        FwDataChannel := s.FwDataChannel ++ [syn] }]
            else []),
         ("UsrReConnectServer", fun s =>
            if s.uState = 1 && !s.uTCPLinkSet.isEmpty then
              match s.uTCPLinkSet.find? (fun x => !x.established && withDrop s x) with
              | some l =>
                if (s.AclRuleSet.any fun r => r.sIP = l.sIP && r.sPort = l.sPort && r.dIP = l.dIP && r.dPort = l.dPort) then
                  [{ s with uState := 2,
                            FwDataChannel := s.FwDataChannel ++ [⟨l.sIP, l.sPort, l.dIP, l.dPort, 0, true⟩],
                            uTCPLinkSet := ins { l with retrans := some true } (s.uTCPLinkSet.erase l) }]
                else []
              | none => []
            else [])]
      else
        [("UsrCommitSpaAuth", fun s =>
            if s.uState = 0 then
              let t := s.uTstamp
              let m : Auth := ⟨clientIP, userBase + t, sdpIP, sdpPort, clientID, t, none,
                enc svrIP key, enc svrPort key, 0, true⟩
              let m := { m with hmac := hmacOf false m key }
              let ch := s.AuthChannel ++ [m]
              [{ s with uState := 1, uTstamp := t + 1, AuthChannel := ch,
                        uAuthSession := ins ch.head! s.uAuthSession }]
            else []),
         ("UsrConnectSvr", fun s =>
            if s.uState = 1 && !s.uAuthSession.isEmpty && s.uTCPLinkSet.isEmpty then
              -- LatestAuthSession: the session with the greatest Tstamp
              let latest := s.uAuthSession.foldl (fun b x => if x.tstamp > b.tstamp then x else b) s.uAuthSession.head!
              let syn : Pkt := ⟨clientIP, latest.sPort + 1, svrIP, svrPort, 0, true⟩
              [{ s with uState := 2, uTCPLinkSet := [⟨syn.sIP, syn.sPort, syn.dIP, syn.dPort, false, none⟩],
                        FwDataChannel := s.FwDataChannel ++ [syn] }]
            else [])]
    let rcvSynAck := ("UsrRcvSynAck", fun (s : St) =>
      if (if fixed then s.uState = 1 || s.uState = 2 else s.uState = 2) && !s.uTCPLinkSet.isEmpty then
        match s.uChannel with
        | h :: rest =>
          if h.flg = 2 && h.user then
            match matchU h s.uTCPLinkSet with
            | l :: _ =>
              [{ s with uTCPLinkSet := ins { l with established := true } (s.uTCPLinkSet.erase l),
                        uState := 3, uChannel := rest, FwDataChannel := s.FwDataChannel ++ [ackOf h true] }]
            | [] => []
          else []
        | [] => []
      else [])
    let sdp := (if fixed then "SDPSvrProcSpaAuthEx" else "SDPSvrProcSpaAuth", fun (s : St) =>
      match s.AuthChannel with
      | h :: rest =>
        if h.dIP = sdpIP && h.dPort = sdpPort then
          if s.SDPSucSession.any (fun r => h.clientID = r.clientID && h.tstamp = r.tstamp) then
            [{ s with AuthChannel := rest, ReplayCount := s.ReplayCount + 1, ReplaySession := ins h s.ReplaySession }]
          else if !(h.clientID = clientID && hmacOf fixed h key = h.hmac) then
            [{ s with AuthChannel := rest, SpoofCount := s.SpoofCount + 1, SpoofSession := ins h s.SpoofSession }]
          else
            let rule : Rule := match fixed, h.cli with
              | true, some (ci, cp) => ⟨enc ci key, enc cp key, enc h.svrIP key, enc h.svrPort key⟩
              | _, _ => ⟨h.sIP, matchAny, enc h.svrIP key, enc h.svrPort key⟩
            [{ s with FwCtlChannel := s.FwCtlChannel ++ [rule], SDPSucSession := ins h s.SDPSucSession,
                      AuthChannel := rest }]
        else []
      | [] => [])
    let fwCfg := ("FwProcAclCfg", fun (s : St) =>
      match s.FwCtlChannel with
      | r :: rest => [{ s with AclRuleSet := ins r s.AclRuleSet, FwCtlChannel := rest }]
      | [] => [])
    let fwAccess := (if fixed then "FwProcEndPointAccessEx" else "FwProcEndPointAccess", fun (s : St) =>
      match s.FwDataChannel with
      | h :: rest =>
        if h.flg = 0 || h.flg = 1 then
          if match4 h s.AclRuleSet then [{ s with sChannel := s.sChannel ++ [h], FwDataChannel := rest }]
          else if !fixed && match3 h s.AclRuleSet then
            [{ s with sChannel := s.sChannel ++ [h], FwDataChannel := rest,
                      AclRuleSet := ins ⟨h.sIP, h.sPort, h.dIP, h.dPort⟩ s.AclRuleSet }]
          else [{ s with FwDataChannel := rest, DropPackets := ins h s.DropPackets }]
        else []
      | [] => [])
    let fwTimeout : List (String × (St → List St)) :=
      if fixed then []
      else [("FwProcAclTimeOut", fun s => (s.AclRuleSet.filter (·.sPort = matchAny)).map fun r =>
              { s with AclRuleSet := s.AclRuleSet.erase r, AgedRuleSet := ins r s.AgedRuleSet })]
    let sniffAuth := ("AttackerSniffAuthChannel", fun (s : St) =>
      let l := s.AuthChannel.filter (·.user)
      if !l.isEmpty && l.any (fun m => s.CapAuthMsg.all fun x => m.tstamp ≠ x.tstamp) then
        -- SelectNewAuthMsg: with CapAuthMsg nonempty TLC's CHOOSE over SUBSET takes {}
        let new := if s.CapAuthMsg.isEmpty then union [] l else []
        [{ s with AuthKnowledge := union s.AuthKnowledge new, CapAuthMsg := union s.CapAuthMsg new,
                  sniffCount := s.sniffCount + 1 }]
      else [])
    let sniffData := ("AttackerSniffDataChannel", fun (s : St) =>
      let l := s.FwDataChannel.filter (·.user)
      if !l.isEmpty && l.any (fun p => s.CapDataMsg.all fun x => p.dIP ≠ x.dIP && p.dPort ≠ x.dPort && p.flg = 0) then
        let new := if s.CapDataMsg.isEmpty then union [] l else []
        [{ s with DataKnowledge := union s.DataKnowledge (new.map .pkt), CapDataMsg := union s.CapDataMsg new,
                  sniffCount := s.sniffCount + 1 }]
      else [])
    let resend := fun (name : String) (bump : Nat) => (name, fun (s : St) =>
      match s.AuthKnowledge with
      | x :: _ =>
        let m := { x with tstamp := x.tstamp + bump, user := false }
        [{ s with AuthChannel := s.AuthChannel ++ [m], aSession := ins m s.aSession,
                  AuthKnowledge := s.AuthKnowledge.erase x }]
      | [] => [])
    let brutal := ("AttackerBrutalAttck", fun (s : St) =>
      match s.aSession.find? (fun x => s.aTCPLinkSet.all fun y => x.tstamp ≠ y.authID) with
      | some m =>
        let p : Pkt := ⟨clientIP, attackerBase + s.aCounter, m.svrIP, m.svrPort, 0, false⟩
        [{ s with aCounter := s.aCounter + 1, FwDataChannel := s.FwDataChannel ++ [p],
                  aTCPLinkSet := ins ⟨p.sIP, p.sPort, p.dIP, p.dPort, false, m.tstamp⟩ s.aTCPLinkSet }]
      | none => [])
    let probe := ("AttackerProbeSvr", fun (s : St) =>
      match s.DataKnowledge with
      | x :: _ =>
        let p : Pkt := ⟨clientIP, attackerBase + s.aCounter, x.dIP, x.dPort, 0, false⟩
        [{ s with aCounter := s.aCounter + 1, FwDataChannel := s.FwDataChannel ++ [p],
                  aTCPLinkSet := ins ⟨p.sIP, p.sPort, p.dIP, p.dPort, false, unknownAuthID⟩ s.aTCPLinkSet,
                  DataKnowledge := (s.AuthKnowledge.map Know.auth).erase x }]
      | [] => [])
    let aRcv := ("AttackerRcvSynAck", fun (s : St) =>
      if s.aTCPLinkSet.isEmpty then []
      else match s.aChannel with
        | h :: rest =>
          if h.flg = 2 && !h.user then
            match matchA h s.aTCPLinkSet with
            | l :: _ =>
              if !l.established then
                [{ s with aTCPLinkSet := ins { l with established := true } (s.aTCPLinkSet.erase l),
                          aChannel := rest, FwDataChannel := s.FwDataChannel ++ [ackOf h false] }]
              else []
            | [] => []
          else []
        | [] => [])
    let sSyn := ("ServerRcvTCPSyn", fun (s : St) =>
      match s.sChannel with
      | h :: rest =>
        if h.flg = 0 && h.dIP = svrIP && h.dPort = svrPort then
          let s := { s with sChannel := rest }
          -- NewLink compares the link's own address with the packet's
          if s.sTCPLinkSet.all (fun x => x.sIP ≠ h.sIP || x.dIP ≠ h.dIP || x.sPort ≠ h.sPort || x.dPort ≠ h.dPort) then
            let synAck : Pkt := ⟨h.dIP, h.dPort, h.sIP, h.sPort, 2, h.user⟩
            let s := { s with sTCPLinkSet := ins ⟨h.sIP, h.sPort, h.dIP, h.dPort, h.user, false⟩ s.sTCPLinkSet }
            if h.user then [{ s with uChannel := s.uChannel ++ [synAck] }]
            else [{ s with aChannel := s.aChannel ++ [synAck] }]
          else [s]
        else []
      | [] => [])
    let sAck := ("ServerRcvTcpAck", fun (s : St) =>
      match s.sChannel with
      | h :: rest =>
        if h.flg = 1 then
          match matchS h s.sTCPLinkSet with
          | l :: _ =>
            if !l.established then
              [{ s with sChannel := rest, sTCPLinkSet := ins { l with established := true } (s.sTCPLinkSet.erase l) }]
            else []
          | [] => []
        else []
      | [] => [])
    user ++ [rcvSynAck, sdp, fwCfg, fwAccess] ++ fwTimeout ++
      [sniffAuth, resend "AttackerSpoofAuth" 1, resend "AttackerReplayAuth" 0, brutal, sniffData, probe, aRcv,
       sSyn, sAck]
  key := render

def spaSafeLaw (s : St) : Bool := s.SDPSucSession.all (·.user)
def dataAccessSafeLaw (s : St) : Bool := s.aTCPLinkSet.all (!·.established)

def models : List Model :=
  [Model.ofSearch "SDP_Verification" "SDP_Attack_New_Solution_Spec/MC.tla" "SDP_Attack_New_Solution_Spec/MC.cfg"
    (spec true) [("SPASafeLaw", spaSafeLaw), ("DataAccessSafeLaw", dataAccessSafeLaw)] (deadlock := false)
    (manifest := some 2881)
    (note := "PROPERTIES SPA_AvailableProperty SPA_AntiDosProperty UserAccessAvailProperty SvrHidenProperty FwRuleConsistentProperty FwCorrectProperty are temporal and not checked by explore."),
   Model.ofSearch "SDP_Verification" "SDP_Attack_Spec/MC.tla" "SDP_Attack_Spec/MC.cfg" (result := "DataAccessSafeLaw")
    (spec false) [("SPASafeLaw", spaSafeLaw), ("DataAccessSafeLaw", dataAccessSafeLaw)] (deadlock := false)
    (note := "PROPERTIES SPA_AvailableProperty SPA_AntiDosProperty UserAccessAvailProperty SvrHidenProperty FwRuleConsistentProperty FwCorrectProperty are temporal and not checked by explore.")]

end TlaExamples.SDPVerification
