import LeanFM.Artifacts
import spec.Requirements

namespace Project.Implementation

open LeanFM

def why (id reason : String) : List RequirementJustification := [{ requirementId := id, reason }]
def actor (name typeName file id : String) : ActorCodegen := { actor := name, typeName, sourceFile := file, justifications := why id "Implements the accepted actor role." }
def tcp (name wire id : String) : MessageCodegen := { message := name, wireType := wire, transport := .tcp "configured three-replica mesh", justifications := why id "Carries the accepted observable message without changing its protobuf value." }

def implementation : ImplementationSpec :=
  { requirementId := Project.Requirements.requirements.id
  , target := .go
  , moduleName := "leanfm/paxoskv"
  , outputDirectory := "source/"
  , actors :=
      [ actor "Browser" "HTTP browser session" "source/internal/web/app.go" "actor:Browser"
      , actor "WebApp" "web.App" "source/internal/web/app.go" "actor:WebApp"
      , actor "KVReplica" "paxos.Node" "source/internal/paxos/node.go" "actor:KVReplica"
      , actor "Runtime" "project runtime supervisor" "source/runtime.py" "actor:Runtime" ]
  , messages :=
      [ { message := "PutRequest", wireType := "protocol.Envelope", transport := .httpRequest "POST" "/put", justifications := why "message:PutRequest" "The form submits one bounded key/value request." }
      , { message := "Propose", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:Propose" "The web tier proposes to the first replica that answers, the stable leader; a replica that does not lead takes over first." }
      , { message := "Prepare", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:Prepare" "One prepare covers every slot (Multi-Paxos): the promised ballot is durable for the whole log. A takeover, one session of Takeover, sends it to OldA and then to OldB, both peers, and goes on with the first promise; an attempt whose Accept OldA does not acknowledge is retried with a higher ballot and the peers swapped, so one replica down never blocks a takeover." }
      , { message := "Promise", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:Promise" "One promise carries the replica's accepted ballot and value for every slot it holds, in the envelope's slots. Self and the first peer to promise are a quorum, so their accepted slots settle the log: a slot the peer committed, or both accepted under one ballot, is committed at once; every other slot below the highest is re-accepted with the value of the highest ballot either reports, a gap with a no-op." }
      , { message := "Accept", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:Accept" "In QuorumWrite one slot's Accept goes to each peer at once. In Takeover exactly one Accept goes to OldA alone (envelope type accept_log): every slot to re-accept in its slots, none when every slot is settled, and the ballot, which OldA durably promises; the new leader accepts the same slots itself with one fsync first, so self and OldA are the quorum." }
      , { message := "DurableAccepted", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:DurableAccepted" "Answered once the acceptance is fsynced: one slot in QuorumWrite; in Takeover every slot of the Accept with one fsync, after which the new leader commits them and leads." }
      , { message := "PutResult", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:PutResult" "The leader answers after its own fsync and one peer's DurableAccepted, or two peers', without waiting for the third." ++ why "proof:Durable quorum before acknowledgment" "spec/WriteRefines.lean models the leader's write handler (Propose, DurableAccepted, PutResult as propose, accept and answer) and proves with Lean's kernel that it refines a key-value store (write_refines_store) and that every answered slot has two durable acceptances (answered_is_durable); a leader answering earlier breaks that (early_breaks_quorum). make spec-check builds it. The Go leader logs its model steps (Assign under the slot lock, Fsync and DurableAccepted with their slot, PutResult with the committed prefix and Digest of the listing it answers, the listing read and the event logged under one answer lock, so concurrent writes log answered prefixes that never go back); make log-check replays them with spec/WriteTrace.lean, whose stepEv takes only the model's steps (stepEv_steps, checkSteps_reachable) and whose listing is the model's store (listing_lookup), so each logged run is checked to be a run of the model: tested on that run, not proved for every run." }
      , { message := "PutResponse", wireType := "HTML response", transport := .httpResponse "PutRequest", justifications := why "message:PutResponse" "A successful response includes a listing at least as new as its commit." }
      , { message := "ListRequest", wireType := "HTTP request", transport := .httpRequest "GET" "/", justifications := why "message:ListRequest" "The page requests one linearizable listing." }
      , tcp "ReadBarrier" "protocol.Envelope" "message:ReadBarrier"
      , tcp "ReadBarrierAck" "protocol.Envelope" "message:ReadBarrierAck"
      , tcp "Snapshot" "protocol.Envelope" "message:Snapshot"
      , { message := "ListResponse", wireType := "HTML response", transport := .httpResponse "ListRequest", justifications := why "message:ListResponse" "The table renders one committed prefix." }
      , { message := "Unavailable", wireType := "trace.Event", transport := .tcp "configured three-replica mesh"
        , justifications := why "message:Unavailable" "A replica that reopens a log it wrote before records the outage it is recovering from." ++ why "proof:Possibly one replica unavailable" "Continues with a two-replica quorum and initiates catch-up after restart." }
      , { message := "Restarted", wireType := "trace.Event", transport := .tcp "configured three-replica mesh", justifications := why "message:Restarted" "A replica that reopens a log it wrote before records the restart, and refuses client requests until Available." }
      , { message := "RecoverAcceptedLog", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:RecoverAcceptedLog" "One peer answers its accepted slots; the restarted replica applies each as a delayed Accept, refused below its own promise, so recovery never counts it for a value it could not have accepted." }
      , { message := "Available", wireType := "trace.Event", transport := .tcp "configured three-replica mesh", justifications := why "message:Available" "Recorded once the recovered log is durable; only then does the replica answer client requests or take over." } ]
  , channels :=
      { sendFunction := "protocol.WriteFrame"
      , receiveFunction := "protocol.ReadFrame"
      , tryReceiveFunction := "bounded nonblocking queue select"
      , closeFunction := "bounded queue close"
      , sendFull := .blockWithoutMutation
      , receiveEmpty := .blockWithoutMutation
      , tryReceiveEmpty := .returnNoneKeepRunnable
      , sendClosed := .rejectWithoutMutation
      , receiveClosed := .drainThenReturnClosed
      , closeSemantics := .idempotentWakeWaiters
      , justifications := why "resource:KVReplica" "Bounded queues preserve accepted resource limits and leave state unchanged on failed admission." } }

def validationReport : String := implementationValidationReport Project.Requirements.requirements implementation

end Project.Implementation
