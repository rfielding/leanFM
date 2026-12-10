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
      , { message := "Prepare", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:Prepare" "One prepare covers every slot (Multi-Paxos): the promised ballot is durable for the whole log." }
      , { message := "Promise", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:Promise" "One promise carries the replica's accepted ballot and value for every slot it holds, in the envelope's slots." }
      , tcp "Accept" "protocol.Envelope" "message:Accept"
      , tcp "DurableAccepted" "protocol.Envelope" "message:DurableAccepted"
      , { message := "PutResult", wireType := "protocol.Envelope", transport := .tcp "configured three-replica mesh", justifications := why "message:PutResult" "The leader answers after its own fsync and one peer's DurableAccepted, or two peers', without waiting for the third." }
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
