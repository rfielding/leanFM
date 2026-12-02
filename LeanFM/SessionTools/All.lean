import LeanFM.SessionTools
import LeanFM.SessionTools.ProtocolView
import LeanFM.SessionTools.Actor
import LeanFM.SessionTools.Dataset

/-! Every session tool, dispatched by name: SessionTools.run and the tools split into their own
modules (protocol_view, session_actor, session_dataset). -/

namespace LeanFM.SessionTools

open Lean

/-- The session tools, those in their own modules among them. -/
def runAll (name : String) (args : Json) : Option (Except String Json) :=
  match name with
  | "protocol_view" => some (protocolView args)
  | "session_actor" => some (actor args)
  | "session_dataset" => some (dataset args)
  | _ => run name args

end LeanFM.SessionTools
