import Lean

/-! The protocol view (clause selfhost.mcp.protocol-view, decision protocol-view): a protocol's
text beside LeanFM's drawing of the part selected, moved through with the arrow keys, laid out for
the frame a host gives a view inline in the conversation. One static HTML document, compiled in; it
draws nothing itself (each drawing is session_explore's SVG for the selected node) and declares no
network domains. Beside a message bound with handled by it draws the machine the handler yields, from the
project's report (selfhost.mcp.protocol-view.handler-machine), lists a drawing's properties as buttons that swap in its marked drawing (the handler machine's, and a whole protocol's requirements on a typestate: selfhost.mcp.protocol-view.typestate-properties), and asks for the text alone when an answer was too large to carry it. Lake does not track include_str, so a change to the HTML needs a change here too. -/

namespace LeanFM.MCP
open Lean

def protocolViewHtml : String := include_str "ProtocolView.html"
/-- The view's address without its version; still answered. -/
def protocolViewBareUri : String := "ui://leanfm/protocol-view"
/-- The view's address, versioned by a hash of its text. -/
def protocolViewUri : String :=
  protocolViewBareUri ++ "/" ++ String.ofList (Nat.toDigits 16 (hash protocolViewHtml).toNat)

/-- The tools whose results the protocol view draws. -/
def protocolViewTools : List String := ["protocol_view"]

def withProtocolView (tool : Json) : Json :=
  match tool.getObjValAs? String "name" with
  | .ok name => if protocolViewTools.contains name then tool.setObjVal! "_meta" (Json.mkObj [("ui", Json.mkObj [("resourceUri", protocolViewUri)])]) else tool
  | .error _ => tool

end LeanFM.MCP
