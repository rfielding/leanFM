import LeanFM.Artifacts
import LeanFM.LLMGenerated.Catalog
import LeanFM.MDPDiagram
import LeanFM.LLMGenerated.SelfHosting
import LeanFM.Logic
import LeanFMBook.BookListing

namespace LogicInteractionExample
open LeanFM

open LeanFM.LLMGenerated.SelfHosting

/-- Flatten the accepted grammar; choice branches are labelled rather than drawn as frames. -/
partial def flatten (lead : String) : GrammarExpr → List MDPDiagram.InteractionMessage
  | .event atom =>
      let fields := (logicMessages.find? (·.name == atom.message)).map (fun m => m.fields.map (·.name)) |>.getD []
      [{ src := atom.src, dst := atom.dst, label := lead ++ atom.message ++ "(" ++ ", ".intercalate (fields.map fun f => f.replace "_" "\\_") ++ ")" }]
  | .seq l r => flatten lead l ++ flatten lead r
  | .choice bs => (bs.zipIdx).flatMap fun (b, i) => flatten ("alt " ++ toString (i + 1) ++ ": ") b
  | _ => []

def provenance : DesiredOutput :=
  { id := "selfhost.mcp.logic.interaction"
  , prompt := "Expose the modal logic to MCP so an agent can consult it to create logic, events and observability correctly."
  , question := "How does an agent consult LeanFM about a formula, trace or requirement without executing code or changing acceptance?"
  , kind := .interactionDiagram
  , eventSource := "LeanFM.LLMGenerated.SelfHosting.logicGrammar"
  , reducer := "flatten seq and label each choice branch onto Agent and LeanFMServer lifelines"
  , unit := "JSON-RPC messages per stateless consultation" }

open Lean in
/-- One MCP exchange as the book shows it: the call, and the fields of the answer worth reading. -/
def exchange (tool : String) (args : Json) (pick : Json → Json) : Except String String := do
  let some (.ok answer) := LeanFM.Logic.run LeanFM.LLMGenerated.Catalog.canonical tool args
    | .error s!"{tool} did not answer"
  return LeanFMBook.BookListing.listingWith ",basicstyle=\\ttfamily\\footnotesize,breaklines=true"
    s!"tools/call {tool}\n{args.pretty 78}\n\nanswer (excerpt)\n{(pick answer).pretty 78}"

open Lean in
/-- The first atom's classification, without the event proposed in its place. -/
def classified (j : Json) : Json :=
  match j.getObjValD "atoms" with
  | .arr a => match a[0]? with
    | some x => Json.mkObj (["atom", "class", "reason", "advice"].map fun k => (k, x.getObjValD k))
    | none => j
  | _ => j

def main : IO Unit := do
  let hidden := Lean.Json.mkObj [("task", "mcp_logic_consult"), ("predicates", Lean.Json.arr #["the cache is consistent"])]
  IO.FS.writeFile "book/generated/mcp-logic-examples.tex"
    (← IO.ofExcept (exchange "classify_requirement" hidden classified))
  IO.FS.writeFile "book/generated/mcp-logic-interaction.tex"
    (MDPDiagram.renderInteractionTeX ["Agent", "LeanFMServer"] (flatten "" logicGrammar.body))
  IO.FS.writeFile "book/generated/mcp-logic-interaction-provenance.txt" (reprStr provenance ++ "\n")
  IO.println "ok: MCP logic interaction diagram generated"
end LogicInteractionExample

def main : IO Unit := LogicInteractionExample.main
