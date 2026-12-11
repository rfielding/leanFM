import LeanFM.LLMGenerated.Requirements
import LeanFM.LLMGenerated.McpLogicImplementation
import LeanFM.LLMGenerated.SessionImplementation
import LeanFM.LLMGenerated.Hazards

namespace LeanFM.LLMGenerated.SelfHostingTests

open LeanFM.LLMGenerated.SelfHosting

-- Structural regression tests; these do not prove the proposed clause predicates.
example : errors = [] := by native_decide
example : spec.tasks.length = 2 := by native_decide
example : spec.messages.length = 14 := by native_decide
example : clauses.length = 239 := by native_decide
example : (clauses.map (·.id)).contains "selfhost.logic.fairness" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.session.refines" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.logic.refinement-mapping" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.requirements.openspec.source" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.build.single-binary" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.logic.assumptions-dropped" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.server.mcp-only" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.session.navigator" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.hosting" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.server-info" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.book.listings" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.logic.words" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.logic.on" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.logic.state" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.mcp.context" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.lazy" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.probability" = true := by native_decide
example : (clauses.map (·.id)).contains "selfhost.session.deployment" = true := by native_decide
example : workflow.transitions.any (fun t => t.message == "WorkflowRejected" && t.dst == "rejected") = true := by native_decide
example : LeanFM.LLMGenerated.Requirements.all.length = 2 := by native_decide
example : (successfulBranchAtoms workflowGrammar.body).length = 10 := by native_decide
example : ["selfhost.mcp.logic.reference", "selfhost.mcp.logic.explain", "selfhost.mcp.logic.ctl", "selfhost.mcp.logic.trace",
    "selfhost.mcp.logic.observability", "selfhost.mcp.logic.knows", "selfhost.mcp.logic.protocol", "selfhost.mcp.logic.secrets", "selfhost.mcp.metrics", "selfhost.mcp.logic.reassembly", "selfhost.mcp.logic.view", "selfhost.mcp.logic.safety", "selfhost.mcp.logic.functions"].all
    (fun id => (clauses.map (·.id)).contains id) = true := by native_decide
example : logicTask.transitions.any (fun t => t.message == "LogicInputRejected" && t.dst == "rejected") = true := by native_decide
example : (spec.requiredProofs.map (·.name)).contains "Submitted logic never runs as code" = true := by native_decide
example : LeanFM.LLMGenerated.McpLogicImplementation.errors = [] := by native_decide
-- every logic clause is implemented, knows, protocol, reassembly and the view included
example : (clauses.filter (fun c => c.id.startsWith "selfhost.mcp.logic." && c.status == "implemented")).length = 25 := by native_decide
-- the session-type library is specified, and every clause has a decision and a test
example : (clauses.filter (fun c => c.id.startsWith "selfhost.session.")).length = 102 := by native_decide
example : LeanFM.LLMGenerated.SessionImplementation.errors = [] := by native_decide
-- the session tools, their view and its navigator are specified and implemented
example : (clauses.filter (fun c => c.id.startsWith "selfhost.mcp.session." && c.status == "implemented")).length = 5 := by native_decide
-- requirement lists live in the files' maps; entries name protocol files by safe relative paths
example : ["selfhost.requirements.list", "selfhost.requirements.map", "selfhost.implementations.map"].all
    (fun id => (clauses.map (·.id)).contains id) = true := by native_decide
example : protocolPathOk "LeanFM/LLMGenerated/LeanFM.leanfm" = true := by native_decide
example : ["/etc/x.leanfm", "a/../b.leanfm", "a//b.leanfm", "./a.leanfm", "x.lean", "", "a\\b.leanfm"].all (fun f => !protocolPathOk f) = true := by native_decide
-- hazards are named like requirements; a mitigated one names its control and its test (selfhost.hazards)
example : LeanFM.LLMGenerated.Hazards.errors = [] := by native_decide
example : LeanFM.LLMGenerated.Hazards.hazards.length = 14 := by native_decide
example : LeanFM.LLMGenerated.Hazards.openHazards.length = 1 := by native_decide

end LeanFM.LLMGenerated.SelfHostingTests
