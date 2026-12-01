/-! An implementation decision: how one or more requirements are met, in which files, checked by which
tests. LeanFM's own mappings (McpLogicImplementation, SessionImplementation) are lists of these, and
project_view's code stage reads them as the traceability of LeanFM's source. -/

namespace LeanFM

structure ImplementationDecision where
  id : String
  requirementRefs : List String
  files : List String
  decision : String
  conformanceTests : List String
deriving Repr

def decision (id : String) (refs files : List String) (body : String) (tests : List String) : ImplementationDecision :=
  { id, requirementRefs := refs, files, decision := body, conformanceTests := tests }

end LeanFM
