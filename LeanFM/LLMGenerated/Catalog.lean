import LeanFM.Logic
import LeanFM.LLMGenerated.SelfHosting

/-! LeanFM's own catalog for the checker: the tasks of its self-hosting specification, which a call may
name by id, and their message schemas, which a trace is checked against. The checker takes a catalog as
an argument (Logic.Catalog) and knows none of its own; the tool layer passes this one. -/

namespace LeanFM.LLMGenerated.Catalog

def canonical : LeanFM.Logic.Catalog :=
  { tasks := LeanFM.LLMGenerated.SelfHosting.spec.tasks, messages := LeanFM.LLMGenerated.SelfHosting.spec.messages }

end LeanFM.LLMGenerated.Catalog
