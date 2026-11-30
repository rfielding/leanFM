import LeanFM.Render
import LeanFM.LLMGenerated.Requirements

/-! LeanFM's own requirement for the pages, metrics and drawings Render writes: the Worker example of
the requirements language, its aggregate graph and its validation report. Render takes a RenderSpec as
an argument and reads no specification; the programs pass this one. -/

namespace LeanFM.LLMGenerated.RenderSpec

def worker : LeanFM.RenderSpec :=
  { worker := LeanFM.LLMGenerated.Requirements.workerRequirement
    graph := LeanFM.LLMGenerated.Requirements.aggregateGraphData
    validation := LeanFM.LLMGenerated.Requirements.validationReport }

end LeanFM.LLMGenerated.RenderSpec
