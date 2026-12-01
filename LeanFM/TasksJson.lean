import LeanFM.Artifacts

/-! A project's task catalog, spec/tasks.json, as the specification check writes it (scripts/spec_check.py,
clause selfhost.project.implementations): each task of a RequirementSpec with its states,
transitions, grammar, properties as CTL, where_ constraints and its interaction and state diagrams in
Mermaid, derived from that one specification. project_view's requirements stage reads it back. -/

namespace LeanFM.TasksJson
open LeanFM

/-- A durable task constraint, in the `where_` vocabulary shown to the person. -/
structure TaskConstraint where
  id : String
  task : String
  predicate : String
deriving Repr

def where_ (id task predicate : String) : TaskConstraint := { id, task, predicate }

def stateMachineMermaid (task : TaskRequirement) : String :=
  joinWithNewline <| ["stateDiagram-v2", "    [*] --> " ++ task.initialState] ++
    task.transitions.map (fun tr => "    " ++ tr.src ++ " --> " ++ tr.dst ++ ": " ++ tr.message) ++
    task.states.filterMap (fun s => if s.terminal then some ("    " ++ s.id ++ " --> [*]") else none)

def interactionActors (task : TaskRequirement) (messageNames : List String)
    (schemas : List MessageSchema) : List String :=
  task.actors.filter fun actor =>
    messageNames.any fun messageName =>
      match schemas.find? (fun msg => msg.name == messageName) with
      | none => false
      | some msg => msg.src == actor || msg.dst == actor

def interactionSpan (actors : List String) : String :=
  match actors with
  | [] => "LeanFM"
  | [actor] => actor
  | first :: rest => first ++ "," ++ rest.getLast!

partial def grammarInteractionLines (span : String) : GrammarExpr -> List String
  | .empty => ["    Note over " ++ span ++ ": ε (empty production)"]
  | .event atom => ["    " ++ atom.src ++ "->>" ++ atom.dst ++ ": " ++ atom.message]
  | .seq left right => grammarInteractionLines span left ++ grammarInteractionLines span right
  | .choice [] => ["    Note over " ++ span ++ ": empty choice"]
  | .choice (first :: rest) =>
      ["    alt choice 1"] ++ grammarInteractionLines span first ++
      (rest.flatMap fun branch =>
        ["    else alternative"] ++ grammarInteractionLines span branch) ++
      ["    end"]
  | .parallel left right =>
      ["    par parallel branch 1"] ++ grammarInteractionLines span left ++
      ["    and parallel branch 2"] ++ grammarInteractionLines span right ++ ["    end"]
  | .thresholdJoin required [] =>
      ["    Note over " ++ span ++ ": invalid empty " ++ toString required ++ "-of-0 join"]
  | .thresholdJoin required (first :: rest) =>
      ["    par threshold branch 1 (continue after " ++ toString required ++ " of " ++ toString (rest.length + 1) ++ ")"] ++
      grammarInteractionLines span first ++
      (rest.flatMap fun branch =>
        ["    and threshold branch"] ++ grammarInteractionLines span branch) ++
      ["    end"]
  | .guard predicate body =>
      ["    opt where_ " ++ predicate] ++ grammarInteractionLines span body ++ ["    end"]
  | .ref production =>
      ["    Note over " ++ span ++ ": production " ++ production]
  | .repeat body =>
      ["    loop repeat"] ++ grammarInteractionLines span body ++ ["    end"]

-- Foreign tasks must use their owning specification, even on an ID collision.
def interactionMermaid (task : TaskRequirement) (requirements : RequirementSpec) : String :=
  let grammar? := requirements.grammars.find? (·.task == task.id)
  let messageNames := grammar?.map (fun grammar => (grammarAtoms grammar.body).map (·.message)) |>.getD []
  let actors := interactionActors task messageNames requirements.messages
  joinWithNewline <| ["sequenceDiagram"] ++
    actors.map (fun actor => "    participant " ++ actor) ++
    (grammar?.map (fun grammar => grammarInteractionLines (interactionSpan actors) grammar.body)
      |>.getD ["    Note over " ++ interactionSpan actors ++ ": missing task grammar"])

def jsonStrings (values : List String) : String :=
  "[" ++ String.intercalate "," (values.map fun value => "\"" ++ jsonEscape value ++ "\"") ++ "]"

def ctlAtom (expression : String) : String :=
  "atom(\"" ++ expression ++ "\")"

def propertyCtlFormula (mode : PropertyMode) (expression : String) : String :=
  match mode with
  | .always => "AG " ++ ctlAtom expression
  | .eventually => "AF " ++ ctlAtom expression
  | .never => "AG ¬" ++ ctlAtom expression
  | .preparedFor => "EF " ++ ctlAtom expression

partial def grammarExprJson : GrammarExpr -> String
  | .empty => "{\"kind\":\"empty\"}"
  | .event atom =>
      "{\"kind\":\"event\",\"task\":\"" ++ jsonEscape atom.task ++
      "\",\"src\":\"" ++ jsonEscape atom.src ++ "\",\"dst\":\"" ++ jsonEscape atom.dst ++
      "\",\"message\":\"" ++ jsonEscape atom.message ++ "\"}"
  | .seq left right =>
      "{\"kind\":\"seq\",\"children\":[" ++ grammarExprJson left ++ "," ++ grammarExprJson right ++ "]}"
  | .choice branches =>
      "{\"kind\":\"choice\",\"children\":[" ++ String.intercalate "," (branches.map grammarExprJson) ++ "]}"
  | .parallel left right =>
      "{\"kind\":\"parallel\",\"children\":[" ++ grammarExprJson left ++ "," ++ grammarExprJson right ++ "]}"
  | .thresholdJoin required branches =>
      "{\"kind\":\"thresholdJoin\",\"required\":" ++ toString required ++
      ",\"children\":[" ++ String.intercalate "," (branches.map grammarExprJson) ++ "]}"
  | .guard predicate body =>
      "{\"kind\":\"guard\",\"predicate\":\"" ++ jsonEscape predicate ++
      "\",\"children\":[" ++ grammarExprJson body ++ "]}"
  | .ref task => "{\"kind\":\"ref\",\"task\":\"" ++ jsonEscape task ++ "\"}"
  | .repeat body => "{\"kind\":\"repeat\",\"children\":[" ++ grammarExprJson body ++ "]}"

def tasksJson (source : String) (requirements : RequirementSpec)
    (taskConstraints : List TaskConstraint := []) : String :=
  let items := requirements.tasks.map fun task =>
    let constraints := taskConstraints.filter (·.task == task.id) |>.map fun constraint =>
      "{\"id\":\"" ++ jsonEscape constraint.id ++ "\",\"predicate\":\"" ++
      jsonEscape constraint.predicate ++ "\",\"formula\":\"" ++
      jsonEscape (propertyCtlFormula .always constraint.predicate) ++
      "\",\"origin\":\"Requirements.lean where_\"}"
    let properties := requirements.properties.filter (·.task == task.id) |>.map fun property =>
      "{\"name\":\"" ++ jsonEscape property.name ++ "\",\"mode\":\"" ++
      jsonEscape (propertyModeName property.mode) ++ "\",\"expression\":\"" ++
      jsonEscape property.expression ++ "\",\"formula\":\"" ++
      jsonEscape (propertyCtlFormula property.mode property.expression) ++
      "\",\"origin\":\"Requirements.lean property\"}"
    let states := task.states.map fun state =>
      "{\"id\":\"" ++ jsonEscape state.id ++ "\",\"label\":\"" ++ jsonEscape state.label ++
      "\",\"group\":\"" ++ jsonEscape state.group ++ "\",\"terminal\":" ++
      (if state.terminal then "true" else "false") ++ "}"
    let transitions := task.transitions.map fun transition =>
      let schema? := requirements.messages.find? (·.name == transition.message)
      let src := schema?.map (·.src) |>.getD "Actor"
      let dst := schema?.map (·.dst) |>.getD "Actor"
      let fields := schema?.map (fun schema => schema.fields.map fun field =>
        "{\"number\":" ++ toString field.number ++ ",\"name\":\"" ++ jsonEscape field.name ++
        "\",\"type\":\"" ++ jsonEscape field.scalar.protoName ++ "\"}") |>.getD []
      "{\"src\":\"" ++ jsonEscape transition.src ++ "\",\"dst\":\"" ++
      jsonEscape transition.dst ++ "\",\"message\":\"" ++ jsonEscape transition.message ++
      "\",\"source_actor\":\"" ++ jsonEscape src ++ "\",\"destination_actor\":\"" ++
      jsonEscape dst ++ "\",\"probability\":\"" ++ toString transition.probabilityNum ++ "/" ++
      toString transition.probabilityDen ++ "\",\"dwell_ms\":" ++ toString transition.dwellMs ++
      ",\"fields\":[" ++ String.intercalate "," fields ++ "]}"
    let grammar? := requirements.grammars.find? (·.task == task.id)
    let entry := grammar?.map (·.entry) |>.getD task.initialState
    let terminals := grammar?.map (·.terminals) |>.getD []
    "{\"id\":\"" ++ jsonEscape task.id ++ "\",\"title\":\"" ++ jsonEscape task.title ++
    "\",\"entry\":\"" ++ jsonEscape entry ++ "\",\"terminals\":" ++ jsonStrings terminals ++
    ",\"actors\":" ++ jsonStrings task.actors ++ ",\"states\":[" ++ String.intercalate "," states ++
    "],\"transitions\":[" ++ String.intercalate "," transitions ++
    "],\"grammar\":" ++ (grammar?.map (fun grammar => grammarExprJson grammar.body) |>.getD "null") ++
    ",\"properties\":[" ++ String.intercalate "," properties ++
    "],\"interaction_mermaid\":\"" ++ jsonEscape (interactionMermaid task requirements) ++
    "\",\"state_mermaid\":\"" ++ jsonEscape (stateMachineMermaid task) ++
    "\",\"constraints\":[" ++ String.intercalate "," constraints ++ "]}"
  "{\"source\":\"" ++ jsonEscape source ++ "\",\"validation\":{\"errors\":" ++
    toString (validateRequirementSpec requirements).length ++ ",\"warnings\":0},\"tasks\":[" ++
    String.intercalate "," items ++ "]}"

end LeanFM.TasksJson
