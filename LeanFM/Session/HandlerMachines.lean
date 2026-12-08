import Lean
import LeanFM.Session.HandlerCtl

/-! # Writing a project's handler machines

Clause `selfhost.mcp.protocol-view.handler-machine`. `#write_handler_machines "path"` evaluates every
definition of type `List LeanFM.Session.MachineView` made in the file being elaborated (not in its
imports) and writes them, by name, to `path` as `machinesJson`. A project's handler check
ends with it, so the report comes from the project's own Lean, elaborated once with its handlers and
protocol. With no such definition it writes nothing and says so. -/

namespace LeanFM.Session
open Lean Elab Command

/-- The value of a `List MachineView` constant, run by Lean's evaluator. -/
unsafe def evalMachinesUnsafe (n : Name) : CommandElabM (List MachineView) := do
  match (← getEnv).evalConst (List MachineView) (← getOptions) n with
  | .ok v => pure v
  | .error e => throwError "{n}: {e}"

@[implemented_by evalMachinesUnsafe]
opaque evalMachines (n : Name) : CommandElabM (List MachineView)

/-- `#write_handler_machines "path"`: this file's machines, written to `path`. -/
syntax (name := writeHandlerMachinesCmd) "#write_handler_machines " str : command

@[command_elab writeHandlerMachinesCmd]
def elabWriteHandlerMachines : CommandElab := fun stx => do
  let path := stx[1].isStrLit?.getD ""
  let env ← getEnv
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``MachineView)
  -- the definitions of this file, by name
  let ours := env.constants.map₂.toList.filterMap fun (n, ci) =>
    if !n.isInternal && ci.type == ty then some n else none
  let ours := ours.toArray.qsort (fun a b => a.toString < b.toString)
  if ours.isEmpty then
    logInfo m!"handler machines: none defined"
    return
  let mut all : List MachineView := []
  for n in ours do
    all := all ++ (← evalMachines n)
  IO.FS.writeFile path ((machinesJson all).pretty ++ "\n")
  logInfo m!"handler machines: {all.length} written to {path}"

end LeanFM.Session
