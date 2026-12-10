import Lean
import LeanFM.Session.HandlerCtl

/-! # Writing a project's handler machines

Clause `selfhost.mcp.protocol-view.handler-machine`. `#write_handler_machines "path"` evaluates every
definition of type `List LeanFM.Session.MachineView` made in the file being elaborated, and in the
modules named after `modules` (a project's own modules the check imports rather than pastes), and writes them, by name, to `path` as `machinesJson`. A project's handler check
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

/-- `#write_handler_machines "path" (modules M...)?`: this file's machines, and those of the named modules,
written to `path`. -/
syntax (name := writeHandlerMachinesCmd) "#write_handler_machines " str (" modules" ident+)? : command

@[command_elab writeHandlerMachinesCmd]
def elabWriteHandlerMachines : CommandElab := fun stx => do
  let path := stx[1].isStrLit?.getD ""
  let env ← getEnv
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``MachineView)
  -- the definitions of this file, and of the modules named after `modules`, by name (an optional
  -- sequence is one node holding its parts: the word, then the names)
  let mods : List Name := stx[2][1].getArgs.toList.map (·.getId)
  let fromMods := mods.filterMap fun m => env.getModuleIdx? m
  let here := env.constants.map₂.toList.filterMap fun (n, ci) =>
    if !n.isInternal && ci.type == ty then some n else none
  let imported := env.constants.map₁.toList.filterMap fun (n, ci) =>
    if !n.isInternal && ci.type == ty && (env.getModuleIdxFor? n).any (fromMods.contains ·) then some n else none
  let ours := here ++ imported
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
