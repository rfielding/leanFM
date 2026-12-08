import Lean

/-! # A handler's reply, matched by the message it ends

Clause `selfhost.requirements.openspec.handler-scenarios`. An OpenSpec scenario whose WHEN message
is bound to a handler (`handled by`) is decided by running the handler, and its THEN names the
reply message the server sends. A handler's reply constructor, capitalized, ends the name of
exactly one reply message (clause `selfhost.session.handler-binding`), so the message names the
constructor. `reply_ends% r "MovePlayed"` is `true` exactly when `r` was built by the constructor
whose capitalized name ends `MovePlayed` (`played`); it is refused when no constructor of `r`'s
type ends the name, or more than one does. scripts/scenario_check.py writes one per scenario. -/

namespace LeanFM.Session
open Lean Elab Term Meta

/-- The words of a rendered state's line, split at whitespace: a state after is compared with the
words a scenario writes after its colon, so line breaks and spacing in the Markdown do not count. -/
def scenarioWords (line : String) : List String :=
  ((line.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (!·.isEmpty)

/-- The constructors of inductive type `rn` whose capitalized names end `msg`. -/
def replyCtorsEnding (rn : Name) (msg : String) : CoreM (List Name) := do
  let .inductInfo ind ← getConstInfo rn | throwError "{rn} is not an inductive type"
  return ind.ctors.filter fun c => msg.endsWith (c.componentsRev.headD c).toString.capitalize

/-- `reply_ends% r "Message"`: whether reply `r` is the constructor whose capitalized name ends
`Message`. -/
syntax (name := replyEndsTerm) "reply_ends% " term:max str : term

@[term_elab replyEndsTerm]
def elabReplyEnds : TermElab := fun stx _ => do
  match stx with
  | `(reply_ends% $r $m) =>
    let e ← elabTerm r none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ty ← whnf (← instantiateMVars (← inferType e))
    let some rn := ty.getAppFn.constName? |
      throwError "reply_ends%: the reply's type {ty} is not an inductive type"
    let msg := m.getString
    match ← replyCtorsEnding rn msg with
    | [c] =>
      let rs ← exprToSyntax e
      elabTerm (← `(match $rs:term with | $(mkIdent c):ident .. => true | _ => false)) (some (mkConst ``Bool))
    | [] => throwError "reply_ends%: no constructor of {rn}, capitalized, ends {msg}"
    | cs => throwError "reply_ends%: {cs.length} constructors of {rn} end {msg}"
  | _ => throwUnsupportedSyntax

/-- `scenario_case% d e s => body`: open the state a scenario's GIVEN gives. `e` is
`scenarioState`'s answer, an `Option`. Its state is bound to `s` in `body`: the state itself, or,
when it is a dependent pair `(c : C) × σ c` (constants the GIVEN writes, such as a board's size),
the pair's state, so `body` is elaborated with `c` fixed by that scenario. `none` gives `d`. -/
syntax (name := scenarioCaseTerm) "scenario_case% " term:max term:max ident " => " term : term

@[term_elab scenarioCaseTerm]
def elabScenarioCase : TermElab := fun stx expected? => do
  match stx with
  | `(scenario_case% $d $e $x => $body) =>
    let ee ← elabTerm e none
    synthesizeSyntheticMVarsNoPostponing
    let ty ← whnf (← instantiateMVars (← inferType ee))
    unless ty.isAppOfArity ``Option 1 do
      throwError "scenario_case%: scenarioState's answer has type {ty}, not an Option"
    let st ← whnf ty.appArg!
    let es ← exprToSyntax ee
    let open_ ← if st.isAppOfArity ``Sigma 2 || st.isAppOfArity ``PSigma 2 then
        `(match $es:term with | some ⟨_, $x:ident⟩ => $body | none => $d)
      else `(match $es:term with | some $x:ident => $body | none => $d)
    elabTerm open_ expected?
  | _ => throwUnsupportedSyntax

end LeanFM.Session
