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

/-- How many constructors the inductive type of constructor `c` has. -/
def ctorCount (c : Name) : CoreM Nat := do
  let .ctorInfo ci ← getConstInfo c | return 0
  let .inductInfo ind ← getConstInfo ci.induct | return 0
  return ind.ctors.length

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
      if (← ctorCount c) == 1 then return mkConst ``Bool.true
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

/-- The inductive type a type reduces to, if it does. -/
def inductiveOf (ty : Expr) : MetaM (Option Name) := do
  let some n := (← whnf ty).getAppFn.constName? | return none
  match ← getConstInfo n with
  | .inductInfo _ => return some n
  | _ => return none

/-- `sent% out "Message"`: whether a handler's output `out` (its reply `ρ`, its outgoing list
`List ω`, or both as `ρ × List ω`) sends `Message`: the reply is the constructor whose capitalized
name ends it, or some outgoing message is. Refused when no constructor of either type ends the
name, or more than one does. -/
syntax (name := sentTerm) "sent% " term:max str : term

@[term_elab sentTerm]
def elabSent : TermElab := fun stx _ => do
  match stx with
  | `(sent% $r $m) =>
    let e ← elabTerm r none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ty ← whnf (← instantiateMVars (← inferType e))
    let msg := m.getString
    let listArg (t : Expr) : MetaM (Option Expr) := do
      let t ← whnf t
      pure (if t.isAppOfArity ``List 1 then some t.appArg! else none)
    -- the reply's type and the outgoing element's type, whichever the output has
    let (reply, out) ← match ← listArg ty with
      | some w => pure (none, some w)
      | none =>
        if ty.isAppOfArity ``Prod 2 then
          match ← listArg ty.appArg! with
          | some w => pure (some ty.appFn!.appArg!, some w)
          | none => pure (some ty, none)
        else pure (some ty, none)
    let ctorsOf (t? : Option Expr) : TermElabM (List Name) := do
      let some t := t? | return []
      let some n ← inductiveOf t | return []
      replyCtorsEnding n msg
    let rc ← ctorsOf reply
    let oc ← ctorsOf out
    let rs ← exprToSyntax e
    -- a type of one constructor needs no match: every value is that constructor
    let isC (c : Name) (x : Term) : TermElabM Term := do
      if (← ctorCount c) == 1 then `((fun _ => true) $x) else
      `(match $x:term with | $(mkIdent c):ident .. => true | _ => false)
    match rc, oc with
    | [c], [] =>
      let x ← if out.isSome then `(($rs).1) else pure rs
      elabTerm (← isC c x) (some (mkConst ``Bool))
    | [], [c] =>
      let x ← if reply.isSome then `(($rs).2) else pure rs
      let y := mkIdent `y
      elabTerm (← `(($x).any fun $y => $(← isC c y))) (some (mkConst ``Bool))
    | [], [] => throwError "sent%: no reply or outgoing constructor of {ty}, capitalized, ends {msg}"
    | _, _ => throwError "sent%: {rc.length + oc.length} constructors of {ty} end {msg}"
  | _ => throwUnsupportedSyntax

end LeanFM.Session
