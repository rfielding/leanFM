import LeanFM.Inductive
import Lean

/-!
# Houdini as a proof tactic (selfhost.logic.houdini-tactic)

`LeanFM.Inductive.houdini` keeps the candidate invariants a bounded domain does not refute: evidence
for one instance. The `houdini` tactic keeps the candidates it can *prove* inductive, so what it keeps
holds for every instance.

On a goal `∀ s, S.toSpec.Reachable s → p s`, `houdini [c₁, …, cₙ]` starts with every candidate kept.
Each round it tries to prove, for each kept candidate `c`, that `c` holds in every initial state and
that every action, from a state where all kept candidates hold, reaches only states where `c` holds:
one goal per initial state and per action, each closed by the obligation tactic (`using tac`, or by
default `simp_all`, `omega` and `grind`). A candidate with any goal left open is dropped, and the
round repeats until none is dropped. Then `LeanFM.Inductive.invariant` gives the conjunction of the
kept candidates in every reachable state, and `p` is proved from it.

Houdini over a prover is sound, not complete: a goal the automation cannot close drops its candidate
even when the candidate is true. So the tactic reports each candidate dropped with its first open
goal; when `p` does not follow, it fails listing them, for a person or an assistant to prove.
-/

register_option houdini.goalHeartbeats : Nat := {
  defValue := 50000
  descr := "the heartbeats (in thousands, as maxHeartbeats counts them) houdini gives one obligation before it leaves the obligation open"
}

register_option houdini.grindInstances : Nat := {
  defValue := 20000
  descr := "the E-matching instances grind may generate on one houdini obligation, when its own default is not enough"
}

register_option houdini.grindGen : Nat := {
  defValue := 20
  descr := "the term generation grind may reach on one houdini obligation, when its own default is not enough"
}

namespace LeanFM.Inductive.Tactic

open Lean Elab Tactic Meta


/-- An if over functions, applied: the if of the applications. -/
theorem ite_app {α β : Sort _} (c : Prop) [Decidable c] (f g : α → β) (a : α) :
    (if c then f else g) a = if c then f a else g a := by
  split <;> rfl

/-! ### Lists read by index

A TLA+ function over processes is a list here, read with `l[i]!` and written with `l.set i v`. These
rewrite a read after a write into an if, and `any`/`all` into the same index form, so the facts a
candidate states per index meet the guards an action states over the whole list. -/

theorem getElem!_set_ite {α : Type _} [Inhabited α] (l : List α) (i j : Nat) (a : α) :
    (l.set i a)[j]! = if i = j ∧ j < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> split <;> simp_all <;> omega

theorem any_idx {α : Type _} [Inhabited α] (l : List α) (p : α → Bool) :
    l.any p = true ↔ ∃ i, i < l.length ∧ p l[i]! = true := by
  rw [List.any_eq_true]; constructor
  · rintro ⟨x, hx, h⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, by rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩
  · rintro ⟨i, hi, h⟩
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    exact ⟨_, List.getElem_mem hi, h⟩

theorem all_idx {α : Type _} [Inhabited α] (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ i, i < l.length → p l[i]! = true := by
  rw [List.all_eq_true]; constructor
  · intro h i hi; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (List.getElem_mem hi)
  · intro h x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i hi
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

/-- Take apart every hypothesis that is an `∃`, an `∧` or an `∨` (which state and action the step
came from, and what its guard said), as often as that makes new ones, one goal per case of an `∨`,
then substitute every variable an equation determines. -/
partial def destruct (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOf ``Exists || ty.isAppOf ``And || ty.isAppOf ``Or then
      let subgoals ← g.cases d.fvarId
      return (← subgoals.toList.mapM fun s => destruct s.mvarId).flatten
  return [g]

elab "houdini_destruct" : tactic => do
  let gs ← (← getMainGoal).withContext do destruct (← getMainGoal)
  replaceMainGoal gs
  evalTactic (← `(tactic| all_goals try subst_vars))

/-- The last resort on an obligation: read lists by index (`getElem!_set_ite`, `any_idx`, `all_idx`),
take membership of an action's results apart, drop `decide` wrappers and push negations inward (a
negated existential becomes a fact for every index, which `grind` instantiates), then `grind`. -/
syntax "houdini_lists" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| houdini_lists $[[$ns,*]]?) => do
  let ns := (ns.map (·.getElems)).getD #[]
  `(tactic| (
  try simp only [$ns,*, LeanFM.Inductive.Tactic.getElem!_set_ite, LeanFM.Inductive.Tactic.any_idx,
    LeanFM.Inductive.Tactic.all_idx, List.length_set, List.mem_append, List.mem_ite_nil_right,
    List.mem_ite_nil_left, List.mem_filterMap, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Option.some.injEq,
    LeanFM.Inductive.Tactic.ite_app, Bool.not_eq_true', Bool.eq_false_iff, Bool.and_eq_true,
    Bool.or_eq_true, ne_eq, decide_eq_true_eq] at *
  all_goals try houdini_destruct
  all_goals try simp only [LeanFM.Inductive.Tactic.getElem!_set_ite, LeanFM.Inductive.Tactic.any_idx,
    LeanFM.Inductive.Tactic.all_idx, List.length_set, Bool.not_eq_true', Bool.eq_false_iff,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq, not_and, not_exists] at *
  all_goals grind))

/-- The default obligation tactic: take the hypotheses apart, then simplify with every hypothesis,
then linear arithmetic, then `grind`. -/
macro "houdini_auto" : tactic => `(tactic| (
  try houdini_destruct
  all_goals first
    | (simp_all; done)
    | grind
    | (simp_all <;> omega)))


/-- `houdini [c₁, …, cₙ]` proves `∀ s, S.toSpec.Reachable s → p s` from the candidates it can prove
inductive; `houdini [c₁, …, cₙ] using tac` closes each obligation with `tac`; `unfolding [f, g]` unfolds the
model's own definitions in every obligation before the obligation tactic runs. -/
syntax (name := houdiniTac) "houdini " "[" term,* "]" (" unfolding " "[" ident,* "]")? (" using " tacticSeq)? : tactic

/-- The search `S` and the property `p` of a goal `∀ s, S.toSpec.Reachable s → p s`. -/
def goalParts (goal : Expr) : MetaM (Expr × Expr) :=
  forallBoundedTelescope goal (some 2) fun xs body => do
    unless xs.size == 2 do
      throwError "houdini: the goal must be ∀ s, S.toSpec.Reachable s → p s"
    let hyp ← whnfR (← inferType xs[1]!)
    let args := hyp.getAppArgs
    unless hyp.isAppOf ``LeanFM.Refinement.Spec.Reachable && args.size == 3 do
      throwError "houdini: the hypothesis must be S.toSpec.Reachable s, not{indentExpr hyp}"
    let spec := args[1]!
    unless spec.isAppOf ``LeanFM.Inductive.Search.toSpec do
      throwError "houdini: the specification must be S.toSpec for a LeanFM.Inductive.Search S"
    return (spec.appArg!, ← mkLambdaFVars #[xs[0]!] body)

/-- Run `x` with its own budget of `houdini.goalHeartbeats`, counted from now. -/
def budgeted (x : TacticM α) : TacticM α := do
  let n := houdini.goalHeartbeats.get (← getOptions)
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) x

/-- What is left open of one obligation: each goal the obligation tactic did not close, printed.
The state is restored, so trying leaves nothing behind. -/
def openGoals (S : Expr) (mk : Term → TacticM Term) (split tac : TSyntax ``Lean.Parser.Tactic.tacticSeq)
    (fallback : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) := none) :
    TacticM (Nat × Array MessageData × Option Expr) := do
  let saved ← saveState
  try
    -- the search as syntax is made after saving, since restoring forgets what stands for it
    let ty ← Tactic.elabTerm (← mk (← Term.exprToSyntax S)) (some (mkSort .zero))
    let m ← mkFreshExprMVar ty
    setGoals [m.mvarId!]
    -- a timeout is a runtime exception, which try does not catch: each step gets its own budget of
    -- heartbeats, and running out of it leaves the goal open
    let split? ← tryCatchRuntimeEx (budgeted do withoutRecover <| evalTactic (← `(tactic| ($split))); pure true)
      fun _ => pure false
    if !split? then return (1, #[m!"the obligation could not be split by action:{indentExpr ty}"], none)
    let mut left : Array MessageData := #[]
    let goals ← getGoals
    for g in goals do
      setGoals [g]
      let shown : MessageData := .ofFormat (← ppGoal g)
      let attempt (t : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Bool := do
        let before ← saveState
        let ok ← tryCatchRuntimeEx
          (budgeted do withoutRecover <| evalTactic (← `(tactic| ($t))); pure (← getGoals).isEmpty)
          fun _ => pure false
        unless ok do before.restore
        return ok
      -- reading lists by index first, cheap when it works; then the obligation tactic, from the goal
      -- again, with a budget of its own
      let closed ← match fallback with
        | some f => if ← attempt f then pure true else attempt tac
        | none => attempt tac
      unless closed do left := left.push shown
    -- every goal closed: the obligation's proof, kept for the final step when it needs nothing the
    -- restore forgets
    let pf ← instantiateMVars m
    return (goals.length, left, if left.isEmpty && !pf.hasMVar then some pf else none)
  finally
    saved.restore

/-- The kept candidates as one invariant, `fun s => c₁ s ∧ … ∧ cₖ s` (`True` when none is kept). -/
def conj (cs : Array Term) : TermElabM Term := do
  if cs.isEmpty then return ← `(fun _ => True)
  let s := mkIdent `s
  let parts ← cs.mapM fun c => `($c $s)
  let body ← parts[:parts.size - 1].foldrM (fun x acc => `($x ∧ $acc)) parts.back!
  `(fun $s => $body)

/-- Houdini on the main goal with the candidates `cands`, the names `extra` to unfold and the obligation
tactic `using?` (none: the default): proves the goal and answers the candidates kept, or fails with the
report. The report is logged when `log` is set. -/
def houdiniCore (cands : Array Term) (extra : Array Ident)
    (using? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) (log := true) : TacticM (Array Term) := withMainContext do
  let tac : TSyntax ``Lean.Parser.Tactic.tacticSeq ← match using? with
    | none => `(Lean.Parser.Tactic.tacticSeq| houdini_auto)
    | some t => pure t
  let (S, p) ← goalParts (← getMainTarget)
  -- with unfolding and no using: the default, with the same names rewritten again after the
  -- hypotheses are taken apart (substituting the step's result exposes them)
  let tac ← if using?.isSome || extra.isEmpty then pure tac else do
    let env ← getEnv
    -- the state's fields read through an if (each projection of the state structure), an if over
    -- functions applied, some a = some b as a = b, and membership of a literal list as an or
    let σ ← whnfR (← inferType S)
    let projs : Array Name := match σ.appArg!.getAppFn.constName? with
      | some sn => if isStructure env sn then (getStructureFields env sn).map (sn ++ ·) else #[]
      | none => #[]
    let projLemmas ← projs.mapM fun f => `(Lean.Parser.Tactic.simpLemma| apply_ite $(mkIdent f))
    let general ← #[``ite_app, ``Option.some.injEq, ``List.mem_cons, ``List.mem_singleton,
      ``List.not_mem_nil, ``or_false].mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
    let named ← extra.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
    let ls := named ++ projLemmas ++ general
    -- grind gets the definitions among the names, so it can unfold them where a case split exposes them
    let defs : Array Ident ← extra.filterM fun (i : Ident) => do
      match (← observing? (realizeGlobalConstNoOverload i)) with
      | some n => pure (env.find? n matches some (.defnInfo _))
      | none => pure false
    let gs ← defs.mapM fun i => `(Lean.Parser.Tactic.grindParam| $i:ident)
    let inst := Syntax.mkNumLit (toString (houdini.grindInstances.get (← getOptions)))
    let gen := Syntax.mkNumLit (toString (houdini.grindGen.get (← getOptions)))
    `(Lean.Parser.Tactic.tacticSeq|
      try simp only [$ls,*] at *
      all_goals try houdini_destruct
      all_goals try simp only [$ls,*] at *
      all_goals try houdini_destruct
      all_goals first
        | (simp_all; done)
        | grind [$gs,*]
        -- the candidates kept are hypotheses grind instantiates freely: more room for that
        | grind (instances := $inst) (gen := $gen) [$gs,*]
        | (simp_all <;> omega))
  -- unfold the search when it is a definition, so its initial states and actions are literals
  let fixed ← #[``List.forall_mem_cons, ``List.not_mem_nil, ``false_implies, ``implies_true, ``and_true].mapM
    fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let named ← extra.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  let lemmas ← match S.getAppFn.constName? with
    | some n => pure (#[← `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)] ++ named ++ fixed)
    | none => pure (named ++ fixed)
  let split ← `(Lean.Parser.Tactic.tacticSeq|
    try simp only [$lemmas,*]
    try and_intros
    all_goals intros
    all_goals try and_intros)
  -- the last resort on each goal, with the unfolded names, unless a tactic of one's own is given
  let fallback ← if using?.isSome then pure none else some <$>
    `(Lean.Parser.Tactic.tacticSeq| houdini_lists [$named,*])
  let mut kept := cands
  let mut dropped : Array (Term × Nat × Array MessageData) := #[]
  -- the proofs of the last round's obligations, one pair per candidate kept
  let mut proofs : Array (Option Expr × Option Expr) := #[]
  for _ in [0:cands.size + 1] do
    let inv ← conj kept
    let mut out : Array (Term × Nat × Array MessageData) := #[]
    proofs := #[]
    for c in kept do
      let initTy := fun (S : Term) => `(∀ x ∈ ($S).init, $c x)
      let stepTy := fun (S : Term) => `(∀ a ∈ ($S).actions, ∀ x, $inv x → ∀ y ∈ a.2 x, $c y)
      let (n₁, l₁, p₁) ← openGoals S initTy split tac fallback
      let (n₂, l₂, p₂) ← openGoals S stepTy split tac fallback
      if 0 < l₁.size + l₂.size then out := out.push (c, n₁ + n₂, l₁ ++ l₂)
      proofs := proofs.push (p₁, p₂)
    if out.isEmpty then break
    dropped := dropped ++ out
    kept := kept.filter fun c => !out.any (·.1 == c)
  let report := m!"houdini: kept {kept.toList}" ++
    dropped.foldl (fun acc (c, n, open_) =>
      acc ++ m!"\ndropped {c}: {n - open_.size} of {n} goals proved; open:" ++
        open_.foldl (fun a g => a ++ indentD g) m!"") m!""
  if log then logInfo report
  let inv ← conj kept
  let Sstx ← Term.exprToSyntax S
  let close ← match fallback with
    | some f => `(Lean.Parser.Tactic.tacticSeq| first | (($f); done) | ($tac))
    | none => pure tac
  let final ← `(tactic| (
    intro s hs
    have hK := LeanFM.Inductive.invariant $Sstx $inv (by ($split); all_goals ($close)) (by ($split); all_goals ($close)) s hs
    try simp only [] at hK
    first | (simp_all; done) | grind | exact hK))
  -- the obligations proved in the last round, reused when every one has a proof whose constants
  -- all exist (none made by a tactic and forgotten since)
  let env ← getEnv
  let reuse? : Option (Array (Expr × Expr)) := proofs.mapM fun
    | (some a, some b) => if (a.getUsedConstants ++ b.getUsedConstants).all env.contains then some (a, b) else none
    | _ => none
  let reused ← match reuse? with
    | some ps => do
      let x := mkIdent `x; let hx := mkIdent `hx; let a := mkIdent `a; let ha := mkIdent `ha
      let y := mkIdent `y; let hy := mkIdent `hy
      let inits ← ps.mapM fun (i, _) => do `($(← Term.exprToSyntax i) $x $hx)
      let steps ← ps.mapM fun (_, t) => do `($(← Term.exprToSyntax t) $a $ha $x $hx $y $hy)
      let tup (xs : Array Term) : TacticM Term :=
        if xs.isEmpty then `(trivial) else if xs.size == 1 then pure xs[0]! else `(⟨$xs,*⟩)
      let hi ← `(fun $x $hx => $(← tup inits))
      let hs ← `(fun $a $ha $x $hx $y $hy => $(← tup steps))
      let saved ← saveState
      try
        evalTactic (← `(tactic| (
          intro s hs
          have hK := LeanFM.Inductive.invariant $Sstx $inv $hi $hs s hs
          try simp only [] at hK
          first | (simp_all; done) | grind | exact hK)))
        pure true
      catch _ => saved.restore; pure false
    | none => pure false
  if reused then return kept
  try
    evalTactic final
  catch e =>
    throwError m!"houdini: {p} does not follow from the candidates kept (Lean: {e.toMessageData})\n{report}"
  return kept

@[tactic houdiniTac] def evalHoudini : Tactic := fun stx => do
  -- stx: "houdini" "[" candidates "]" (unfolding [names])? (using tac)?
  let cands : Array Term := stx[2].getSepArgs.map (⟨·⟩)
  let extra : Array Ident := if stx[4].isNone then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  let using? := if stx[5].isNone then none else some ⟨stx[5][1]⟩
  discard <| houdiniCore cands extra using?

end LeanFM.Inductive.Tactic
