import LeanFM.InductiveTactic

/-!
# Houdini that finds its own candidates (selfhost.logic.houdini-synthesis)

`houdini [c₁, …, cₙ]` proves an invariant from candidates a person writes. `houdini?` writes them: it
reads the fields of the state structure and the specification's parameters, proposes candidates from
templates (bounds, orders, sums, conservation of counts, implications between field values, per-index
facts over lists, exclusion), and keeps those that a search does not refute, in three filters of
rising cost:

1. the states a search reaches, at each sample of the parameters (by default 1, 2 and 3);
2. Houdini run on the executable specification over those states and their one-field mutations: a
   mutated state where every survivor holds, with a successor where one does not, drops it. Houdini
   never drops a member of an inductive set, so this only removes what no proof could keep;
3. the houdini tactic, which proves what is left, after the survivors not needed for the goal are
   removed (keeping the goal, each other survivor is removed when the goal survives without it).

Only the third is trusted: the search proposes, the proof decides. On success `houdini?` suggests the
`houdini` call it found, so the proof no longer searches.
-/

register_option houdini.searchStates : Nat := {
  defValue := 2000
  descr := "the states houdini? explores at each sample of the parameters"
}

register_option houdini.domainStates : Nat := {
  defValue := 20000
  descr := "the unreached states (mutations and crossings) houdini?'s executable Houdini runs over at each sample, at most"
}

register_option houdini.maxValues : Nat := {
  defValue := 12
  descr := "the distinct values a field may take for houdini? to name them in candidates"
}

register_option houdini.maxCandidates : Nat := {
  defValue := 1500
  descr := "the candidates houdini? generates at most, the templates taken in order"
}

namespace LeanFM.Inductive.Synth

open LeanFM.Inductive

/-! ## What runs on a sample -/

/-- The distinct values each probe gives over the states, each probe stopping at `cap` values. -/
def values (reached : Array σ) (probes : List (σ → List String)) (cap : Nat) : List (List String) :=
  probes.map fun pr => Id.run do
    let mut out : Array String := #[]
    for s in reached do
      for v in pr s do
        if out.size < cap && !out.contains v then out := out.push v
    return out.toList

/-- The least and greatest value of each numeric probe over the states, rendered `min,max`. -/
def ranges (reached : Array σ) (probes : List (σ → Int)) : List String :=
  probes.map fun pr =>
    match reached[0]? with
    | none => "0,0"
    | some s0 =>
      let (lo, hi) := reached.foldl (fun (lo, hi) s => let v := pr s; (min lo v, max hi v)) (pr s0, pr s0)
      s!"{lo},{hi}"

/-- For each pair of numeric probes `a`, `b`: the least `b` over the states where `a` is positive,
rendered as a number, or `-` when `a` is never positive. -/
def condMins (reached : Array σ) (probes : List (σ → Int)) : List String :=
  probes.flatMap fun a => probes.map fun b =>
    match reached.foldl (fun (m : Option Int) s => if (0 : Int) < a s then some (match m with
        | some m => min m (b s) | none => b s) else m) none with
    | some m => toString m
    | none => "-"

/-- The probes of one sample: the reached states, then `ranges`, `condMins` and `values` over them. -/
def probe (S : Search σ) (limit cap : Nat) (vals : List (σ → List String)) (nums : List (σ → Int)) :
    List (List String) :=
  let r := (explore S [] limit).reached
  [ranges r nums, condMins r nums] ++ values r vals cap

/-- The candidates (by name) of a sample true in every reached state. -/
def holding (S : Search σ) (limit : Nat) (cands : List (String × (σ → Bool))) : List String :=
  let r := (explore S [] limit).reached
  (cands.filter fun (_, c) => r.all c).map (·.1)

/-- Houdini over the reached states and their mutations, on every sample. -/
def survivorsAll (samples : List (Search σ × Array σ × Array σ × List (String × (σ → Bool)))) (names : List String) :
    List String :=
  samples.foldl (fun keep (S, r, dom, cands) =>
    (houdini S r dom (cands.filter fun c => keep.contains c.1)).1) names

/-- Filters 1 and 2, and the minimisation: answers the names true in every reached state, those Houdini
keeps over the mutations, and those left after removing each survivor the goal does not need. -/
def pipeline (samples : List (Search σ × (σ → List σ) × (σ → σ → List σ) × List (String × (σ → Bool))))
    (limit domainCap : Nat) (goal : List String) : List (List String) :=
  let prepared := samples.map fun (S, mutate, cross, cands) =>
    let r := (explore S [] limit).reached
    -- each reached state, its mutations, and its crossings with two others (one or two fields taken
    -- from the other state): unreached states built from reached values
    let partners (i : Nat) : List σ :=
      [r[(i * 7919 + 1) % r.size]?, r[(i * 104729 + 3) % r.size]?].filterMap id
    -- (the reached states themselves break no candidate true in all of them, so they are left out)
    let all := r.flatMap (fun s => (mutate s).toArray) ++
      (r.zipIdx.flatMap fun (s, i) => ((partners i).flatMap (cross s)).toArray)
    -- at most domainCap of them, evenly spaced
    let stride := all.size / domainCap + 1
    let dom := if all.size ≤ domainCap then all else
      (all.zipIdx.filter fun (_, i) => i % stride == 0).map (·.1)
    (S, r, dom, cands)
  let names := match samples.head? with | some (_, _, _, cs) => cs.map (·.1) | none => []
  let true1 := prepared.foldl (fun keep (_, r, _, cands) =>
    keep.filter fun n => match cands.find? (·.1 == n) with
      | some (_, c) => r.all c | none => false) names
  let surv := survivorsAll prepared true1
  let minimal :=
    if goal.isEmpty || !goal.all surv.contains then surv else
      -- each other survivor, last first, is removed when every part of the goal survives without it
      surv.reverse.foldl (fun cur n =>
        if goal.contains n then cur else
        let without := cur.filter (· != n)
        let kept := survivorsAll prepared without
        if goal.all kept.contains then without else cur) surv
  [true1, surv, minimal]

end LeanFM.Inductive.Synth

namespace LeanFM.Inductive.Tactic

open Lean Elab Tactic Meta LeanFM.Inductive.Synth

syntax (name := houdiniSynth) "houdini?" (" at " "[" num,* "]")? (" unfolding " "[" ident,* "]")?
  (" using " tacticSeq)? : tactic

unsafe def evalStringssUnsafe (e : Expr) : MetaM (List (List String)) := do
  evalExpr (List (List String)) (← inferType e) e
@[implemented_by evalStringssUnsafe] opaque evalStringss (e : Expr) : MetaM (List (List String))

/-- What a field holds, as far as the templates go. -/
inductive Kind where
  | num (int : Bool)
  | val (ty : String)
  | list (elem : Option Kind)
  | other
deriving Inhabited, BEq

/-- Whether values of `ty` can be compared and printed back as terms (`DecidableEq` and `Repr`). -/
def comparable (ty : Expr) : MetaM Bool := do
  let ok (c : Name) : MetaM Bool := do
    try return (← synthInstance? (← mkAppM c #[ty])).isSome catch _ => return false
  return (← ok ``DecidableEq) && (← ok ``Repr)

partial def kindOf (ty : Expr) : MetaM Kind := do
  let ty ← whnfR ty
  if ty.isConstOf ``Nat then return .num false
  if ty.isConstOf ``Int then return .num true
  if ty.isConstOf ``Bool then return .val "Bool"
  if ty.isConstOf ``String then return .val "String"
  -- an enumeration (every constructor without fields), and an option of a number or a value
  if let some n := ty.constName? then
    if let some (.inductInfo ii) := (← getEnv).find? n then
      if ii.numParams == 0 && ii.numIndices == 0 && !ii.isRec && !ii.ctors.isEmpty then
        let nullary ← ii.ctors.allM fun c => do
          return match (← getEnv).find? c with
            | some (.ctorInfo ci) => ci.numFields == 0
            | _ => false
        if nullary && (← comparable ty) then return .val n.toString
  if ty.isAppOfArity ``Option 1 then
    match ← kindOf ty.appArg! with
    | .num _ | .val _ => if ← comparable ty then return .val "Option" else return .other
    | _ => return .other
  if ty.isAppOfArity ``List 1 then
    let e ← kindOf ty.appArg!
    return .list (match e with | .num false => some (.num false) | .num true => some (.num true)
                               | .val t => some (.val t) | _ => none)
  return .other

/-- Parse `text` as a term. -/
def parseTerm (text : String) : TacticM (Option Term) := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok stx => return some ⟨stx⟩
  | .error _ => return none

/-- Elaborate `text` against `ty`, answering none when it does not elaborate. -/
def elabText (text : String) (ty : Expr) : TacticM (Option Expr) := do
  let some stx ← parseTerm text | return none
  let saved ← saveState
  try
    let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasSorry then saved.restore; return none
    return some e
  catch _ =>
    saved.restore
    return none

/-- A candidate `σ → Prop` as `σ → Bool`, when it is decidable. -/
def decideCand (σ c : Expr) : MetaM (Option Expr) := do
  try
    withLocalDeclD `s σ fun s => do
      let body ← mkDecide (← whnfCore (mkApp c s)).headBeta
      return some (← mkLambdaFVars #[s] body)
  catch _ => return none

/-- The parts of a conjunction. -/
partial def andParts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then andParts e.appFn!.appArg! ++ andParts e.appArg! else [e]

def mkStrLit' (s : String) : Expr := mkStrLit s

/-- The samples of the parameters: every combination of `vals` for up to two parameters, the diagonal
beyond. -/
def samplesOf (k : Nat) (vals : List Nat) : List (List Nat) :=
  if k == 0 then [[]]
  else if k ≤ 2 then (List.range k).foldl (fun acc _ => acc.flatMap fun t => vals.map (t ++ [·])) [[]]
  else vals.map fun v => List.replicate k v

@[tactic houdiniSynth] def evalHoudiniSynth : Tactic := fun stx =>
  -- the search and the candidates are bounded by houdini.searchStates and houdini.maxCandidates, and
  -- each proof obligation by houdini.goalHeartbeats; the command's own limit does not apply
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := max c.maxRecDepth 100000 }) <|
  withMainContext do
  let atVals : List Nat :=
    if stx[1].isNone then [1, 2, 3] else (stx[1][2].getSepArgs.map fun n => n.isNatLit?.getD 0).toList
  let extra : Array Ident := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  let using? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) := if stx[3].isNone then none else some ⟨stx[3][1]⟩
  let limit := houdini.searchStates.get (← getOptions)
  let maxVals := houdini.maxValues.get (← getOptions)
  let maxCands := houdini.maxCandidates.get (← getOptions)
  let (S, p) ← goalParts (← getMainTarget)
  let σ := (← whnfR (← inferType S)).appArg!
  -- the parameters: the variables of S, each a Nat
  let params := (Lean.collectFVars {} S).fvarIds
  let mut pnames : Array String := #[]
  for fv in params do
    let d ← fv.getDecl
    unless (← whnfR d.type).isConstOf ``Nat do
      throwError "houdini?: the specification depends on {d.userName} : {d.type}, which cannot be sampled"
    if d.userName.hasMacroScopes then
      throwError "houdini?: the parameter {d.userName} has no name a candidate can use"
    pnames := pnames.push d.userName.toString
  let samples := samplesOf params.size atVals
  let subst (e : Expr) (t : List Nat) : Expr := e.replaceFVars (params.map mkFVar) (t.toArray.map mkNatLit)
  -- the fields of the state: (accessor text, kind)
  let env ← getEnv
  -- a field of a nested structure is read through its path (s.dir.dirty), and a field of the
  -- structures in a list as the list of its values (s.cars.map (·.floor)), which is read only
  let fields : Array (String × Kind) ← match σ.getAppFn.constName? with
    | some sn =>
      if isStructure env sn then
        withLocalDeclD `s σ fun s => do
          let mut out : Array (String × Kind) := #[]
          for f in getStructureFields env sn do
            let fe ← mkProjection s f
            let fty ← whnfR (← inferType fe)
            let k ← kindOf fty
            if k != .other && k != .list none then out := out.push (s!"s.{f}", k); continue
            -- a list of lists: each inner list's length, and its head when its elements compare
            if fty.isAppOfArity ``List 1 && fty.appArg!.isAppOfArity ``List 1 then
              out := out.push (s!"(s.{f}.map List.length)", .list (some (.num false)))
              let hk ← kindOf (← mkAppM ``Option #[fty.appArg!.appArg!])
              if hk != .other then out := out.push (s!"(s.{f}.map List.head?)", .list (some hk))
              continue
            let structOf (e : Expr) : Option Name :=
              e.getAppFn.constName?.bind fun n => if isStructure env n then some n else none
            let sub? : Option (Name × Bool) :=
              match structOf fty with
              | some n => some (n, false)
              | none => if fty.isAppOfArity ``List 1 then (structOf fty.appArg!).map (·, true) else none
            if let some (n, inList) := sub? then
              let inner := if inList then fty.appArg! else fty
              let fields' ← withLocalDeclD `t inner fun t => (getStructureFields env n).filterMapM fun g => do
                let gk ← kindOf (← inferType (← mkProjection t g))
                return match gk with
                  | .num _ | .val _ => some (g, gk)
                  | _ => none
              for (g, gk) in fields' do
                if inList then
                  out := out.push (s!"(s.{f}.map (·.{g}))",
                    .list (match gk with | .num i => some (.num i) | .val t => some (.val t) | _ => none))
                else out := out.push (s!"s.{f}.{g}", gk)
            -- a list whose elements are not read still has a length
            if k == .list none then out := out.push (s!"s.{f}", k)
          return out
      else do
        let k ← kindOf σ
        pure (if k == .other then #[] else #[("s", k)])
    | none => pure #[]
  let σty : Expr := σ
  let σText ← ppExpr σ
  let lam (body : String) := s!"fun (s : {σText}) => {body}"
  -- probes: the numeric terms (fields, list lengths) and each value field's and list's values
  let numTerms : Array (String × Bool) := fields.foldl (fun acc (a, k) => match k with
    | .num int => acc.push (a, int)
    | .list _ => acc.push (s!"{a}.length", false)
    | _ => acc) #[]
  let valFields := fields.filter fun (_, k) => match k with | .val _ | .num _ => true | .list (some _) => true | _ => false
  let intTy := mkConst ``Int
  let listStr ← mkAppM ``List #[mkConst ``String]
  let numFnTy ← mkArrow σty intTy
  let valFnTy ← mkArrow σty listStr
  let numProbes ← numTerms.filterMapM fun (t, int) =>
    elabText (lam (if int then t else s!"Int.ofNat ({t})")) numFnTy
  let valProbes ← valFields.filterMapM fun (a, k) =>
    elabText (lam (match k with | .list _ => s!"{a}.map reprStr" | _ => s!"[reprStr {a}]")) valFnTy
  unless numProbes.size == numTerms.size && valProbes.size == valFields.size do
    throwError "houdini?: a field of {σText} could not be read"
  let probeOut ← samples.mapM fun t => do
    let e ← mkAppM ``probe #[subst S t, mkNatLit limit, mkNatLit (maxVals + 1),
      ← mkListLit valFnTy (valProbes.toList.map (subst · t)),
      ← mkListLit numFnTy (numProbes.toList.map (subst · t))]
    evalStringss e
  -- ranges per sample, values over all samples (more than 8 values: too many to name)
  let rangesOf (i : Nat) : List (Int × Int) := probeOut.map fun out =>
    match ((out.headD [])[i]?.getD "0,0").splitOn "," with
    | [a, b] => (a.toInt?.getD 0, b.toInt?.getD 0)
    | _ => (0, 0)
  let valsOf (i : Nat) : List String := probeOut.foldl (fun acc out =>
    ((out.drop 2)[i]?.getD []).foldl (fun a v => if a.contains v then a else a ++ [v]) acc) []
  let named : Array (String × Kind × List String) := (valFields.zipIdx.map fun ((a, k), i) => (a, k, valsOf i))
  let small := named.filter fun (_, _, vs) => vs.length ≤ maxVals && !vs.isEmpty
  -- the templates, in order
  let mut texts : Array String := #[]
  -- the goal, split at each ∧: each part a candidate the proof must keep
  let goalTexts : Array String ← lambdaTelescope p fun xs body => do
    (andParts body).toArray.mapM fun c => do return toString (← ppExpr (← mkLambdaFVars xs c))
  texts := texts ++ goalTexts
  for ((t, _), i) in numTerms.zipIdx do
    let rs := rangesOf i
    let hi := rs.map (·.2)
    let lo := rs.map (·.1)
    if hi.all (· == hi.headD 0) then texts := texts.push (lam s!"{t} ≤ {hi.headD 0}")
    if hi.all (· == hi.headD 0) && lo.all (· == hi.headD 0) then texts := texts.push (lam s!"{t} = {hi.headD 0}")
    for pn in pnames do
      texts := texts ++ #[lam s!"{t} = {pn}", lam s!"{t} ≤ {pn}", lam s!"{t} < {pn}"]
  -- residues: a number that keeps its parity or its remainder by 3
  for (t, int) in numTerms do
    unless int do
      texts := texts ++ #[lam s!"{t} % 2 = 0", lam s!"{t} % 2 = 1"]
  -- a number that is positive only once another has reached a bound: 0 < a → k ≤ b, with k the
  -- least b seen while a is positive (when that is above b's least value)
  let nN := numTerms.size
  for ((a, _), ia) in numTerms.zipIdx do
    for ((b, _), ib) in numTerms.zipIdx do
      if ia != ib then
        let ks := probeOut.filterMap fun out => ((out[1]?.getD [])[ia * nN + ib]?).bind String.toInt?
        let los := (rangesOf ib).map (·.1)
        if let some k := ks.min? then
          if los.all (· < k) then texts := texts.push (lam s!"0 < {a} → {k} ≤ {b}")
  for ((t₁, i₁), j₁) in numTerms.zipIdx do
    for ((t₂, i₂), j₂) in numTerms.zipIdx do
      if j₁ < j₂ && i₁ == i₂ then
        texts := texts ++ #[lam s!"{t₁} ≤ {t₂}", lam s!"{t₂} ≤ {t₁}", lam s!"{t₁} = {t₂}"]
        for pn in pnames do
          texts := texts ++ #[lam s!"{t₁} + {t₂} ≤ {pn}", lam s!"{t₁} + {t₂} = {pn}"]
  -- conservation: a count of a list's value against a number field or a parameter
  let counts : Array String := small.foldl (fun acc (a, k, vs) => match k with
    | .list _ => acc ++ (vs.map fun v => s!"{a}.count {v}").toArray
    | _ => acc) #[]
  for c in counts do
    texts := texts.push (lam s!"{c} ≤ 1")
    for ((t, int), _) in numTerms.zipIdx do
      unless int do texts := texts.push (lam s!"{c} = {t}")
    for pn in pnames do texts := texts.push (lam s!"{c} ≤ {pn}")
  -- the values a scalar field or a list's elements take
  for (a, k, vs) in small do
    let alts := " ∨ ".intercalate (vs.map fun v => s!"x = {v}")
    match k with
    | .list _ => texts := texts.push (lam s!"∀ x ∈ {a}, {alts}")
    | _ => texts := texts.push (lam s!"∀ x, x = {a} → {alts}")
  -- the greatest element of a list of numbers, at every index inside it and (as the default 0 is
  -- below it) at every index
  for (a, k, vs) in small do
    if let .list (some (.num false)) := k then
      if let some m := (vs.filterMap String.toNat?).max? then
        texts := texts ++ #[lam s!"∀ i < {a}.length, {a}[i]! ≤ {m}", lam s!"∀ i : Nat, {a}[i]! ≤ {m}"]
  for (a, k) in fields do
    if let .list (some (.num false)) := k then
      for pn in pnames do texts := texts.push (lam s!"∀ x ∈ {a}, x < {pn}")
  -- implications between the values of scalar fields, and per index between lists
  let scalars := small.filter fun (_, k, _) => match k with | .list _ => false | _ => true
  let lists := small.filter fun (_, k, _) => match k with | .list _ => true | _ => false
  for (a, _, vs) in scalars do
    for (b, _, ws) in scalars do
      if a != b then
        for v in vs do
          for w in ws do texts := texts.push (lam s!"{a} = {v} → {b} = {w}")
  for (l, _, vs) in lists do
    let idx := s!"∀ i < {l}.length,"
    for v in vs do
      for (b, _, ws) in scalars do
        for w in ws do
          texts := texts.push (lam s!"{idx} {l}[i]! = {v} → {b} = {w}")
          texts := texts.push (lam s!"{b} = {w} → {idx} {l}[i]! ≠ {v}")
      for (m, _, ws) in lists do
        if m != l then
          for w in ws do texts := texts.push (lam s!"{idx} {l}[i]! = {v} → {m}[i]! = {w}")
      for w in vs do
        if v ≤ w then
          texts := texts.push (lam s!"{idx} ∀ j < {l}.length, {l}[i]! = {v} → {l}[j]! = {w} → i = j")
      for (m, _, ws) in lists do
        if l < m then
          for w in ws do
            texts := texts.push (lam s!"{idx} ∀ j < {m}.length, ¬({l}[i]! = {v} ∧ {m}[j]! = {w})")
    texts := texts.push (lam s!"{idx} {" ∨ ".intercalate (vs.map fun v => s!"{l}[i]! = {v}")}")
  -- the same candidate twice is one candidate
  let mut uniq : Array String := #[]
  for t in texts do
    unless uniq.contains t do uniq := uniq.push t
  texts := uniq.extract 0 maxCands
  let generated := texts.size
  -- elaborate each as σ → Prop and as σ → Bool
  let propTy ← mkArrow σty (mkSort .zero)
  let mut cands : Array (String × Expr) := #[]
  -- evaluated without a panic: l[i]! read as l[i]?.getD default, which it is
  let evalText (t : String) : String := lists.foldl (fun acc (l, _, _) =>
    (acc.replace s!"{l}[i]!" s!"({l}[i]?.getD default)").replace s!"{l}[j]!" s!"({l}[j]?.getD default)")
    -- every index, read as the first 64 (past a list's end each reads the default)
    ((t.replace "∀ i : Nat," "∀ i < 64,").replace "∀ (i : Nat)," "∀ i < 64,")
  for t in texts do
    if let some c ← elabText (evalText t) propTy then
      if let some d ← decideCand σty c then cands := cands.push (t, d)
  let elaborated := cands.size
  -- the mutations: each number one more and one less, each Boolean negated, each value field and list
  -- element replaced by another value reached (a list keeps its length: a specification reading an
  -- index past the end panics)
  let mut muts : Array String := #[]
  let isStruct := fields.any (·.1 != "s")
  for (a, k) in fields do
    let f := a.drop 2
    let upd (v : String) := if isStruct then s!"\{ s with {f} := {v} }" else v
    match k with
    | .num _ => muts := muts ++ #[upd s!"{a} + 1", upd s!"{a} - 1"]
    | .val "Bool" => muts := muts.push (upd s!"!{a}")
    | _ => pure ()
  for (a, k, vs) in small do
    let f := a.drop 2
    let upd (v : String) := if isStruct then s!"\{ s with {f} := {v} }" else v
    match k with
    | .val _ => muts := muts ++ (vs.map fun v => upd v).toArray
    | _ => pure ()
  let listMuts := small.filterMap fun (a, k, vs) => match k with
    | .list _ => if a.startsWith "(" then none else
      let f := a.drop 2
      let upd := if isStruct then s!"\{ s with {f} := {a}.set i v }" else s!"{a}.set i v"
      some s!"(List.range {a}.length).flatMap (fun i => [{", ".intercalate vs}].map fun v => {upd})"
    | _ => none
  let mutText := lam (s!"[{", ".intercalate muts.toList}]" ++
    String.join (listMuts.toList.map (s!" ++ " ++ ·)))
  let listσ ← mkAppM ``List #[σty]
  let some mutate ← elabText mutText (← mkArrow σty listσ)
    | throwError "houdini?: the mutations of {σText} did not elaborate:\n{mutText}"
  -- crossings: one or two fields of s replaced by t's (every field of the structure)
  let allFields : Array String := match σ.getAppFn.constName? with
    | some sn => if isStructure env sn then (getStructureFields env sn).map (·.toString) else #[]
    | none => #[]
  let crossText :=
    if allFields.isEmpty then s!"fun (s t : {σText}) => [t]" else
    let ones := allFields.toList.map fun f => s!"\{ s with {f} := t.{f} }"
    let twos := allFields.toList.zipIdx.flatMap fun (f, i) => (allFields.toList.drop (i + 1)).map fun g =>
      s!"\{ s with {f} := t.{f}, {g} := t.{g} }"
    s!"fun (s t : {σText}) => [{", ".intercalate (ones ++ twos)}]"
  let some cross ← elabText crossText (← mkArrow σty (← mkArrow σty listσ))
    | throwError "houdini?: the crossings of {σText} did not elaborate:\n{crossText}"
  -- filters 1 and 2 and the minimisation, at every sample
  let pairTy ← mkAppM ``Prod #[mkConst ``String, ← mkArrow σty (mkConst ``Bool)]
  let goalNames : List String := goalTexts.toList.filterMap fun g =>
    (cands.findIdx? (·.1 == g)).map fun i => toString (i + 1)
  let sampleExprs ← samples.mapM fun t => do
    let cs ← cands.zipIdx.toList.mapM fun ((txt, d), i) => do
      mkAppM ``Prod.mk #[mkStrLit (toString (i + 1)), subst d t]
    let csE ← mkListLit pairTy cs
    mkAppM ``Prod.mk #[subst S t, ← mkAppM ``Prod.mk #[subst mutate t, ← mkAppM ``Prod.mk #[subst cross t, csE]]]
  let nameOf (n : String) : Option String := (cands[(n.toNat?.getD 0) - 1]?).map (·.1)
  let sampleTy ← inferType (sampleExprs.headD (mkNatLit 0))
  let out ← evalStringss (← mkAppM ``pipeline #[← mkListLit sampleTy sampleExprs, mkNatLit limit,
    mkNatLit (houdini.domainStates.get (← getOptions)),
    ← mkListLit (mkConst ``String) (goalNames.map mkStrLit)])
  let true1 := out.headD []
  let surv := out[1]?.getD []
  let minimal := out[2]?.getD []
  let stats := m!"houdini?: {generated} candidates generated, {elaborated} decidable, {true1.length} true in every state reached at {samples.length} samples, {surv.length} kept by Houdini over their mutations, {minimal.length} needed"
  -- the parts of the goal no search can evaluate go to the proof as they are
  let forced := goalTexts.filter fun g => !cands.any (·.1 == g)
  let toTerms (ns : List String) : TacticM (Array Term) := do
    let mut out : Array Term := #[]
    for txt in (ns.filterMap nameOf) ++ forced.toList do
      if let some t ← parseTerm txt then out := out.push t
    return out
  let render (ts : List String) : String :=
    let cs := ", ".intercalate (ts.filterMap nameOf ++ forced.toList)
    let unf := if extra.isEmpty then "" else s!" unfolding [{", ".intercalate (extra.toList.map (·.getId.toString))}]"
    s!"houdini [{cs}]{unf}"
  -- the proof: the minimal set, then every survivor when they are few (many hypotheses make each
  -- obligation large; past that the survivors are reported for a person to choose from)
  -- a part of the goal Houdini dropped has a counterexample to induction among the unreached states:
  -- no proof from these candidates can keep it
  let refuted := goalNames.filter (!surv.contains ·) |>.filterMap nameOf
  if !refuted.isEmpty then
    throwError m!"{stats}; Houdini over the unreached states dropped part of the goal, so a fact it needs is not among the candidates: {", ".intercalate refuted}.\nThe survivors: {render surv}"
  let attempts := if surv.length ≤ 24 && surv != minimal then [minimal, surv] else [minimal]
  for attempt in attempts do
    let saved ← saveState
    try
      let kept ← houdiniCore (← toTerms attempt) extra using? (log := false)
      let keptTxt := (← kept.mapM fun t => do pure (toString (← PrettyPrinter.ppTerm t))).toList
      let unf := if extra.isEmpty then "" else s!" unfolding [{", ".intercalate (extra.toList.map (·.getId.toString))}]"
      let sugg := s!"houdini [{", ".intercalate keptTxt}]{unf}"
      let sugg := match using? with
        | some u => sugg ++ s!" using {u.raw.prettyPrint}"
        | none => sugg
      logInfo m!"{stats}; the proof keeps {kept.size}"
      Lean.Meta.Tactic.TryThis.addSuggestion stx { suggestion := .string sugg }
      return
    catch _ =>
      saved.restore
  throwError m!"{stats}; the houdini tactic did not prove the goal from them.\nThe survivors: {render surv}"

end LeanFM.Inductive.Tactic
