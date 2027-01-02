import LeanFM.SessionCtl.SpecCheck
import LeanFM.SessionCtl.Threads

/-! # Questions decided with accept blocks left out (selfhost.session.accept-beside)

The sessions of accept blocks run beside the conversation, so the model of a protocol with many of
them may pass its bound. Nothing waits for such a session, and it changes nothing another one may do,
so a question can often be decided on smaller models instead:

* the sessions of some blocks never start. Every run of this model is a run of the protocol, so a
  witness or a counterexample found there is one.
* each of those sessions is replaced by noise: once its block is reached, any number of steps, each
  one of the messages the question names that the session can send, or one it does not name. Every
  run of the protocol is a run of this model, so what holds on all of its paths holds on all of the
  protocol's. Noise may always stop where the session might have to go on, so this is used only for a
  formula that `stop` can make false, never true.

A conjunction is decided part by part, each part over models of its own, smallest first (`part?`).
What they do not settle stays undecided. -/

namespace LeanFM.SessionCtl.Quiet
open Lean (Json toJson)
open LeanFM.Session
open LeanFM.Logic (Formula)

/-- The protocol with each outermost accept block's body replaced by `f` of it, or the block dropped. -/
partial def blocks (f : Global String → Option (Global String)) : Global String → Global String
  | .msg i k => .msg i (blocks f k)
  | .act r l k => .act r l (blocks f k)
  | .choice bs k => .choice (bs.map (blocks f)) (blocks f k)
  | .par bs k => .par (bs.map (blocks f)) (blocks f k)
  | .join n bs k => .join n (bs.map (blocks f)) (blocks f k)
  | .loop n b => .loop n (blocks f b)
  | .sessions b k => match f b with
    | some b' => .sessions b' (blocks f k)
    | none => blocks f k
  | .box n b k => .box n (blocks f b) (blocks f k)
  | .var n => .var n
  | .done => .done

/-- The label of a step the question does not name, of a session replaced by noise. -/
def quiet : String := "(a step the question does not name)"

/-- Any number of steps, each quiet or one of `labels` as `g` writes it: a message between its roles,
so that the end of an accept block cuts it (selfhost.session.accept-until), or an event. -/
def noise (g : Global String) (labels : List String) : Global String :=
  let again := .var "(noise)"
  let named : List (Global String) := labels.flatMap fun l =>
    let ends := (g.steps.filterMap fun | .msg i => if i.label == l then some (i.src, i.dst) else none | .act .. => none).eraseDups
    let acts := g.steps.any fun | .msg _ => false | .act _ x => x == l
    ends.map (fun (a, b) => .msg { src := a, dst := b, label := l } again) ++
      (if acts || ends.isEmpty then [.act LeanFM.Logic.Model.environment l again] else [])
  .loop "(noise)" (.choice (.act LeanFM.Logic.Model.environment quiet again :: named ++ [.done]) .done)

/-- Whether a block sends one of `labels`, at any depth. -/
def sends (labels : List String) (b : Global String) : Bool := b.labels.any labels.contains

/-- The protocol with only the blocks `keep` holds of, the blocks nested in them likewise. -/
partial def without (keep : Global String → Bool) : Global String → Global String :=
  blocks fun b => if keep b then some (without keep b) else none

/-- The protocol with every block `keep` does not hold of replaced by noise. -/
partial def noisy (keep : Global String → Bool) (labels : List String) : Global String → Global String :=
  blocks fun b => some (if keep b then noisy keep labels b else Global.untilEach (Global.peel b).1 (noise b (labels.filter b.labels.contains)))

/-- The protocol without the accept blocks that a message of a branch running beside them ends: played in
place, such a block could come after that message (selfhost.session.accept-until). `beside` are the
labels those branches send. -/
partial def placed (beside : List String) : Global String → Global String
  | .msg i k => .msg i (placed beside k)
  | .act r l k => .act r l (placed beside k)
  | .choice bs k => .choice (bs.map (placed beside)) (placed beside k)
  | .par bs k => .par (branches bs) (placed beside k)
  -- a branch the join did not wait for runs beside what follows
  | .join n bs k => .join n (branches bs k.labels) (placed (beside ++ bs.flatMap (·.labels)) k)
  | .loop n b => .loop n (placed beside b)
  | .sessions b k => if (Global.peel b).1.any beside.contains then placed beside k else .sessions (placed beside b) (placed beside k)
  | .box n b k => .box n (placed beside b) (placed beside k)
  | .var n => .var n
  | .done => .done
where
  branches (bs : List (Global String)) (more : List String := []) : List (Global String) :=
    bs.zipIdx.map fun (b, i) => placed (beside ++ more ++ (bs.zipIdx.filter (·.2 != i)).flatMap (·.1.labels)) b

/-- What a formula quantifies over and where it reads stop, by polarity. -/
structure Use where
  allPaths : Bool := false
  somePath : Bool := false
  /-- stop can help make it true -/
  stopHelps : Bool := false
  /-- stop can help make it false -/
  stopHurts : Bool := false

def Use.both (a b : Use) : Use :=
  ⟨a.allPaths || b.allPaths, a.somePath || b.somePath, a.stopHelps || b.stopHelps, a.stopHurts || b.stopHurts⟩

/-- The use of an unfolded formula; none when it holds an operator not read here. -/
partial def use (pos : Bool) : Formula → Option Use
  | .tt | .ff | .after _ => some {}
  | .terminal => some (if pos then { stopHelps := true } else { stopHurts := true })
  | .not f => use (!pos) f
  | .and fs | .or fs => fs.foldlM (fun u f => (use pos f).map u.both) {}
  | .implies a b => do return (← use (!pos) a).both (← use pos b)
  | .ax f | .af f | .ag f => (use pos f).map (path true)
  | .ex f | .ef f | .eg f => (use pos f).map (path false)
  | .au a b | .aw a b => do return path true ((← use pos a).both (← use pos b))
  | .eu a b | .ew a b => do return path false ((← use pos a).both (← use pos b))
  | _ => none
where
  path (all : Bool) (u : Use) : Use :=
    if all == pos then { u with allPaths := true } else { u with somePath := true }

/-- An unfolded formula as parts that hold together exactly when it does, split as far as these laws
reach, so each names as few messages as it can: an always of a conjunction, no path to one of several
things, a consequence that is a conjunction, and what holds unless. -/
partial def parts : Formula → List Formula
  | .and fs => fs.flatMap parts
  | .ag f => (parts f).map .ag
  | .implies a b => (parts b).map (.implies a)
  | .aw a b => (parts a).map (.aw · b)
  | .not (.or fs) => fs.flatMap fun f => parts (.not f)
  | .not (.not f) => parts f
  | .not (.ef (.or fs)) => fs.flatMap fun f => parts (.not (.ef f))
  | .not (.eu a (.or fs)) => fs.flatMap fun f => parts (.not (.eu a f))
  | f => [f]

/-- The most states one of these models is built with: a larger one is no help, and building it costs
more than the answer. -/
def smallStates : Nat := 6000

/-- A draft that knows every message of `labels`, those of blocks left out too: they step only from a
state no run reaches, so a question naming one is answered, not refused as naming no message. -/
def knowing (labels : List String) (draft : Json) : Json :=
  let out := "(left out)"
  let items := fun (k : String) => match draft.getObjVal? k with | .ok (.arr a) => a | _ => #[]
  draft.setObjVal! "states" (Json.arr ((items "states").push out))
    |>.setObjVal! "terminals" (Json.arr ((items "terminals").push out))
    |>.setObjVal! "transitions" (Json.arr (items "transitions" ++ (labels.map fun l =>
      Json.mkObj [("src", Json.str out), ("dst", Json.str out), ("message", Json.str l)]).toArray))

/-- A model's draft and number of states; none past the bound, or when the conversation can get stuck
in it, since a stuck state repeats forever there and a session left out could still have moved. -/
def modelOf (labels : List String) (g : Global String) (name : String) (b : LeanFM.Logic.Bounds) : Option (Json × Nat) := do
  let graph ← (g.stateGraph (min smallStates b.maxDraftStates)).toOption
  let moving := graph.edges.foldl (fun (s : Std.HashSet String) (x, _, _) => s.insert x) (Std.HashSet.ofList graph.terminals)
  if !graph.states.all moving.contains then none else some (knowing labels (graph.draft name), graph.states.length)

def verdictOf (name : String) (m : Json × Nat) (f : Json) (b : LeanFM.Logic.Bounds) : Option Json :=
  (checkFormulaOn name m.1 m.2 f b).toOption

/-- One part decided: whether it holds, whether that was seen to happen and not only for want of its
trigger, and the model it was seen in. -/
structure Settled where
  holds : Bool
  happens : Bool
  model : Json × Nat

/-- One part decided over the small models. `bare` is the one with every block left out. -/
def part? (body : Global String) (name : String) (b : LeanFM.Logic.Bounds) (bare : Option (Json × Nat)) (p : Formula) :
    Option Settled := do
  let u ← use true p
  let f := Json.str (LeanFM.Logic.Dag.ofFormula p).toSexpr
  let labels ← Threads.onLabels f b
  let verdict := fun m => ((verdictOf name m f b).bind fun a => (a.getObjValAs? String "verdict").toOption).getD ""
  let holds := fun (v : String) => v == "proved" || v == "vacuous"
  let keep := sends labels
  let ends := (Global.nests body).any fun (ls, _, _) => !ls.isEmpty
  -- models whose every run is a run of the protocol: no blocks; the blocks that send a message named,
  -- played in place, which is one order they may happen in; and the same beside the rest
  let real : List (Thunk (Option (Json × Nat))) :=
    [ Thunk.pure bare
    -- (a block in place may stand after the message that ends it only when that is an issue of the protocol)
    , Thunk.mk fun _ => if ends && !(Global.untilIssues body).isEmpty then none else modelOf body.labels (Conform.inlineNested (placed [] (without keep body))) name b
    , Thunk.mk fun _ => modelOf body.labels (without keep body) name b ]
  let seen := fun (good : String → Bool) => real.findSome? fun t => t.get.bind fun m => if good (verdict m) then some m else none
  if !u.allPaths then if let some m := seen (· == "proved") then return ⟨true, true, m⟩
  if u.somePath then none
  if let some m := seen (· == "disproved") then return ⟨false, true, m⟩
  if u.stopHelps then none
  -- models that have every run of the protocol among theirs: every block noise; one block's session
  -- kept, all the rest noise; and the blocks that send a message named kept
  let others := fun (x : Global String) => Conform.key (Global.peel x).2
  let only (ls : List String) (x : Global String) : Global String :=
    let rest := (without (others · != others x) body).labels
    -- what ends this block must be able to come, or the runs it cuts short would be missing
    let labels' := (labels ++ ls).eraseDups
    -- in a parallel block, since an accept block that is the whole protocol is read as one session of it
    .par [.sessions (Global.untilEach ls (noisy (fun _ => false) labels x)) .done, noise body (labels'.filter rest.contains)] .done
  let every : List (Nat × Thunk (Global String)) :=
    [(b.maxDraftStates, Thunk.mk fun _ => noisy (fun _ => false) labels body)] ++
    ((Global.nests body).filter fun (_, x, _) => keep x).map (fun (ls, x, _) => (smallStates, Thunk.mk fun _ => only ls x)) ++
    [(smallStates, Thunk.mk fun _ => noisy keep labels body)]
  let proved := every.any fun (most, t) => match (t.get.stateGraph (min most b.maxDraftStates)).toOption with
    | some z => holds (verdict (knowing body.labels (z.draft name), z.states.length))
    | none => false
  if !proved then none
  match seen (· == "proved") with
  | some m => return ⟨true, true, m⟩
  | none => return ⟨true, false, ← bare⟩

/-- A formula decided with accept blocks left out, when the small models settle every part it needs. -/
def decide? (g : Global String) (name : String) (formula : Json) (b : LeanFM.Logic.Bounds) : Option Json := do
  let _ ← Threads.onLabels formula b
  let body := match g with | .sessions b _ => b | other => other
  let f ← (LeanFM.Logic.parseShared formula b).toOption
  let bare := modelOf body.labels (without (fun _ => false) body) name b
  let ps := parts f.unfold
  let decided : List (Option Settled) := ps.map (part? body name b bare)
  let known := decided.filterMap id
  let verdictIs := fun (v : String) (a : Json) => (a.getObjValAs? String "verdict").toOption == some v
  let noted := fun (a : Json) =>
    let reading := (a.getObjValAs? String "reading").toOption.getD ""
    a.setObjVal! "thread" Json.null |>.setObjVal! "reading" (Json.str
      s!"{reading} (the whole model passes its states limit, so each part of the question was decided with some accept blocks' sessions left out: a path found is a run in which they never start, and a claim about every path was proved with any steps of theirs allowed)")
  match known.find? (!·.holds) with
  | some d =>
    -- the whole is false where a part of it is, and that model's path is a run of the protocol
    let a ← verdictOf name d.model formula b
    if verdictIs "disproved" a then some (noted a) else none
  | none =>
    if known.length != decided.length then none
    match known.findSome? fun d => (verdictOf name d.model formula b).filter (verdictIs "proved") with
    | some a => some (noted a)
    | none =>
      -- no one small model shows every part happening: each was shown in its own, so there is no one path
      -- (an always about a trigger is seen to happen where another part showed the trigger possible)
      let text := fun (f : Formula) => (LeanFM.Logic.Dag.ofFormula f).toSexpr
      let possible := (ps.zip known).filterMap fun (p, d) => match p with | .ef a => if d.happens then some (text a) else none | _ => none
      let happens := (ps.zip known).all fun (p, d) => d.happens ||
        (match p with | .ag (.implies a _) => possible.contains (text a) | _ => false)
      if !happens then none
      let a ← bare.bind (verdictOf name · formula b)
      some <| noted <| a.setObjVal! "verdict" (Json.str "proved") |>.setObjVal! "evidence" Json.null
        |>.setObjVal! "path" (Json.arr #[]) |>.setObjVal! "report" (Json.str "")

/-- `decide?` when the whole model was refused with `e`, which stands when it settles nothing. -/
def orElse (g : Global String) (name : String) (formula : Json) (b : LeanFM.Logic.Bounds) (e : String) : Except String Json :=
  match decide? g name formula b with
  | some a => .ok a
  | none => .error e

end LeanFM.SessionCtl.Quiet
