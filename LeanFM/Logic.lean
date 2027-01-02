import Std.Data.HashMap
import Std.Data.HashSet
import Lean.Data.Json
import LeanFM.Artifacts
import LeanFM.CallLimits
import LeanFM.Session.Knowledge
import LeanFM.Session.Attack
import LeanFM.Session.Reassembly
import LeanFM.Signal
import LeanFM.Session.Where

/-!
# LeanFM logic consultation (selfhost.mcp.logic.*)

Pure, path-free, deterministic logic tools for MCP agents. Formulas, tasks,
traces and predicate texts are parsed from JSON into closed data types; no
constructor carries code, a closure or a file path, so nothing submitted can
run (proof obligation: "Submitted logic never runs as code"). This module
defines no `IO` actions.

Requirement refs: clause:selfhost.mcp.logic.reference, .explain, .ctl, .trace,
.observability, .knows, .safety; property:Logic answers carry their evidence;
proof:Exhausted search never proves; proof:Hidden predicates never pass as observable.
-/

namespace LeanFM.Logic
open Lean

/-! ## Bounds -/

structure Bounds where
  maxFormulaNodes : Nat := 256
  maxDepth : Nat := 64
  maxString : Nat := 256
  maxArgumentBytes : Nat := 65536
  maxDraftStates : Nat := 8192
  maxDraftTransitions : Nat := 16384
  maxModelNodes : Nat := 4096
  maxEvents : Nat := 512
  maxConcurrentPairs : Nat := 64
  maxPredicates : Nat := 64
  /-- the truth-set bytes one evaluation may hold at once (selfhost.session.ctl-scale) -/
  maxTruthBytes : Nat := 1073741824
  /-- the bounds of a protocol's own state graph (session_ctl), whose limits have the session names -/
  session : Bool := false
deriving Repr

def bounds : Bounds := {}

/-- The sentence a refusal by bound `which` ends with: the per-call limit and how to raise it
(selfhost.mcp.limits). -/
def Bounds.hint (b : Bounds) (which : String) : String :=
  let (n, v) := match which, b.session with
    | "formula", true => ("formulaNodes", b.maxFormulaNodes)
    | "formula", false => ("ctlFormulaNodes", b.maxFormulaNodes)
    | "truth", _ => ("truthBytes", b.maxTruthBytes)
    | _, true => ("states", b.maxDraftStates)
    | "transitions", false => ("draftTransitions", b.maxDraftTransitions)
    | "model", false => ("modelNodes", b.maxModelNodes)
    | _, false => ("draftStates", b.maxDraftStates)
  "; " ++ LeanFM.CallLimits.raise n v

/-- check_ctl's bounds for one call: the defaults, changed by the call's `limits`. -/
def boundsOf (args : Json) : Bounds :=
  let g := LeanFM.CallLimits.get args
  { bounds with
    maxDraftStates := (g "draftStates")
    maxDraftTransitions := (g "draftTransitions")
    maxModelNodes := (g "modelNodes")
    maxFormulaNodes := (g "ctlFormulaNodes")
    maxTruthBytes := (g "truthBytes")
    maxArgumentBytes := (g "argumentBytes") }

def boundsJson (b : Bounds := bounds) : Json :=
  Json.mkObj
    [ ("maxFormulaNodes", toJson b.maxFormulaNodes), ("maxDepth", toJson b.maxDepth)
    , ("maxString", toJson b.maxString), ("maxArgumentBytes", toJson b.maxArgumentBytes)
    , ("maxDraftStates", toJson b.maxDraftStates), ("maxDraftTransitions", toJson b.maxDraftTransitions)
    , ("maxModelNodes", toJson b.maxModelNodes), ("maxEvents", toJson b.maxEvents)
    , ("maxConcurrentPairs", toJson b.maxConcurrentPairs), ("maxPredicates", toJson b.maxPredicates)
    , ("maxTruthBytes", toJson b.maxTruthBytes) ]

def terminalConvention : String :=
  "A terminal state, where the conversation may stop, and a state with no outgoing transition (reported as a deadlock) " ++
  "may repeat forever, keeping the message that reached it, so every path is infinite; a terminal state's other transitions remain possible. " ++
  "on(m), on delivery of m, holds in the state reached by delivering m, until the next message; stop holds where the conversation may stop; the initial state has no message."

/-- The words renamed to say what they mean, old to new, for every reference an agent reads
(selfhost.mcp.logic.on, selfhost.session.keywords). -/
def renamedWords : String := "## Renamed words

LeanFM's words were renamed to say what they mean. The old words are refused, each with an error
naming its replacement, so a formula or protocol written in them fails rather than meaning
something else.

| old | new | meaning |
|---|---|---|
| `par { ... } and { ... }` | `parallel { ... } and { ... }` | branches that run interleaved |
| `rec L { ... continue L; }` | `loop L { ... continue L; }` | a named loop (bounded: `loop L at most N { ... } otherwise { ... }`) |
| JSON steps `\"par\"`, `\"rec\"` | `\"parallel\"`, `\"loop\"` | the same, in the JSON protocol form |
| `(after M)`, `{\"after\": \"M\"}` | `(on M)`, `{\"on\": \"M\"}` | on delivery of M: true in the state that delivery reaches, until the next message |
| `terminal`, `\"terminal\"` | `stop`, `\"stop\"` | the conversation may stop here |
| diagram tabs `alt`, `par`, `ref` | `choice`, `parallel`, `include` | the language's own keywords |

Words that read as English stand for the CTL operators; each says whether it means some path or
every path: `possibly` (EF), `inevitably` (AF), `always` (AG), `never` (AG not), `someAlways` (EG),
`allNext`/`someNext` (AX/EX), and, infix, `allUntil`/`someUntil` (AU/EU) and `allUnless`/`someUnless`
(AW/EW). `explain_formula` answers any formula `unfolded` into the primitives."

/-! ## Formulas -/

/-- Words that read as English and unfold to one CTL primitive each (selfhost.mcp.logic.words); every
word says whether it speaks of some path or of every path. -/
inductive Word where
  | possibly | inevitably | always | someAlways | allNext | someNext | allUntil | someUntil | allUnless | someUnless
deriving Repr, Inhabited, BEq

namespace Word
def all : List Word := [.possibly, .inevitably, .always, .someAlways, .allNext, .someNext, .allUntil, .someUntil, .allUnless, .someUnless]
def name : Word → String
  | .possibly => "possibly" | .inevitably => "inevitably" | .always => "always" | .someAlways => "someAlways"
  | .allNext => "allNext" | .someNext => "someNext" | .allUntil => "allUntil" | .someUntil => "someUntil"
  | .allUnless => "allUnless" | .someUnless => "someUnless"
/-- The primitive's operator name. -/
def core : Word → String
  | .possibly => "EF" | .inevitably => "AF" | .always => "AG" | .someAlways => "EG"
  | .allNext => "AX" | .someNext => "EX" | .allUntil => "AU" | .someUntil => "EU"
  | .allUnless => "AW" | .someUnless => "EW"
def arity : Word → Nat
  | .allUntil | .someUntil | .allUnless | .someUnless => 2
  | _ => 1
def ofName? (n : String) : Option Word := all.find? (·.name == n)
/-- A word's primitive, for an operator name in the DAG (any other name is itself). -/
def coreOf (op : String) : String := ((ofName? op).map core).getD op
/-- The word LeanFM prints for a primitive operator (any other name is itself). -/
def ofCore (op : String) : String := ((all.find? (·.core == op)).map name).getD op
end Word

/-- A where conjunct as the condition language reads and writes it back, so spacing and redundant
parentheses do not change it; text it cannot read is kept trimmed (selfhost.logic.where-atom). -/
def normConjunct (c : String) : String :=
  match LeanFM.Session.Where.parse c with
  | .ok e => e.render
  | .error _ => c.trimAscii.toString


inductive Formula where
  | tt
  | ff
  | atState (state : String)
  | after (message : String)
  | terminal
  | field (message name value : String)
  | predicate (text : String)
  | derived (name : String)
  | unsupported (operator : String)
  /-- `actor` can derive `term` from the messages it has seen on the path to this state -/
  | knows (actor : String) (term : LeanFM.Session.Knowledge.Msg)
  /-- some role has made this claim, such as `commit(B, A)`, on the path to this state -/
  | claimed (claim : String)
  /-- the step just taken was a crash of the role or a loss of the message, kind `crashed` or `lost`,
  added by an entry's allowing (selfhost.mcp.logic.assumptions-dropped): a crashed role takes no
  further step, and a lost message is never received; kind `down`: the role has crashed on the path
  here, true in every state after its crash -/
  | cut (kind name : String)
  /-- the step just taken carried a secret field (a path ending in `_secr`), from `sender` to
  `receiver` and named `field` when they are given -/
  | secret (sender receiver field : Option String)
  /-- the message just delivered keeps this where conjunct, among its restrictions in their one form
  (selfhost.logic.where-atom) -/
  | whereAtom (conjunct : String)
  /-- the step just taken was a message whose sender has verified its receiver (`receiver`), or whose
  receiver has verified its sender (`sender`), by the TLS the roles demand (selfhost.session.tls) -/
  | identified (which : String)
  /-- the step just taken crossed the network (`onNet`: its sender and receiver run on different
  machines, outside counting as its own), or travelled encrypted on every hop (`sealed`), by the
  deployment the protocol's text gives (selfhost.transport.plaintext) -/
  | link (which : String)
  | not (f : Formula)
  | and (fs : List Formula)
  | or (fs : List Formula)
  | implies (a b : Formula)
  | stronglyImplies (a b : Formula)
  /-- if `a` ever happens then `b`: implies, saying that `a` never happening is acceptable (an error,
  a fault, input from outside), so it is no vacuity (selfhost.mcp.logic.vacuity) -/
  | ifEver (a b : Formula)
  /-- the outcomes of a choice: each can happen, and on every path one of them eventually happens -/
  | outcomes (fs : List Formula)
  /-- right after `a`, the next step is one of `bs`, each possible -/
  | follows (a : Formula) (bs : List Formula)
  /-- `a` can happen, and every `a` is eventually followed by `b` -/
  | leadsTo (a b : Formula)
  /-- `b` never happens before `a` (and need not happen) -/
  | precedes (a b : Formula)
  /-- a conversation state: just after `message`, where the conversation must go on or, with
  `mayStop`, may stop (selfhost.mcp.logic.state) -/
  | state (message : String) (mayStop : Bool)
  /-- the state before any message: the conversation must go on or, with `mayStop`, may stop at once -/
  | start (mayStop : Bool)
  /-- a row of a transition table: from state `a`, the next state is one of `bs`, each possible -/
  | transition (a : Formula) (bs : List Formula)
  /-- a state where the conversation may stop and nothing else can happen -/
  | final (message : String)
  /-- a word that reads as English: `eventually f`, `a until b` (selfhost.mcp.logic.words) -/
  | word (w : Word) (fs : List Formula)
  | never (f : Formula)
  | ex (f : Formula)
  | ax (f : Formula)
  | ef (f : Formula)
  | af (f : Formula)
  | eg (f : Formula)
  | ag (f : Formula)
  | eu (a b : Formula)
  | au (a b : Formula)
  | ew (a b : Formula)
  | aw (a b : Formula)
  /-- ATL (selfhost.logic.atl): the roles can make the next state satisfy f, whatever the others do -/
  | canNext (roles : List String) (f : Formula)
  /-- the roles can keep a until b holds, whatever the others do (eventually b is until true b) -/
  | canUntil (roles : List String) (a b : Formula)
  /-- the roles can keep f forever, whatever the others do (never f is always not f) -/
  | canAlways (roles : List String) (f : Formula)
  /-- knowledge without memory (selfhost.logic.knows-that): f holds at every state the role cannot tell
  apart from this one, joined by steps it neither sends nor receives -/
  | knowsThat (role : String) (f : Formula)
  /-- f over the paths fair to each message of `messages` (selfhost.logic.fairness): weakly, a path
  that does not stay forever where one of them is possible without taking it; strongly, one on which
  a message possible infinitely often is taken infinitely often. Only a whole formula. -/
  | fairly (strong : Bool) (messages : List String) (f : Formula)
  /-- the step just taken was marked breach in the protocol (selfhost.logic.deontic) -/
  | violated
deriving Repr, Inhabited, BEq

/-- The primitive a word unfolds to; a word given the wrong number of formulas (which the readers
refuse) is false. -/
def Word.apply : Word → List Formula → Formula
  | .possibly, [f] => .ef f | .inevitably, [f] => .af f | .always, [f] => .ag f | .someAlways, [f] => .eg f
  | .allNext, [f] => .ax f | .someNext, [f] => .ex f
  | .allUntil, [a, b] => .au a b | .someUntil, [a, b] => .eu a b
  | .allUnless, [a, b] => .aw a b | .someUnless, [a, b] => .ew a b
  | _, _ => .ff

namespace Formula

partial def size : Formula → Nat
  | not f | never f | ex f | ax f | ef f | af f | eg f | ag f => 1 + size f
  | and fs | or fs | outcomes fs => 1 + (fs.map size).foldl (· + ·) 0
  | follows a bs => 1 + size a + (bs.map size).foldl (· + ·) 0
  | leadsTo a b | precedes a b => 1 + size a + size b
  | word _ fs => 1 + (fs.map size).foldl (· + ·) 0
  | transition a bs => 1 + size a + (bs.map size).foldl (· + ·) 0
  | implies a b | stronglyImplies a b | ifEver a b | eu a b | au a b | ew a b | aw a b => 1 + size a + size b
  | canNext _ f | canAlways _ f | knowsThat _ f | fairly _ _ f => 1 + size f
  | canUntil _ a b => 1 + size a + size b
  | _ => 1

partial def toJson : Formula → Json
  | tt => Json.bool true
  | ff => Json.bool false
  | atState s => Json.mkObj [("at", s)]
  | after m => Json.mkObj [("on", m)]
  | state m b => Json.mkObj [("state", if b then Json.arr #[Json.str m, Json.str "stop"] else Json.str m)]
  | start b => if b then Json.mkObj [("start", "stop")] else "start"
  | transition a bs => Json.mkObj [("transition", Json.arr ((a :: bs).map toJson).toArray)]
  | final m => Json.mkObj [("final", m)]
  | terminal => "stop"
  | violated => "violated"
  | field m n v => Json.mkObj [("field", Json.mkObj [("message", m), ("name", n), ("value", v)])]
  | predicate t => Json.mkObj [("predicate", t)]
  | derived n => Json.mkObj [("derived", n)]
  | unsupported op => Json.mkObj [(op, Json.null)]
  | knows a t => Json.mkObj [("derives", Json.mkObj [("actor", Json.str a), ("term", LeanFM.Session.Attack.termJson t)])]
  | claimed c => Json.mkObj [("claimed", Json.str c)]
  | cut k n => Json.mkObj [(k, Json.str n)]
  | secret a b f => Json.mkObj [("secret", Json.mkObj ((a.toList.map (("from", Json.str ·))) ++ (b.toList.map (("to", Json.str ·))) ++ (f.toList.map (("field", Json.str ·)))))]
  | whereAtom c => Json.mkObj [("where", Json.str c)]
  | identified w => Json.mkObj [("identified", Json.str w)]
  | link w => Json.str w
  | not f => Json.mkObj [("not", toJson f)]
  | and fs => Json.mkObj [("and", Json.arr (fs.map toJson).toArray)]
  | or fs => Json.mkObj [("or", Json.arr (fs.map toJson).toArray)]
  | implies a b => Json.mkObj [("implies", Json.arr #[toJson a, toJson b])]
  | stronglyImplies a b => Json.mkObj [("stronglyImplies", Json.arr #[toJson a, toJson b])]
  | ifEver a b => Json.mkObj [("ifEver", Json.arr #[toJson a, toJson b])]
  | outcomes fs => Json.mkObj [("outcomes", Json.arr (fs.map toJson).toArray)]
  | follows a bs => Json.mkObj [("follows", Json.arr ((a :: bs).map toJson).toArray)]
  | leadsTo a b => Json.mkObj [("leadsTo", Json.arr #[toJson a, toJson b])]
  | precedes a b => Json.mkObj [("precedes", Json.arr #[toJson a, toJson b])]
  | word w [f] => Json.mkObj [(w.name, toJson f)]
  | word w fs => Json.mkObj [(w.name, Json.arr (fs.map toJson).toArray)]
  | never f => Json.mkObj [("never", toJson f)]
  | ex f => Json.mkObj [("EX", toJson f)]
  | ax f => Json.mkObj [("AX", toJson f)]
  | ef f => Json.mkObj [("EF", toJson f)]
  | af f => Json.mkObj [("AF", toJson f)]
  | eg f => Json.mkObj [("EG", toJson f)]
  | ag f => Json.mkObj [("AG", toJson f)]
  | eu a b => Json.mkObj [("EU", Json.arr #[toJson a, toJson b])]
  | au a b => Json.mkObj [("AU", Json.arr #[toJson a, toJson b])]
  | ew a b => Json.mkObj [("EW", Json.arr #[toJson a, toJson b])]
  | aw a b => Json.mkObj [("AW", Json.arr #[toJson a, toJson b])]
  | canNext rs f => Json.mkObj [("can", Json.mkObj [("roles", Json.arr (rs.map Json.str).toArray), ("next", toJson f)])]
  | canUntil rs a b => Json.mkObj [("can", Json.mkObj [("roles", Json.arr (rs.map Json.str).toArray), ("until", Json.arr #[toJson a, toJson b])])]
  | canAlways rs f => Json.mkObj [("can", Json.mkObj [("roles", Json.arr (rs.map Json.str).toArray), ("always", toJson f)])]
  | knowsThat r f => Json.mkObj [("knowsThat", Json.mkObj [("role", Json.str r), ("that", toJson f)])]
  | fairly st ms f => Json.mkObj [(if st then "stronglyFairly" else "fairly", Json.mkObj [("messages", Json.arr (ms.map Json.str).toArray), ("formula", toJson f)])]

def isAtomic : Formula → Bool
  | tt | ff | atState _ | after _ | terminal | field .. | predicate _ | derived _ | unsupported _ | knows .. | claimed _ | cut .. | secret .. | whereAtom _ | identified _ | link _ => true
  | _ => false

mutual
partial def reading : Formula → String
  | tt => "true"
  | ff => "false"
  | atState s => "the task is in state " ++ s
  | after m => m ++ " was just delivered"
  | state m b => "the conversation is just after " ++ m ++ (if b then " and may stop" else " and must go on")
  | start b => "no message has been delivered yet" ++ (if b then " and the conversation may stop" else " and the conversation must go on")
  | transition a bs => "on every path, whenever " ++ paren a ++ ", the next step is one of these, each possible: " ++ "; ".intercalate (bs.map paren)
  | final m => "on every path, once the conversation is just after " ++ m ++ " it may stop and nothing else can happen"
  | terminal => "the conversation may stop"
  | violated => "a breach was just committed"
  | field m n v => "the last message was " ++ m ++ " with " ++ n ++ " = " ++ v
  | predicate t => "\"" ++ t ++ "\" holds (a predicate text, not an observable event)"
  | derived n => "the derived predicate " ++ n ++ " holds"
  | unsupported op => "the " ++ op ++ " modality holds (not supported by these tools yet)"
  | knows a t => a ++ " can derive " ++ t.render
  | claimed c => "the claim " ++ c ++ " has been made"
  | cut k n => if k == "crashed" then n ++ " has just crashed and takes no further step"
      else if k == "down" then n ++ " is down" else "the message " ++ n ++ " was just lost, never received"
  | secret a b f => "a secret" ++ (match f with | some x => " " ++ x | none => "") ++ " was just sent" ++
      (match a with | some x => " by " ++ x | none => "") ++ (match b with | some x => " to " ++ x | none => "")
  | whereAtom c => "the message just delivered keeps " ++ c
  | identified w => if w == "sender" then "the message just delivered came from a sender its receiver has verified"
      else "the message just delivered went to a receiver its sender has verified"
  | link w => if w == "onNet" then "the message just delivered crossed the network between two machines"
      else "the message just delivered was encrypted on every hop"
  | not f => "it is not the case that " ++ paren f
  | and fs => " and ".intercalate (fs.map paren)
  | or fs => " or ".intercalate (fs.map paren)
  | implies a b => "if " ++ paren a ++ " then " ++ paren b
  | stronglyImplies a b => paren a ++ " can happen, and on every path, whenever " ++ paren a ++ " then " ++ paren b
  | ifEver a b => "if " ++ paren a ++ " ever happens, then " ++ paren b
  | outcomes fs => "each of these can happen, and on every path one of them eventually happens: " ++ "; ".intercalate (fs.map paren)
  | follows a bs => "on every path, whenever " ++ paren a ++ ", the next step is one of these, each possible: " ++ "; ".intercalate (bs.map paren)
  | leadsTo a b => "it is possible that eventually " ++ paren a ++ ", and on every path, whenever " ++ paren a ++ ", eventually " ++ paren b
  | precedes a b => "on every path, " ++ paren b ++ " never holds unless " ++ paren a ++ " has held at or before that point (" ++ paren b ++ " need not hold at all)"
  | word w fs => reading (w.apply fs)
  | never f => "on every path, never " ++ paren f
  | ex f => "on some path, at the next step " ++ paren f
  | ax f => "on every path, at the next step " ++ paren f
  | ef f => "it is possible that eventually " ++ paren f
  | af f => "on every path, eventually " ++ paren f
  | eg f => "on some path, always " ++ paren f
  | ag f => "on every path, always " ++ paren f
  | eu a b => "on some path, " ++ paren a ++ " holds until " ++ paren b ++ " (and " ++ paren b ++ " does happen)"
  | au a b => "on every path, " ++ paren a ++ " holds until " ++ paren b ++ " (and " ++ paren b ++ " does happen)"
  | ew a b => "on some path, " ++ paren a ++ " holds unless " ++ paren b ++ " (" ++ paren b ++ " need not happen)"
  | aw a b => "on every path, " ++ paren a ++ " holds unless " ++ paren b ++ " (" ++ paren b ++ " need not happen)"
  | canNext rs f => " and ".intercalate rs ++ " can make sure, whatever the others do, that at the next step " ++ paren f
  | canUntil rs .tt b => " and ".intercalate rs ++ " can make sure, whatever the others do, that eventually " ++ paren b
  | canUntil rs a b => " and ".intercalate rs ++ " can make sure, whatever the others do, that " ++ paren a ++ " holds until " ++ paren b ++ " (and " ++ paren b ++ " does happen)"
  | canAlways rs (.not f) => " and ".intercalate rs ++ " can make sure, whatever the others do, that never " ++ paren f
  | canAlways rs f => " and ".intercalate rs ++ " can make sure, whatever the others do, that always " ++ paren f
  | knowsThat r f => r ++ " knows, from what it has seen since its last message, that " ++ paren f
  | fairly st ms f => (if st then "assuming strong fairness of " ++ " and ".intercalate ms ++ " (whenever it is possible again and again it is eventually taken): "
      else "assuming weak fairness of " ++ " and ".intercalate ms ++ " (whenever it stays possible it is eventually taken): ") ++ reading f
partial def paren (f : Formula) : String :=
  if f.isAtomic then reading f else "(" ++ reading f ++ ")"
end

mutual
/-- The formula in CTL symbols, one line a person reads instead of the JSON: an after atom is its
message label, temporal operators are prefixes (AG, EF, ...) or infix (a EU b), and
parentheses appear only around a binary operand. -/
partial def symbols : Formula → String
  | tt => "true"
  | ff => "false"
  | atState s => "@" ++ s
  | after m => m
  | state m b => "state " ++ m ++ (if b then " stop" else "")
  | start b => "start" ++ (if b then " stop" else "")
  | transition a bs => "transition(" ++ ", ".intercalate ((a :: bs).map stateSym) ++ ")"
  | final m => "final(" ++ m ++ ")"
  | terminal => "stop"
  | violated => "violated"
  | field m n v => m ++ "." ++ n ++ " = " ++ v
  | predicate t => "\"" ++ t ++ "\""
  | derived n => n
  | unsupported op => op
  | knows a t => "derives(" ++ a ++ ", " ++ t.render ++ ")"
  | claimed c => c
  | cut k n => k ++ "(" ++ n ++ ")"
  | secret a b f => "secret" ++ (match f with | some x => "(" ++ x ++ ")" | none => "") ++
      (if a.isNone && b.isNone then "" else " " ++ a.getD "" ++ "→" ++ b.getD "")
  | whereAtom c => "where(" ++ c ++ ")"
  | identified w => "identified(" ++ w ++ ")"
  | link w => w
  | not f => "¬" ++ symbolsArg f
  | and fs => " ∧ ".intercalate (fs.map symbolsArg)
  | or fs => " ∨ ".intercalate (fs.map symbolsArg)
  | implies a b => symbolsArg a ++ " → " ++ symbolsArg b
  | stronglyImplies a b => symbolsArg a ++ " ⇒ " ++ symbolsArg b
  | ifEver a b => "ifEver(" ++ symbols a ++ ", " ++ symbols b ++ ")"
  | outcomes fs => "outcomes(" ++ ", ".intercalate (fs.map symbols) ++ ")"
  | follows a bs => "follows(" ++ ", ".intercalate ((a :: bs).map symbols) ++ ")"
  | leadsTo a b => "leadsTo(" ++ symbols a ++ ", " ++ symbols b ++ ")"
  | precedes a b => "precedes(" ++ symbols a ++ ", " ++ symbols b ++ ")"
  | word w [f] => w.name ++ " " ++ symbolsArg f
  | word w [a, b] => symbolsArg a ++ " " ++ w.name ++ " " ++ symbolsArg b
  | word w fs => w.name ++ "(" ++ ", ".intercalate (fs.map symbols) ++ ")"
  | never f => "never " ++ symbolsArg f
  | ex f => "someNext " ++ symbolsArg f
  | ax f => "allNext " ++ symbolsArg f
  | ef f => "possibly " ++ symbolsArg f
  | af f => "inevitably " ++ symbolsArg f
  | eg f => "someAlways " ++ symbolsArg f
  | ag f => "always " ++ symbolsArg f
  | eu a b => symbolsArg a ++ " someUntil " ++ symbolsArg b
  | au a b => symbolsArg a ++ " allUntil " ++ symbolsArg b
  | ew a b => symbolsArg a ++ " someUnless " ++ symbolsArg b
  | aw a b => symbolsArg a ++ " allUnless " ++ symbolsArg b
  | canNext rs f => "⟨⟨" ++ ",".intercalate rs ++ "⟩⟩next " ++ symbolsArg f
  | canUntil rs .tt b => "⟨⟨" ++ ",".intercalate rs ++ "⟩⟩eventually " ++ symbolsArg b
  | canUntil rs a b => "⟨⟨" ++ ",".intercalate rs ++ "⟩⟩(" ++ symbolsArg a ++ " until " ++ symbolsArg b ++ ")"
  | canAlways rs (.not f) => "⟨⟨" ++ ",".intercalate rs ++ "⟩⟩never " ++ symbolsArg f
  | canAlways rs f => "⟨⟨" ++ ",".intercalate rs ++ "⟩⟩always " ++ symbolsArg f
  | knowsThat r f => "K_" ++ r ++ " " ++ symbolsArg f
  | fairly st ms f => (if st then "SF(" else "WF(") ++ ", ".intercalate ms ++ ") " ++ symbolsArg f
/-- A transition's state written as in the table: a bare name, Name stop, start or start stop. -/
partial def stateSym (f : Formula) : String :=
  match f with
  | state m b => m ++ (if b then " stop" else "")
  | start b => "start" ++ (if b then " stop" else "")
  | g => symbols g
/-- An operand: parenthesized only when it is a binary connective (and, or, implies). -/
partial def symbolsArg (f : Formula) : String :=
  match f with
  | and (_ :: _ :: _) | or (_ :: _ :: _) | implies .. | stronglyImplies .. | field .. | eu .. | au .. | ew .. | aw .. | word _ [_, _] => "(" ++ symbols f ++ ")"
  | _ => symbols f
end

/-- The primitives' notation, for `unfolded` only (selfhost.mcp.logic.words): an unfolded formula has
atoms, Boolean connectives and the ten CTL operators, written AG, AF, ..., a EU b. -/
partial def coreSymbols (f : Formula) : String :=
  let arg (g : Formula) : String := match g with
    | and (_ :: _ :: _) | or (_ :: _ :: _) | implies .. | eu .. | au .. | ew .. | aw .. => "(" ++ coreSymbols g ++ ")"
    | _ => coreSymbols g
  match f with
  | not g => "¬" ++ arg g
  | and fs => " ∧ ".intercalate (fs.map arg)
  | or fs => " ∨ ".intercalate (fs.map arg)
  | implies a b => arg a ++ " → " ++ arg b
  | ex g => "EX " ++ arg g | ax g => "AX " ++ arg g
  | ef g => "EF " ++ arg g | af g => "AF " ++ arg g
  | eg g => "EG " ++ arg g | ag g => "AG " ++ arg g
  | eu a b => arg a ++ " EU " ++ arg b | au a b => arg a ++ " AU " ++ arg b
  | ew a b => arg a ++ " EW " ++ arg b | aw a b => arg a ++ " AW " ++ arg b
  | g => g.symbols

/-- A function's meaning in the core operators (selfhost.mcp.logic.functions); any other formula is
itself. -/
def expand : Formula → Formula
  | outcomes fs => and (fs.map ef ++ [af (or fs)])
  | follows a bs => ag (implies a (and (bs.map ex ++ [ax (or bs)])))
  | leadsTo a b => stronglyImplies a (af b)
  | ifEver a b => implies a b
  | precedes a b => not (eu (not a) b)
  | word w fs => w.apply fs
  | state m b => and [after m, if b then terminal else not terminal]
  | transition a bs => follows a bs
  | final m => follows (state m true) [state m true]
  | f => f

/-- Negation pushed inward through the CTL dualities. -/
partial def negate : Formula → Formula
  | tt => ff
  | ff => tt
  | not f => f
  | and fs => or (fs.map negate)
  | or fs => and (fs.map negate)
  | implies a b => and [a, negate b]
  | stronglyImplies a b => or [ag (negate a), ef (and [a, negate b])]
  | outcomes fs => or (fs.map (fun a => ag (negate a)) ++ [eg (and (fs.map negate))])
  | f@(follows ..) | f@(leadsTo ..) | f@(precedes ..) | f@(word ..) | f@(transition ..) | f@(final _) | f@(ifEver ..) => negate (expand f)
  | never f => ef f
  | ex f => ax (negate f)
  | ax f => ex (negate f)
  | ef f => ag (negate f)
  | af f => eg (negate f)
  | eg f => af (negate f)
  | ag f => ef (negate f)
  | au a b => ew (negate b) (and [negate a, negate b])
  | eu a b => aw (negate b) (and [negate a, negate b])
  | aw a b => eu (negate b) (and [negate a, negate b])
  | ew a b => au (negate b) (and [negate a, negate b])
  | f => not f

partial def mode : Formula → String
  | never _ => "never"
  | ag (not _) => "never"
  | ag _ => "always"
  | af _ => "eventually"
  | au .. => "eventually"
  | ef _ | ex _ | eu .. | eg _ | ew .. => "possibly"
  | stronglyImplies .. => "always (non-vacuous)"
  | ifEver .. => "compound"
  | outcomes _ => "eventually"
  | follows .. => "always"
  | leadsTo .. => "always (non-vacuous)"
  | precedes .. => "never"
  | word w fs => mode (w.apply fs)
  | transition .. | final _ => "always"
  | canNext .. | canUntil .. | canAlways .. => "strategy"
  | knowsThat .. => "knowledge"
  | fairly _ _ f => mode f
  | _ => "compound"

partial def subformulas (f : Formula) : List Formula :=
  f :: match f with
    | not g | never g | ex g | ax g | ef g | af g | eg g | ag g => subformulas g
    | and fs | or fs | outcomes fs => fs.flatMap subformulas
    | follows a bs => subformulas a ++ bs.flatMap subformulas
    | leadsTo a b | precedes a b => subformulas a ++ subformulas b
    | word _ fs => fs.flatMap subformulas
    | transition a bs => subformulas a ++ bs.flatMap subformulas
    | implies a b | stronglyImplies a b | ifEver a b | eu a b | au a b | ew a b | aw a b => subformulas a ++ subformulas b
    | canNext _ g | canAlways _ g | knowsThat _ g | fairly _ _ g => subformulas g
    | canUntil _ a b => subformulas a ++ subformulas b
    | _ => []

/-- Every word and function replaced by the CTL primitives it means, all the way down
(selfhost.mcp.logic.words): the plain CTL under any formula. -/
partial def unfold (f : Formula) : Formula :=
  -- a function may expand to another (transition to follows): keep expanding until a primitive
  let e := f.expand
  if e != f && (match f with | .state .. => false | _ => true) && (match e with | .follows .. | .transition .. | .final _ | .leadsTo .. | .precedes .. | .outcomes _ | .word .. => true | _ => false) then unfold e else
  match e with
  | not g => not (unfold g)
  | and fs => and (fs.map unfold)
  | or fs => or (fs.map unfold)
  | implies a b => implies (unfold a) (unfold b)
  | stronglyImplies a b => let a' := unfold a; and [ef a', ag (implies a' (unfold b))]
  | never g => ag (not (unfold g))
  | ex g => ex (unfold g) | ax g => ax (unfold g)
  | ef g => ef (unfold g) | af g => af (unfold g)
  | eg g => eg (unfold g) | ag g => ag (unfold g)
  | eu a b => eu (unfold a) (unfold b) | au a b => au (unfold a) (unfold b)
  | ew a b => ew (unfold a) (unfold b) | aw a b => aw (unfold a) (unfold b)
  | canNext rs g => canNext rs (unfold g) | canAlways rs g => canAlways rs (unfold g)
  | canUntil rs a b => canUntil rs (unfold a) (unfold b)
  | knowsThat r g => knowsThat r (unfold g)
  | fairly st ms g => fairly st ms (unfold g)
  | g => g

end Formula

/-! ## What a default verdict says once assumptions are dropped (selfhost.mcp.logic.assumptions)

Dropping an assumption only adds runs: the default model is part of the larger one, with the same
start and the same atoms on its states. A part whose path quantifiers are all existential (ECTL) and
that holds by default still holds: its witness is still there. A part whose path quantifiers are all
universal (ACTL) and that fails by default still fails: its counterexample is still there. Any other
part is open: `(always (possibly stop))` failing by default names a state that cannot reach stop, and an
added step may reach it. Parts combine by Kleene's three-valued logic. -/

/-- A part's standing once assumptions are dropped. -/
inductive Carried where
  | holds | fails | open_ (part : Formula)
deriving Inhabited, Repr, BEq

namespace Formula

/-- Whether an unfolded formula has an existential and a universal path quantifier, counting each
under the polarity it is read with (not and the condition of implies flip it). Coalition and knowledge
operators count as both: no default verdict about them carries. -/
partial def quantifiers (pol : Bool := true) : Formula → Bool × Bool
  | not f => quantifiers (!pol) f
  | implies a b => let (e1, a1) := quantifiers (!pol) a; let (e2, a2) := quantifiers pol b; (e1 || e2, a1 || a2)
  | and fs | or fs => fs.foldl (fun (e, a) f => let (e', a') := quantifiers pol f; (e || e', a || a')) (false, false)
  -- a witness or counterexample that may be infinite or one step (EX, EG, EW proved; AX, AF, AU
  -- refuted) can run through a deadlock's stutter loop, which a crash or loss step out of that state
  -- removes: such a part carries neither way, so it counts as both
  | ex _ | eg _ | ew .. | ax _ | af _ | au .. => (true, true)
  | ef f => let (e, a) := quantifiers pol f; (e || pol, a || !pol)
  | ag f => let (e, a) := quantifiers pol f; (e || !pol, a || pol)
  | eu x y => let (e1, a1) := quantifiers pol x; let (e2, a2) := quantifiers pol y; (e1 || e2 || pol, a1 || a2 || !pol)
  | aw x y => let (e1, a1) := quantifiers pol x; let (e2, a2) := quantifiers pol y; (e1 || e2 || !pol, a1 || a2 || pol)
  | canNext .. | canUntil .. | canAlways .. | knowsThat .. => (true, true)
  | _ => (false, false)

/-- The standing of a formula once assumptions are dropped, from `decide`, its default verdict for a
part (some true proved, some false disproved, none neither): and, or, not and implies are read in
three values, and each other part carries its default verdict only as the comment above says. -/
partial def carry (decide : Formula → Option Bool) (f : Formula) : Carried :=
  go f.unfold
where
  neg : Carried → Carried
    | .holds => .fails | .fails => .holds | o => o
  both (xs : List Carried) : Carried :=
    if xs.any (· == .fails) then .fails
    else match xs.find? (fun c => c != .holds) with | some o => o | none => .holds
  either (xs : List Carried) : Carried :=
    if xs.any (· == .holds) then .holds
    else match xs.find? (fun c => c != .fails) with | some o => o | none => .fails
  go : Formula → Carried
    | not g => neg (go g)
    | and gs => both (gs.map go)
    | or gs => either (gs.map go)
    | implies a b => either [neg (go a), go b]
    | g =>
      let (e, a) := quantifiers true g
      match decide g with
      | some true => if a then .open_ g else .holds
      | some false => if e then .open_ g else .fails
      | none => .open_ g

end Formula

/-- A coalition operator's DAG name carries its roles, so (can (Shop) ...) and (can (Bank) ...) are
different nodes (selfhost.logic.atl): can:X, can:U or can:G, then the roles. -/
def canOpName (kind : String) (rs : List String) : String := "can:" ++ kind ++ ":" ++ "\u0001".intercalate rs

/-- The kind (X, U or G) and roles of a coalition operator's DAG name. -/
def canOp? (op : String) : Option (String × List String) :=
  if op.startsWith "can:" then
    match (op.drop 4).toString.splitOn ":" with
    | k :: rest => some (k, (":".intercalate rest).splitOn "\u0001")
    | [] => none
  else none

/-! ## Shared subformulas (selfhost.session.ctl-scale)

A formula as a DAG: each distinct subformula is one node, found through a hash table keyed by its
operator, its children's node numbers and, for an atom, the atom; the key is compared in full on a
hash match, so a collision costs a comparison and never merges two different subformulas. Node
numbers are given children first, so the node order is an evaluation order. -/

structure DagKey where
  op : String
  kids : Array Nat
  atom : String
deriving BEq, Hashable

structure Dag where
  ops : Array String := #[]
  kids : Array (Array Nat) := #[]
  atoms : Array (Option Formula) := #[]
  index : Std.HashMap DagKey Nat := {}
deriving Inhabited

namespace Dag

/-- A formula's operator, its children and, for an atom, the atom's identity. -/
def shape : Formula → String × List Formula × Option String
  | .tt => ("true", [], none)
  | .ff => ("false", [], none)
  | .not g => ("not", [g], none)
  | .never g => ("never", [g], none)
  | .ex g => ("EX", [g], none) | .ax g => ("AX", [g], none)
  | .ef g => ("EF", [g], none) | .af g => ("AF", [g], none)
  | .eg g => ("EG", [g], none) | .ag g => ("AG", [g], none)
  | .and fs => ("and", fs, none)
  | .or fs => ("or", fs, none)
  | .implies a b => ("implies", [a, b], none)
  | .stronglyImplies a b => ("stronglyImplies", [a, b], none)
  | .ifEver a b => ("ifEver", [a, b], none)
  | .outcomes fs => ("outcomes", fs, none)
  | .follows a bs => ("follows", a :: bs, none)
  | .leadsTo a b => ("leadsTo", [a, b], none)
  | .precedes a b => ("precedes", [a, b], none)
  | .word w fs => (w.name, fs, none)
  | .transition a bs => ("transition", a :: bs, none)
  | .final m => ("final", [.state m true], none)
  | .eu a b => ("EU", [a, b], none) | .au a b => ("AU", [a, b], none)
  | .ew a b => ("EW", [a, b], none) | .aw a b => ("AW", [a, b], none)
  | .canNext rs g => (canOpName "X" rs, [g], none)
  | .canUntil rs a b => (canOpName "U" rs, [a, b], none)
  | .canAlways rs g => (canOpName "G" rs, [g], none)
  | .knowsThat r g => ("knowsThat:" ++ r, [g], none)
  | f => ("atom", [], some (reprStr f))

def size (d : Dag) : Nat := d.ops.size

/-- The node for this operator over these children, made if new. -/
def intern (d : Dag) (op : String) (kids : Array Nat) (atom : Option String) (f : Option Formula) : Dag × Nat :=
  let key : DagKey := { op, kids, atom := atom.getD "" }
  match d.index.get? key with
  | some i => (d, i)
  | none =>
    let i := d.ops.size
    ({ ops := d.ops.push op, kids := d.kids.push kids, atoms := d.atoms.push (if atom.isSome then f else none),
       index := d.index.insert key i }, i)

/-- The plain definition: every path to a shared part walks it again (used only for its meaning). -/
partial def addRef (d : Dag) (f : Formula) : Dag × Nat :=
  let (op, ks, a) := shape f
  let (d, ids) := ks.foldl (fun (acc : Dag × Array Nat) k => let (d, i) := addRef acc.1 k; (d, acc.2.push i)) (d, #[])
  d.intern op ids a (some f)

/-- The same, walking each part shared in memory once: a part already seen at this address has its
node already. Equal addresses are equal formulas, so the answer is addRef's. -/
unsafe def addUnsafe (d : Dag) (f : Formula) : Dag × Nat :=
  let rec go (st : Dag × Std.HashMap USize Nat) (f : Formula) : (Dag × Std.HashMap USize Nat) × Nat :=
    let p := ptrAddrUnsafe f
    match st.2.get? p with
    | some i => (st, i)
    | none =>
      let (op, ks, a) := shape f
      let (st, ids) := ks.foldl (fun (acc : (Dag × Std.HashMap USize Nat) × Array Nat) k =>
        let (st, i) := go acc.1 k; (st, acc.2.push i)) (st, #[])
      let (d, i) := st.1.intern op ids a (some f)
      ((d, st.2.insert p i), i)
  let ((d, _), i) := go (d, {}) f
  (d, i)

@[implemented_by addUnsafe]
def add (d : Dag) (f : Formula) : Dag × Nat := addRef d f

/-- The DAG of a formula; its root is the last node. -/
def ofFormula (f : Formula) : Dag := (add {} f).1

/-- The atoms, each once. -/
def atomList (d : Dag) : List Formula := d.atoms.toList.filterMap id

/-- The longest path from the root to an atom. -/
def depth (d : Dag) : Nat := Id.run do
  let mut h : Array Nat := #[]
  for ks in d.kids do
    h := h.push (1 + ks.foldl (fun m k => max m (h[k]?.getD 0)) 0)
  return h.back?.getD 0

/-- How many nodes the formula has written out as a tree, counting no further than `cap`. -/
def treeSize (d : Dag) (cap : Nat) : Nat := Id.run do
  let mut t : Array Nat := #[]
  for ks in d.kids do
    t := t.push (min cap (1 + ks.foldl (fun m k => min cap (m + t[k]?.getD 0)) 0))
  return t.back?.getD 0

/-- A name as the s-expression reader reads it: bare when it is a plain run, quoted otherwise. -/
def nameText (s : String) : String :=
  let plain := !s.isEmpty && s.toList.all (fun c => c.isAlphanum || "_.:/@$-".toList.contains c)
    && !["stop", "start", "true", "false", "violated", "onNet", "sealed"].contains s
  if plain then s else "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\""

/-- The atoms' retired names, refused naming their replacements (selfhost.mcp.logic.on). -/
def retiredAfter : String := "after is now on: write (on M), read on delivery of M"
/-- knows is now derives (selfhost.logic.knows-that): the atom asks what an actor can build, not what it knows. -/
def retiredKnows : String := "knows is now derives: write {\"derives\": {\"actor\": A, \"term\": t}} for what A can build from what it has seen; for what a role knows to be true, write (knowsThat R f)"
def retiredTerminal : String := "terminal is now stop: write stop, where the conversation may stop"

def atomText : Formula → String
  | .after m => s!"(on {nameText m})"
  | .state m b => s!"(state {nameText m}" ++ (if b then " stop)" else ")")
  | .start b => if b then "(start stop)" else "start"
  | .atState x => s!"(at {nameText x})"
  | .claimed c => s!"(claimed {nameText c})"
  | .cut k n => s!"({k} {nameText n})"
  | .terminal => "stop"
  | .violated => "violated"
  | .secret a b f => "(secret" ++ (a.map (" from " ++ nameText ·)).getD "" ++ (b.map (" to " ++ nameText ·)).getD "" ++
      (f.map (" field " ++ nameText ·)).getD "" ++ ")"
  | .whereAtom c => s!"(where {nameText c})"
  | .identified w => s!"(identified {w})"
  | .link w => s!"({w})"
  | .unsupported op => s!"({op} stop)"
  | f => nameText (reprStr f)

/-- How many parents each node has. -/
def parentCounts (d : Dag) : Array Nat := Id.run do
  let mut parents : Array Nat := Array.replicate d.size 0
  for ks in d.kids do
    for k in ks do parents := parents.modify k (· + 1)
  return parents

/-- Node `i` on one line, threading the labels given so far (selfhost.session.ctl-sexpr). -/
partial def flatAt (d : Dag) (parents : Array Nat) (i : Nat) (labels : Std.HashMap Nat Nat) (core : Bool := false) :
    String × Std.HashMap Nat Nat :=
  match labels.get? i with
  | some n => (s!"#{n}#", labels)
  | none =>
    let op := d.ops[i]!
    let shared := (parents[i]?.getD 0) ≥ 2 && op != "atom" && op != "true" && op != "false"
    let (labels, pre) := if shared then (labels.insert i labels.size, s!"#{labels.size}=") else (labels, "")
    if op == "atom" then (pre ++ atomText (d.atoms[i]!.getD .tt), labels)
    else if op == "true" || op == "false" then (op, labels)
    else if op == "transition" || op == "final" then
      -- a transition's states are written as in a table: a bare name, (Name stop), start (selfhost.mcp.logic.state)
      let arg := fun (k : Nat) => match d.atoms[k]?.join with
        | some (.state m true) => if op == "final" then nameText m else s!"({nameText m} stop)"
        | some (.state m false) => nameText m
        | some (.start true) => "(start stop)"
        | some (.start false) => "start"
        | _ => (flatAt d parents k {} core).1
      (pre ++ "(" ++ " ".intercalate (op :: ((d.kids[i]!).toList.map arg)) ++ ")", labels)
    else
      let (parts, labels) := (d.kids[i]!).foldl (fun (acc : Array String × Std.HashMap Nat Nat) k =>
        let (t, l) := flatAt d parents k acc.2 core; (acc.1.push t, l)) (#[], labels)
      if op.startsWith "knowsThat:" then
        (pre ++ "(knowsThat " ++ nameText (op.drop 10).toString ++ " " ++ " ".intercalate parts.toList ++ ")", labels)
      else
      match canOp? op with
      | some (kind, rs) =>
        -- (can (Role ...) (goal ...)) as the reader reads it (selfhost.logic.atl)
        let roles := "(" ++ " ".intercalate (rs.map nameText) ++ ")"
        let goal := match kind, parts.toList with
          | "X", [g] => "(next " ++ g ++ ")"
          | "U", ["true", g] => "(eventually " ++ g ++ ")"
          | "U", [a, g] => "(until " ++ a ++ " " ++ g ++ ")"
          | _, gs => "(always " ++ " ".intercalate gs ++ ")"
        (pre ++ "(can " ++ roles ++ " " ++ goal ++ ")", labels)
      | none =>
      -- every formula is written in words; the primitives only when asked for (unfolded)
      let head := if core then op else Word.ofCore op
      (pre ++ "(" ++ " ".intercalate (head :: parts.toList) ++ ")", labels)

/-- The formula as an s-expression, each part shared by two or more parents written once with a
label #n= and referred to as #n# after (selfhost.session.ctl-sexpr). -/
def toSexpr (d : Dag) (core : Bool := false) : String :=
  if d.size == 0 then "true" else (flatAt d (parentCounts d) (d.size - 1) {} core).1

/-- The column sexprPretty keeps a part within when it can (selfhost.mcp.logic.explain). -/
def sexprWidth : Nat := 72

/-- `toSexpr` laid out for reading: a part that fits in `width` columns at its indentation, with the
`close` parentheses that end its line, stays on one line; otherwise its label and operator open a line and each argument follows on its own line,
two spaces further in. The labels are threaded in the same order as `toSexpr`, so it reads back to
the same formula (selfhost.mcp.logic.explain). -/
partial def toSexprPretty (d : Dag) (width : Nat := sexprWidth) (core : Bool := false) : String :=
  if d.size == 0 then "true" else
  let parents := parentCounts d
  let rec go (i indent close : Nat) (labels : Std.HashMap Nat Nat) : String × Std.HashMap Nat Nat :=
    let (flat, after) := flatAt d parents i labels core
    let op := d.ops[i]!
    if indent + flat.length + close ≤ width || labels.contains i || op == "atom" || op == "true" || op == "false" || op == "transition" || op == "final" || (canOp? op).isSome || op.startsWith "knowsThat:" then
      (flat, after)
    else
      let shared := (parents[i]?.getD 0) ≥ 2
      let (labels, pre) := if shared then (labels.insert i labels.size, s!"#{labels.size}=") else (labels, "")
      let pad := "".pushn ' ' (indent + 2)
      let kids := d.kids[i]!
      -- the last argument's line also carries this node's closing parenthesis and those after it
      let (body, labels) := (kids.zipIdx).foldl (fun (acc : String × Std.HashMap Nat Nat) (k, j) =>
        let (t, l) := go k (indent + 2) (if j + 1 == kids.size then close + 1 else 0) acc.2
        (acc.1 ++ "\n" ++ pad ++ t, l)) ("", labels)
      (pre ++ "(" ++ (if core then op else Word.ofCore op) ++ body ++ ")", labels)
  (go (d.size - 1) 0 0 {}).1

/-- An operator's English on one line, given its parts' texts (each parenthesized where it is not
atomic); the sentences of `Formula.reading`, with a repeated part said once ("whenever that holds"). -/
def readOp (op : String) (p : Array String) : String :=
  let part := fun (k : Nat) => p[k]?.getD "?"
  if op.startsWith "knowsThat:" then (op.drop 10).toString ++ " knows, from what it has seen since its last message, that " ++ part 0 else
  if let some (kind, rs) := canOp? op then
    let who := " and ".intercalate rs ++ " can make sure, whatever the others do, that "
    match kind with
    | "X" => who ++ "at the next step " ++ part 0
    | "U" => if part 0 == "true" then who ++ "eventually " ++ part 1 else who ++ part 0 ++ " holds until " ++ part 1 ++ " (and it does happen)"
    | _ => who ++ "always " ++ part 0
  else
  match Word.coreOf op with
  | "not" => "it is not the case that " ++ part 0
  | "never" => "on every path, never " ++ part 0
  | "EX" => "on some path, at the next step " ++ part 0
  | "AX" => "on every path, at the next step " ++ part 0
  | "EF" => "it is possible that eventually " ++ part 0
  | "AF" => "on every path, eventually " ++ part 0
  | "EG" => "on some path, always " ++ part 0
  | "AG" => "on every path, always " ++ part 0
  | "and" => " and ".intercalate p.toList
  | "or" => " or ".intercalate p.toList
  | "implies" => "if " ++ part 0 ++ " then " ++ part 1
  | "ifEver" => "if " ++ part 0 ++ " ever happens, then " ++ part 1
  | "stronglyImplies" => "it is possible that eventually " ++ part 0 ++ ", and on every path, whenever that holds, " ++ part 1
  | "leadsTo" => "it is possible that eventually " ++ part 0 ++ ", and on every path, whenever that holds, eventually " ++ part 1
  | "EU" => "on some path, " ++ part 0 ++ " holds until " ++ part 1 ++ " (and it does happen)"
  | "AU" => "on every path, " ++ part 0 ++ " holds until " ++ part 1 ++ " (and it does happen)"
  | "EW" => "on some path, " ++ part 0 ++ " holds unless " ++ part 1 ++ " (which need not happen)"
  | "AW" => "on every path, " ++ part 0 ++ " holds unless " ++ part 1 ++ " (which need not happen)"
  | "outcomes" => "each of these can happen, and on every path one of them eventually happens: " ++ "; ".intercalate p.toList
  | "follows" | "transition" => "on every path, whenever " ++ part 0 ++ ", the next step is one of these, each possible: " ++ "; ".intercalate (p.toList.drop 1)
  | "final" => "on every path, whenever " ++ part 0 ++ ", nothing else can happen"
  | "precedes" => "on every path, " ++ part 1 ++ " never holds unless " ++ part 0 ++ " has held at or before that point"
  | _ => op ++ "(" ++ ", ".intercalate p.toList ++ ")"

/-- An operator's clauses in the outline, one per line: the leading phrase, the parts read below it,
and whether they are a bulleted list. -/
def readClauses (op : String) (ks : Array Nat) : List (String × List Nat × Bool) :=
  let k := fun (i : Nat) => ks[i]?.toList
  if op.startsWith "knowsThat:" then [((op.drop 10).toString ++ " knows, from what it has seen since its last message, that:", k 0, false)] else
  if let some (kind, rs) := canOp? op then
    let who := " and ".intercalate rs ++ " can make sure, whatever the others do, that "
    match kind with
    | "X" => [(who ++ "at the next step:", k 0, false)]
    | "U" => [(who ++ "this holds:", k 0, false), ("until this does (and it does happen):", k 1, false)]
    | _ => [(who ++ "always:", k 0, false)]
  else
  match Word.coreOf op with
  | "not" => [("it is not the case that:", k 0, false)]
  | "never" => [("on every path, never:", k 0, false)]
  | "EX" => [("on some path, at the next step:", k 0, false)]
  | "AX" => [("on every path, at the next step:", k 0, false)]
  | "EF" => [("it is possible that eventually:", k 0, false)]
  | "AF" => [("on every path, eventually:", k 0, false)]
  | "EG" => [("on some path, always:", k 0, false)]
  | "AG" => [("on every path, always:", k 0, false)]
  | "and" => [("all of these:", ks.toList, true)]
  | "or" => [("at least one of these:", ks.toList, true)]
  | "implies" => [("if:", k 0, false), ("then:", k 1, false)]
  | "ifEver" => [("if this ever happens:", k 0, false), ("then:", k 1, false)]
  | "stronglyImplies" => [("it is possible that eventually:", k 0, false), ("and on every path, whenever that holds:", k 1, false)]
  | "leadsTo" => [("it is possible that eventually:", k 0, false), ("and on every path, whenever that holds, eventually:", k 1, false)]
  | "EU" => [("on some path, this holds:", k 0, false), ("until this does (and it does happen):", k 1, false)]
  | "AU" => [("on every path, this holds:", k 0, false), ("until this does (and it does happen):", k 1, false)]
  | "EW" => [("on some path, this holds:", k 0, false), ("unless this does (which need not happen):", k 1, false)]
  | "AW" => [("on every path, this holds:", k 0, false), ("unless this does (which need not happen):", k 1, false)]
  | "outcomes" => [("each of these can happen, and on every path one of them eventually happens:", ks.toList, true)]
  | "follows" | "transition" => [("on every path, whenever:", k 0, false), ("the next step is one of these, each possible:", ks.toList.drop 1, true)]
  | "final" => [("on every path, whenever this holds, nothing else can happen:", k 0, false)]
  | "precedes" => [("on every path, this never holds:", k 1, false), ("unless this has held at or before that point:", k 0, false)]
  | _ => [(op ++ ":", ks.toList, true)]

/-- A one-part `and` or `or` says nothing its part does not: the reading goes to the part, unless the
wrapper is itself shared (reading through it twice could repeat its part). -/
partial def unwrap (d : Dag) (parents : Array Nat) (i : Nat) : Nat :=
  let o := d.ops[i]!
  if (o == "and" || o == "or") && (d.kids[i]!).size == 1 && (parents[i]?.getD 0) ≤ 1 then unwrap d parents (d.kids[i]!)[0]! else i

/-- Node `i`'s English on one line, threading labels as `flatAt` does: a part with two or more
parents is marked (#n) where it is first read, and is "the formula marked #n" after. -/
partial def readFlat (d : Dag) (parents : Array Nat) (i : Nat) (labels : Std.HashMap Nat Nat) :
    String × Std.HashMap Nat Nat :=
  match labels.get? i with
  | some n => (s!"the formula marked #{n}", labels)
  | none =>
    let op := d.ops[i]!
    if op == "atom" then ((d.atoms[i]!.getD .tt).reading, labels)
    else if op == "true" || op == "false" then (op, labels)
    else
      let (labels, pre) := if (parents[i]?.getD 0) ≥ 2 then (labels.insert i labels.size, s!"(#{labels.size}) ") else (labels, "")
      let (parts, labels) := (d.kids[i]!).foldl (fun (acc : Array String × Std.HashMap Nat Nat) k0 =>
        let k := unwrap d parents k0
        let o := d.ops[k]!
        let plain := o == "atom" || o == "true" || o == "false" || acc.2.contains k
        let (t, l) := readFlat d parents k acc.2
        (acc.1.push (if plain then t else "(" ++ t ++ ")"), l)) (#[], labels)
      (pre ++ readOp op parts, labels)

/-- The formula's English as an indented outline (readingIndented): a part whose English fits in
`width` columns at its indentation stays on one line; otherwise each clause of its operator opens
a line ending in a colon, its parts below, two spaces in, list parts bulleted. Labels as `readFlat`,
so the text grows with the distinct parts, never with the tree. -/
partial def toReadingIndented (d : Dag) (width : Nat := sexprWidth) : String :=
  if d.size == 0 then "true" else
  let parents := parentCounts d
  let rec go (i indent : Nat) (labels : Std.HashMap Nat Nat) : List String × Std.HashMap Nat Nat :=
    let (flat, after) := readFlat d parents i labels
    let op := d.ops[i]!
    if indent + flat.length ≤ width || labels.contains i || op == "atom" || op == "true" || op == "false" then
      ([flat], after)
    else
      let (labels, mark) := if (parents[i]?.getD 0) ≥ 2 then (labels.insert i labels.size, s!"(#{labels.size}) ") else (labels, "")
      let (lines, labels) := (readClauses op d.kids[i]!).foldl
        (fun (acc : List String × Std.HashMap Nat Nat) (lead, ks, bullet) =>
          let (ls, labels) := ks.foldl (fun (acc2 : List String × Std.HashMap Nat Nat) k =>
            let (kl, l) := go (unwrap d parents k) (indent + (if bullet then 4 else 2)) acc2.2
            let kl := if bullet then (match kl with | [] => [] | h :: t => ("  - " ++ h) :: t.map ("    " ++ ·))
              else kl.map ("  " ++ ·)
            (acc2.1 ++ kl, l)) ([], acc.2)
          (acc.1 ++ [lead] ++ ls, labels)) ([], labels)
      ((match lines with | [] => [] | h :: t => (mark ++ h) :: t), labels)
  "\n".intercalate (go (unwrap d parents (d.size - 1)) 0 {}).1

/-- The first atom kind the s-expression form refuses, if the formula has one. -/
def sexprBlocker (d : Dag) : Option String :=
  d.atomList.findSome? fun
    | .knows .. => some "derives" | .field .. => some "field"
    | .predicate _ => some "predicate" | .derived _ => some "derived" | _ => none

end Dag

namespace Formula
/-- The atoms of a formula, each once, walking each shared part once. -/
def atoms (f : Formula) : List Formula := (Dag.ofFormula f).atomList

/-- A fold over the parts of a formula in subformulas' order, entering each part shared in memory
once (selfhost.session.ctl-scale): a part met again adds nothing a caller that removes repeats keeps,
so such a caller's answer is its subformulas walk's, in a time that grows with the DAG, not the tree. -/
unsafe def foldPartsOnce {α : Type} (f : Formula) (init : α) (visit : α → Formula → α) : α :=
  let rec go (st : Std.HashSet USize × α) (f : Formula) : Std.HashSet USize × α :=
    let p := ptrAddrUnsafe f
    if st.1.contains p then st else
    let st := (st.1.insert p, visit st.2 f)
    match f with
    -- subformulas stops at a final; its shape's one part is no formula of the text
    | .final _ => st
    | _ => (Dag.shape f).2.1.foldl go st
  (go ({}, init) f).2

/-- The roles a formula's coalitions and knowers name, each once, in order of first mention. -/
partial def namedRolesRef (f : Formula) : List String :=
  (f.subformulas.flatMap fun
    | .canNext rs _ | .canUntil rs _ _ | .canAlways rs _ => rs
    | .knowsThat r _ => [r]
    | _ => []).eraseDups

unsafe def namedRolesUnsafe (f : Formula) : List String :=
  (f.foldPartsOnce #[] fun acc g => match g with
    | .canNext rs _ | .canUntil rs _ _ | .canAlways rs _ => acc ++ rs.toArray
    | .knowsThat r _ => acc.push r
    | _ => acc).toList.eraseDups

@[implemented_by namedRolesUnsafe]
def namedRoles (f : Formula) : List String := f.namedRolesRef

/-- Whether some part of the formula satisfies p. -/
partial def anyPartRef (f : Formula) (p : Formula → Bool) : Bool := f.subformulas.any p

unsafe def anyPartUnsafe (f : Formula) (p : Formula → Bool) : Bool := f.foldPartsOnce false fun acc g => acc || p g

@[implemented_by anyPartUnsafe]
def anyPart (f : Formula) (p : Formula → Bool) : Bool := f.anyPartRef p
end Formula

/-! ## Parsing (JSON data only) -/

def keyValues (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => kvs.toList
  | _ => []

def str? (j : Json) : Option String := (j.getStr?).toOption

def checkString (what s : String) : Except String String :=
  if s.length > bounds.maxString then .error s!"{what} is longer than {bounds.maxString} characters"
  else if s.isEmpty then .error s!"{what} is empty"
  else .ok s

/-! ### Symbolic terms (decision logic-knows) -/

section Terms
open LeanFM.Session.Knowledge

/-- A term from JSON: one key per object, within the formula bounds. -/
partial def parseTerm (depth : Nat) (j : Json) : Except String Msg := do
  if depth > bounds.maxDepth then throw s!"a term is nested deeper than {bounds.maxDepth}"
  match j with
  | .obj kvs =>
    match kvs.toList with
    | [(k, v)] =>
      let name := fun (what : String) => match str? v with
        | some n => checkString what n
        | none => .error s!"{what} names are strings"
      match k with
      | "atom" => return .atom (← name "atom")
      | "key" => return .key (← name "key")
      | "pk" => return .pk (← name "pk")
      | "sk" => return .sk (← name "sk")
      | "hash" => return .hash (← parseTerm (depth + 1) v)
      | "pair" => match v with
        | .arr #[a, b] => return .pair (← parseTerm (depth + 1) a) (← parseTerm (depth + 1) b)
        | _ => throw "pair takes exactly two terms"
      | "tuple" => match v with
        | .arr items =>
          if items.size < 2 then throw "tuple takes two or more terms"
          let ts ← items.toList.mapM (parseTerm (depth + 1))
          return (ts.dropLast.foldr (fun t acc => Msg.pair t acc) ts.getLast!)
        | _ => throw "tuple takes an array of terms"
      | "enc" =>
        let key ← match (v.getObjVal? "key").toOption with
          | some kj => parseTerm (depth + 1) kj
          | none => throw "enc needs a key"
        let body ← match (v.getObjVal? "body").toOption with
          | some bj => parseTerm (depth + 1) bj
          | none => throw "enc needs a body"
        return .enc key body
      | other => throw s!"unknown term constructor {other.take 40}; use atom, key, pk, sk, pair, tuple, enc or hash"
    | _ => throw "a term is an object with exactly one key"
  | _ => throw "a term is an object such as {\"atom\": \"na\"}"

def boundedTerm (j : Json) : Except String Msg := do
  let t ← parseTerm 0 j
  if t.size > bounds.maxFormulaNodes then throw s!"a term has {t.size} nodes; the bound is {bounds.maxFormulaNodes}"
  return t

end Terms

def pathOperatorHint (op : String) : Option String :=
  match op with
  | "F" | "eventually" | "<>" => some "F is a path operator; say which paths: inevitably (AF, on every path) or possibly (EF, on some path)"
  | "G" | "[]" => some "G is a path operator; say which paths: always (AG, on every path) or someAlways (EG, on some path)"
  | "X" | "next" => some "X is a path operator; say which paths: allNext (AX) or someNext (EX)"
  | "U" | "until" => some "U is a path operator; say which paths: allUntil (AU) or someUntil (EU), or allUnless/someUnless (AW/EW) when the right side need not happen"
  | "W" | "unless" => some "W is a path operator; say which paths: allUnless (AW) or someUnless (EW)"
  | _ => none

/-- Obligation and permission over breach messages (selfhost.logic.deontic), read as the CTL they
mean, as weaklyImplies is: f can be reached with no breach on the way. -/
def permittedOf (f : Formula) : Formula := .eu (.not .violated) (.and [f, .not .violated])
/-- No run reaches f without a breach on the way. -/
def forbiddenOf (f : Formula) : Formula := .not (permittedOf f)
/-- f or a breach comes before the conversation stops; a conversation that never stops is no failure. -/
def obligedOf (f : Formula) : Formula := .aw (.not .terminal) (.or [f, .violated])

def unsupportedOperators : List String :=
  ["K", "O", "obliged", "obligatory", "P", "permitted", "B", "believes", "Pr", "probability", "C", "common"]

/-! ### S-expressions (selfhost.session.ctl-sexpr)

The reader is data only: there is no read-time evaluation and no # form but #n= and #n#. A label is
defined when its expression is complete, so a reference inside its own expression is to a label not
yet defined, refused: no cycle can be written. -/

inductive SexprTok | lp | rp | name (s : String) | define (n : Nat) | ref (n : Nat)
deriving Repr, BEq, Inhabited

def sexprTokens (s : String) : Except String (Array SexprTok) := do
  let cs := s.toList.toArray
  let mut out : Array SexprTok := #[]
  let mut i := 0
  let plain := fun (c : Char) => c.isAlphanum || "_.:/@$-".toList.contains c
  while i < cs.size do
    let c := cs[i]!
    if c.isWhitespace then i := i + 1
    else if c == '(' then out := out.push .lp; i := i + 1
    else if c == ')' then out := out.push .rp; i := i + 1
    else if c == '#' then
      let mut j := i + 1
      let mut n := 0
      while j < cs.size && cs[j]!.isDigit do
        n := n * 10 + (cs[j]!.toNat - '0'.toNat); j := j + 1
      if j == i + 1 || j >= cs.size || n > 1000000 then throw "a # form is #n= or #n#, with n a number"
      if cs[j]! == '=' then out := out.push (.define n)
      else if cs[j]! == '#' then out := out.push (.ref n)
      else throw "a # form is #n= or #n#; there is no other # syntax (nothing is evaluated when read)"
      i := j + 1
    else if c == '"' then
      let mut j := i + 1
      let mut acc := ""
      let mut closed := false
      while j < cs.size && !closed do
        let d := cs[j]!
        if d == '\\' then
          if j + 1 >= cs.size then throw "a quoted name ends inside an escape"
          acc := acc.push cs[j+1]!; j := j + 2
        else if d == '"' then closed := true; j := j + 1
        else acc := acc.push d; j := j + 1
      if !closed then throw "a quoted name is not closed"
      out := out.push (.name acc); i := j
    else if plain c then
      let mut j := i
      while j < cs.size && plain cs[j]! do j := j + 1
      out := out.push (.name (String.ofList (cs.extract i j).toList)); i := j
    else throw s!"unexpected character {c.quote} in an s-expression formula"
  return out

structure SexprState where
  pos : Nat := 0
  labels : Std.HashMap Nat Formula := {}
  nodes : Nat := 0

/-- One formula from the tokens at `pos`; `depth` is the nesting so far. -/
partial def sexprFormula (ts : Array SexprTok) (b : Bounds) (depth : Nat) : StateT SexprState (Except String) Formula := do
  if depth > b.maxDepth then throw s!"formula nesting exceeds depth {b.maxDepth}"
  let st ← get
  let next := fun () => do let st ← get; set { st with pos := st.pos + 1 }; pure (ts[st.pos]?)
  -- reading is linear in the text, which is bounded; the size bounds are applied to the formula
  -- read (parseShared counts distinct subformulas, parseBounded tree nodes)
  let count := fun () => (pure () : StateT SexprState (Except String) Unit)
  match ts[st.pos]? with
  | some (.define n) =>
    let _ ← next ()
    if (← get).labels.contains n then throw s!"label #{n}= is defined twice"
    let f ← sexprFormula ts b depth
    modify fun st => { st with labels := st.labels.insert n f }
    return f
  | some (.ref n) =>
    let _ ← next ()
    match (← get).labels.get? n with
    | some f => return f
    | none => throw s!"#{n}# refers to a label not yet defined (a label is defined when its expression is complete)"
  | some (.name "stop") => let _ ← next (); count (); return .terminal
  | some (.name "violated") => let _ ← next (); count (); return .violated
  | some (.name "onNet") => let _ ← next (); count (); return .link "onNet"
  | some (.name "sealed") => let _ ← next (); count (); return .link "sealed"
  | some (.name "start") => let _ ← next (); count (); return .start false
  | some (.name "terminal") => throw Dag.retiredTerminal
  | some (.name "true") => let _ ← next (); count (); return .tt
  | some (.name "false") => let _ ← next (); count (); return .ff
  | some (.name x) => throw s!"bare name {(x.take 40).toString} is not a formula; write (on {(x.take 40).toString}), (at {(x.take 40).toString}) or stop"
  | some .rp => throw "unexpected ) in an s-expression formula"
  | none => throw "the s-expression formula ends early"
  | some .lp =>
    let _ ← next ()
    count ()
    let op ← match ← next () with
      | some (.name o) => pure o
      | _ => throw "( must be followed by an operator name"
    let rec args (acc : Array Formula) : StateT SexprState (Except String) (Array Formula) := do
      match ts[(← get).pos]? with
      | some .rp => let _ ← next (); return acc
      | none => throw s!"({op} is not closed"
      | _ => args (acc.push (← sexprFormula ts b (depth + 1)))
    let nameArg := fun () => do
      let x ← match ← next () with
        | some (.name x) => checkString op x
        | _ => throw s!"{op} takes a name"
      match ← next () with
      | some .rp => pure x
      | _ => throw s!"{op} takes exactly one name"
    let bad := s!"{op} takes states written as in a table: a name, (Name stop), start or (start stop)"
    -- one state: a bare name, start, or a parenthesized (Name stop) or (start stop)
    let rec tableStates (acc : Array Formula) : StateT SexprState (Except String) (Array Formula) := do
      match ← next () with
      | some .rp => return acc
      | some (.name "start") => tableStates (acc.push (.start false))
      | some (.name x) => let x' ← checkString op x; tableStates (acc.push (.state x' false))
      | some .lp =>
        let n ← match ← next () with | some (.name x) => pure x | _ => throw bad
        let n' ← checkString op n
        match ← next (), ← next () with
        | some (.name "stop"), some .rp => tableStates (acc.push (if n' == "start" then .start true else .state n' true))
        | _, _ => throw bad
      | _ => throw bad
    match op with
    | "on" => return .after (← nameArg ())
    | "knowsThat" =>
      -- (knowsThat Role formula) (selfhost.logic.knows-that)
      let r ← match ← next () with
        | some (.name x) => checkString "knowsThat" x
        | _ => throw "knowsThat takes a role and a formula: (knowsThat Shop (on Charged))"
      let xs ← args #[]
      match xs.toList with
      | [f] => return .knowsThat r f
      | _ => throw "knowsThat takes a role and one formula"
    | "fairly" | "stronglyFairly" =>
      -- (fairly (M ...) formula), (stronglyFairly (M ...) formula) (selfhost.logic.fairness)
      let bad := "fairly takes messages and a formula: (fairly (StartGame) (inevitably (on Finished)))"
      match ← next () with
      | some .lp => pure ()
      | _ => throw bad
      let mut ms : List String := []
      let mut more := true
      while more do
        match ← next () with
        | some .rp => more := false
        | some (.name r) => ms := ms ++ [← checkString "fairly" r]
        | _ => throw bad
      if ms.isEmpty then throw "fairly needs at least one message: (fairly (StartGame) ...)"
      let xs ← args #[]
      match xs.toList with
      | [f] => return .fairly (op == "stronglyFairly") ms f
      | _ => throw bad
    | "can" =>
      -- (can (Role ...) (next|eventually|until|always|never formula...)) (selfhost.logic.atl)
      let canBad := "can takes roles and a goal: (can (Shop Bank) (eventually (on Receipt))); the goal is next, eventually, until, always or never"
      match ← next () with
      | some .lp => pure ()
      | _ => throw canBad
      let rec roles (acc : List String) : StateT SexprState (Except String) (List String) := do
        match ← next () with
        | some .rp => return acc.reverse
        | some (.name r) => roles ((← checkString "can" r) :: acc)
        | _ => throw canBad
      let rs ← roles []
      if rs.isEmpty then throw "can needs at least one role: (can (Shop) ...)"
      match ← next () with
      | some .lp => pure ()
      | _ => throw canBad
      let goal ← match ← next () with
        | some (.name g) => pure g
        | _ => throw canBad
      let xs ← args #[]
      match ← next () with
      | some .rp => pure ()
      | _ => throw "can takes exactly roles and one goal"
      match goal, xs.toList with
      | "next", [f] => return .canNext rs f
      | "eventually", [f] => return .canUntil rs .tt f
      | "until", [a, c] => return .canUntil rs a c
      | "always", [f] => return .canAlways rs f
      | "never", [f] => return .canAlways rs (.not f)
      | _, _ => throw canBad
    | "state" =>
      let bad := "state takes a message and, where the conversation may stop, the word stop: (state M) or (state M stop)"
      let m ← match ← next () with
        | some (.name x) => checkString op x
        | _ => throw bad
      match ← next () with
      | some .rp => return .state m false
      | some (.name "stop") =>
        match ← next () with
        | some .rp => return .state m true
        | _ => throw bad
      | _ => throw bad
    | "start" =>
      match ← next () with
      | some (.name "stop") =>
        match ← next () with
        | some .rp => return .start true
        | _ => throw "start takes nothing, or the word stop: start or (start stop)"
      | _ => throw "start takes nothing, or the word stop: start or (start stop)"
    | "transition" | "final" =>
      let xs ← tableStates #[]
      if op == "final" then
        match xs.toList with
        | [.state m false] => return .final m
        | _ => throw "final takes one message name: (final M)"
      else
        match xs.toList with
        | a :: b :: bs => return .transition a (b :: bs)
        | _ => throw "transition takes a state and at least one next state"
    | "after" => throw Dag.retiredAfter
    | "at" => return .atState (← nameArg ())
    | "where" => return .whereAtom (← nameArg ())
    | "identified" =>
      let w ← nameArg ()
      if w == "receiver" || w == "sender" then return .identified w
      throw s!"identified takes receiver or sender, not {(w.take 40).toString}: (identified receiver)"
    | "claimed" => return .claimed (← nameArg ())
    | "onNet" | "sealed" =>
      match ← next () with
      | some .rp => return .link op
      | _ => throw s!"{op} takes nothing: ({op})"
    | "crashed" => return .cut "crashed" (← nameArg ())
    | "lost" => return .cut "lost" (← nameArg ())
    | "down" => return .cut "down" (← nameArg ())
    | "secret" =>
      let rec kv (fr to fi : Option String) : StateT SexprState (Except String) Formula := do
        match ← next () with
        | some .rp => return .secret fr to fi
        | some (.name k) =>
          let v ← match ← next () with
            | some (.name v) => checkString ("secret." ++ k) v
            | _ => throw s!"secret {k} takes a name"
          match k with
          | "from" => kv (some v) to fi
          | "to" => kv fr (some v) fi
          | "field" => kv fr to (some v)
          | _ => throw s!"secret takes only from, to and field, not {(k.take 40).toString}"
        | _ => throw "secret takes from, to and field followed by names"
      kv none none none
    | "knows" => throw Dag.retiredKnows
    | "derives" | "field" | "predicate" | "derived" =>
      throw s!"{op} has structure the s-expression form does not carry; write it in the JSON form"
    | _ =>
      let xs ← args #[]
      let need := fun (k : Nat) => if xs.size == k then pure () else throw s!"{op} takes {k} formula{if k == 1 then "" else "s"}"
      match op with
      | "not" => need 1; return .not xs[0]!
      | "never" => need 1; return .never xs[0]!
      | "EX" => need 1; return .ex xs[0]! | "AX" => need 1; return .ax xs[0]!
      | "EF" => need 1; return .ef xs[0]! | "AF" => need 1; return .af xs[0]!
      | "EG" => need 1; return .eg xs[0]! | "AG" => need 1; return .ag xs[0]!
      | "and" => if xs.isEmpty then throw "and needs at least one formula" else return .and xs.toList
      | "or" => if xs.isEmpty then throw "or needs at least one formula" else return .or xs.toList
      | "implies" => need 2; return .implies xs[0]! xs[1]!
      | "stronglyImplies" => need 2; return .stronglyImplies xs[0]! xs[1]!
      | "ifEver" => need 2; return .ifEver xs[0]! xs[1]!
      | "outcomes" => if xs.size < 2 then throw "outcomes needs at least two formulas" else return .outcomes xs.toList
      | "follows" => if xs.size < 2 then throw "follows needs a formula and at least one next formula" else return .follows xs[0]! (xs.toList.drop 1)
      | "leadsTo" => need 2; return .leadsTo xs[0]! xs[1]!
      -- eventually is a word for AF, the same as inevitably; weaklyImplies is always over ifEver
      -- (selfhost.mcp.logic.implication)
      | "eventually" => need 1; return Word.inevitably.apply xs.toList
      | "weaklyImplies" => need 2; return .ag (.ifEver xs[0]! xs[1]!)
      | "permitted" => need 1; return permittedOf xs[0]!
      | "forbidden" => need 1; return forbiddenOf xs[0]!
      | "obliged" => need 1; return obligedOf xs[0]!
      | "precedes" => need 2; return .precedes xs[0]! xs[1]!
      | "EU" => need 2; return .eu xs[0]! xs[1]! | "AU" => need 2; return .au xs[0]! xs[1]!
      | "EW" => need 2; return .ew xs[0]! xs[1]! | "AW" => need 2; return .aw xs[0]! xs[1]!
      | other =>
        if let some w := Word.ofName? other then
          need w.arity
          -- a word is its primitive; LeanFM writes every primitive as its word (selfhost.mcp.logic.words)
          return w.apply xs.toList
        if unsupportedOperators.contains other then return .unsupported other
        match pathOperatorHint other with
        | some hint => throw ("typing error: " ++ hint)
        | none => throw s!"unknown operator \"{(other.take 40).toString}\"; see leanfm://language/logic-reference"

/-- A formula written as an s-expression, with the caller's bounds. -/
def parseSexpr (s : String) (b : Bounds := bounds) : Except String Formula := do
  if s.length > b.maxArgumentBytes then throw s!"formula text exceeds {b.maxArgumentBytes} bytes"
  let ts ← sexprTokens s
  let (f, st) ← (sexprFormula ts b 0).run {}
  if st.pos != ts.size then throw "text follows the formula"
  return f

partial def parseFormula (j : Json) (depth : Nat := 0) (bnd : Bounds := bounds) : Except String Formula := do
  if depth > bnd.maxDepth then throw s!"formula nesting exceeds depth {bnd.maxDepth}"
  match j with
  | .bool true => return .tt
  | .bool false => return .ff
  | .str "stop" => return .terminal
  | .str "violated" => return .violated
  | .str "onNet" => return .link "onNet"
  | .str "sealed" => return .link "sealed"
  | .str "start" => return .start false
  | .str "terminal" => throw Dag.retiredTerminal
  | .str "true" => return .tt
  | .str "false" => return .ff
  | .str s =>
    let t := s.trimAscii.toString
    if t.startsWith "(" || t.startsWith "#" then parseSexpr s bnd else
    throw ("bare string \"" ++ (s.take 40).toString ++ "\" is not a formula; write {\"at\": state}, {\"on\": message} or \"stop\"")
  | .obj _ =>
    match keyValues j with
    | [(op, arg)] =>
      let one := fun (k : Formula → Formula) => do return k (← parseFormula arg (depth + 1) bnd)
      let two := fun (k : Formula → Formula → Formula) => do
        match arg with
        | .arr #[a, b] => return k (← parseFormula a (depth + 1) bnd) (← parseFormula b (depth + 1) bnd)
        | _ => throw s!"{op} takes an array of exactly two formulas"
      let many := fun (k : List Formula → Formula) => do
        match arg with
        | .arr items =>
          if items.isEmpty then throw s!"{op} needs at least one formula"
          return k (← items.toList.mapM (parseFormula · (depth + 1) bnd))
        | _ => throw s!"{op} takes an array of formulas"
      let atomStr := fun (k : String → Formula) => do
        match str? arg with
        | some s => return k (← checkString op s)
        | none => throw s!"{op} takes a string"
      match op with
      | "at" => atomStr .atState
      | "on" => atomStr .after
      | "knowsThat" =>
        let bad := "knowsThat takes {\"role\": R, \"that\": formula}"
        match (arg.getObjVal? "role").toOption.bind str?, (arg.getObjVal? "that").toOption with
        | some r, some f =>
          if let .obj kvs := arg then
            if kvs.size != 2 then throw bad
          return .knowsThat (← checkString "knowsThat.role" r) (← parseFormula f (depth + 1) bnd)
        | _, _ => throw bad
      | "fairly" | "stronglyFairly" =>
        -- {"fairly": {"messages": [...], "formula": φ}}, and stronglyFairly (selfhost.logic.fairness)
        let bad := "fairly takes {\"messages\": [M, ...], \"formula\": formula}"
        match (arg.getObjVal? "messages").toOption, (arg.getObjVal? "formula").toOption with
        | some (.arr xs), some f =>
          let ms ← xs.toList.mapM (fun x => match str? x with
            | some m => checkString "fairly.messages" m
            | none => .error "fairly.messages are strings")
          if ms.isEmpty then throw "fairly needs at least one message"
          return .fairly (op == "stronglyFairly") ms (← parseFormula f (depth + 1) bnd)
        | _, _ => throw bad
      | "can" =>
        -- {"can": {"roles": [...], "eventually": φ}} (selfhost.logic.atl)
        let canBad := "can takes {\"roles\": [role, ...]} and one goal: next, eventually, until (two formulas), always or never"
        match arg with
        | .obj kvs =>
          let rs ← match (arg.getObjVal? "roles").toOption with
            | some (.arr xs) => xs.toList.mapM (fun x => match str? x with
                | some r => checkString "can.roles" r
                | none => .error "can.roles are strings")
            | _ => throw canBad
          if rs.isEmpty then throw "can needs at least one role"
          match kvs.toList.filter (fun (k, _) => k != "roles") with
          | [("next", f)] => return .canNext rs (← parseFormula f (depth + 1) bnd)
          | [("eventually", f)] => return .canUntil rs .tt (← parseFormula f (depth + 1) bnd)
          | [("until", .arr #[a, c])] => return .canUntil rs (← parseFormula a (depth + 1) bnd) (← parseFormula c (depth + 1) bnd)
          | [("always", f)] => return .canAlways rs (← parseFormula f (depth + 1) bnd)
          | [("never", f)] => return .canAlways rs (.not (← parseFormula f (depth + 1) bnd))
          | _ => throw canBad
        | _ => throw canBad
      | "start" =>
        match arg with
        | .str "stop" => return .start true
        | _ => throw "start takes \"stop\": {\"start\": \"stop\"}, or is the string \"start\""
      | "final" => atomStr .final
      | "transition" =>
        match arg with
        | .arr xs =>
          let fs ← xs.toList.mapM (fun x => parseFormula x (depth + 1) bnd)
          unless fs.all (fun | .state .. | .start _ => true | _ => false) do
            throw "transition takes states: {\"state\": M}, {\"state\": [M, \"stop\"]}, \"start\" or {\"start\": \"stop\"}"
          match fs with
          | a :: b :: bs => return .transition a (b :: bs)
          | _ => throw "transition takes a state and at least one next state"
        | _ => throw "transition takes an array of states"
      | "state" =>
        let bad := "state takes a message, or [message, \"stop\"] where the conversation may stop"
        match arg with
        | .str m => return .state (← checkString op m) false
        | .arr #[.str m, .str "stop"] => return .state (← checkString op m) true
        | _ => throw bad
      | "after" => throw Dag.retiredAfter
      | "predicate" => atomStr .predicate
      | "derived" => atomStr .derived
      | "claimed" => atomStr .claimed
      | "crashed" => atomStr (.cut "crashed")
      | "lost" => atomStr (.cut "lost")
      | "down" => atomStr (.cut "down")
      | "knows" => throw Dag.retiredKnows
      | "derives" =>
        let actor ← match (arg.getObjVal? "actor").toOption.bind str? with
          | some a => checkString "derives.actor" a
          | none => throw "derives needs a string actor"
        let term ← match (arg.getObjVal? "term").toOption with
          | some t => boundedTerm t
          | none => throw "derives needs a term"
        return .knows actor term
      | "secret" =>
        match arg with
        | .obj kvs =>
          if let some (k, _) := kvs.toList.find? (fun (k, _) => !["from", "to", "field"].contains k) then
            throw s!"secret takes only from, to and field, not {k.take 40}"
          let opt := fun (k : String) => do
            match (arg.getObjVal? k).toOption with
            | none => pure none
            | some v => match str? v with
              | some x => some <$> checkString ("secret." ++ k) x
              | none => throw s!"secret.{k} is a string"
          return .secret (← opt "from") (← opt "to") (← opt "field")
        | _ => throw "secret takes an object {from?, to?, field?}; {} means any secret"
      | "identified" =>
        match str? arg with
        | some w =>
          if w == "receiver" || w == "sender" then return .identified w
          throw s!"identified takes \"receiver\" or \"sender\", not {w.take 40}"
        | none => throw "identified takes \"receiver\" or \"sender\": {\"identified\": \"receiver\"}"
      | "where" =>
        match str? arg with
        | some c => return .whereAtom (← checkString "where" c)
        | none => throw "where takes a conjunct as a string, such as {\"where\": \"c.amount = p.amount\"}"
      | "field" =>
        let get := fun (k : String) => match (arg.getObjVal? k).toOption.bind str? with
          | some v => checkString ("field." ++ k) v
          | none => .error s!"field needs a string {k}"
        return .field (← get "message") (← get "name") (← get "value")
      | "not" => one .not
      | "never" => one .never
      | "EX" => one .ex | "AX" => one .ax | "EF" => one .ef | "AF" => one .af
      | "EG" => one .eg | "AG" => one .ag
      | "and" => many .and
      | "or" => many .or
      | "implies" => two .implies
      | "stronglyImplies" => two .stronglyImplies
      | "ifEver" => two .ifEver
      | "outcomes" => do
        let f ← many .outcomes
        match f with
        | .outcomes (_ :: _ :: _) => return f
        | _ => throw "outcomes needs at least two formulas"
      | "follows" => do
        match ← many .and with
        | .and (a :: b :: bs) => return .follows a (b :: bs)
        | _ => throw "follows needs a formula and at least one next formula"
      | "leadsTo" => two .leadsTo
      | "eventually" => one (fun f => Word.inevitably.apply [f])
      | "weaklyImplies" => two (fun a b => .ag (.ifEver a b))
      | "permitted" => one permittedOf
      | "forbidden" => one forbiddenOf
      | "obliged" => one obligedOf
      | "precedes" => two .precedes
      | "EU" => two .eu | "AU" => two .au | "EW" => two .ew | "AW" => two .aw
      | other =>
        if let some w := Word.ofName? other then
          match w.arity with
          | 1 => return ← one (fun f => w.apply [f])
          | _ => return ← two (fun a b => w.apply [a, b])
        if unsupportedOperators.contains other then return .unsupported other
        match pathOperatorHint other with
        | some hint => throw ("typing error: " ++ hint)
        | none => throw s!"unknown operator \"{other.take 40}\"; see leanfm://language/logic-reference"
    | [] => throw "empty object is not a formula"
    | _ => throw "a formula object has exactly one operator key"
  | _ => throw "a formula is a JSON object, true, false or \"stop\""

/-- A formula a tool writes back out as a tree (explain_formula, classify_requirement and the other
logic tools): at most maxFormulaNodes nodes as a tree, with the caller's bounds. -/
def parseBounded (j : Json) (b : Bounds := bounds) : Except String Formula := do
  let f ← parseFormula j 0 b
  let n := (Dag.ofFormula f).treeSize (b.maxFormulaNodes + 1)
  if n > b.maxFormulaNodes then
    throw s!"formula has {if n > b.maxFormulaNodes then s!"more than {b.maxFormulaNodes}" else toString n} nodes; the bound is {b.maxFormulaNodes}{b.hint "formula"}"
  return f

/-- A formula check_ctl decides (and session_ctl through it): at most maxFormulaNodes distinct
subformulas, however large it would be as a tree (selfhost.session.ctl-scale). -/
def parseShared (j : Json) (b : Bounds := bounds) : Except String Formula := do
  let f ← parseFormula j 0 b
  let n := (Dag.ofFormula f).size
  if n > b.maxFormulaNodes then
    throw s!"formula has {n} distinct subformulas; the bound is {b.maxFormulaNodes}{b.hint "formula"}"
  return f

/-! ## Task models -/

structure Transition where
  src : String
  dst : String
  message : String
  sender : Option String := none
  receiver : Option String := none
  /-- the message as a symbolic term, for knowledge atoms -/
  term : Option LeanFM.Session.Knowledge.Msg := none
  /-- a claim this transition makes, for `claimed` atoms -/
  claim : Option String := none
  /-- the secret field paths its message carries, for `secret` atoms -/
  secrets : List String := []
  /-- the where conjuncts its message keeps, written back by the condition language, for `where` atoms -/
  wheres : List String := []
  /-- marked breach in the protocol, for the `violated` atom (selfhost.logic.deontic) -/
  breach : Bool := false
  /-- who has verified whom on its connection, `receiver` and `sender`, for the `identified` atom
  (selfhost.session.tls) -/
  identified : List String := []
  /-- what the deployment says of its link, `onNet` and `sealed`, for the `link` atoms
  (selfhost.transport.plaintext) -/
  link : List String := []
deriving Repr, Inhabited

structure TaskModel where
  id : String
  states : List String
  initial : String
  terminals : List String
  transitions : List Transition
  canonical : Bool
  /-- actors whose knowledge the model tracks: name, initial terms, and whether they see every
  channel (a network attacker) rather than only transitions they send or receive -/
  knowers : List (String × List LeanFM.Session.Knowledge.Msg × Bool) := []
deriving Repr, Inhabited

/-- The tasks a call may name by id and the message schemas a trace is checked against. The checker
takes them as an argument and knows none of its own: LeanFM's are LLMGenerated.Catalog.canonical, which
the tool layer passes, so the checker never depends on LeanFM's specification (reports/layers.md). -/
structure Catalog where
  tasks : List TaskRequirement := []
  messages : List MessageSchema := []

def ofRequirement (t : TaskRequirement) : TaskModel :=
  { id := t.id, states := t.states.map (·.id), initial := t.initialState
  , terminals := (t.states.filter (·.terminal)).map (·.id)
  , transitions := t.transitions.map fun tr => { src := tr.src, dst := tr.dst, message := tr.message }
  , canonical := true }

def strings (j : Json) (what : String) (limit : Nat) : Except String (List String) := do
  match j with
  | .arr items =>
    if items.size > limit then throw s!"{what} has {items.size} entries; the bound is {limit}"
    items.toList.mapM fun item => match str? item with
      | some s => checkString what s
      | none => .error s!"{what} entries are strings"
  | _ => throw s!"{what} is an array of strings"

def parseDraft (j : Json) (b : Bounds := bounds) : Except String TaskModel := do
  let field := fun (k : String) => (j.getObjVal? k).toOption
  let states ← (strings ((field "states").getD (Json.arr #[])) "states" b.maxDraftStates).mapError (· ++ b.hint "states")
  if states.isEmpty then throw "a draft task needs states"
  let initial ← match (field "initial").bind str? with
    | some s => pure s
    | none => throw "a draft task needs a string initial state"
  let terminals ← strings ((field "terminals").getD (Json.arr #[])) "terminals" b.maxDraftStates
  let transitions ← match field "transitions" with
    | some (.arr items) =>
      if items.size > b.maxDraftTransitions then
        throw s!"draft has {items.size} transitions; the bound is {b.maxDraftTransitions}{b.hint "transitions"}"
      items.toList.mapM fun t => do
        let g := fun (k : String) => match (t.getObjVal? k).toOption.bind str? with
          | some v => checkString ("transition." ++ k) v
          | none => .error s!"each transition needs a string {k}"
        let opt := fun (k : String) => (t.getObjVal? k).toOption.bind str?
        let term ← match (t.getObjVal? "term").toOption with
          | some tj => some <$> boundedTerm tj
          | none => pure none
        let claim ← match opt "claim" with
          | some c => some <$> checkString "transition.claim" c
          | none => pure none
        let secrets ← match (t.getObjVal? "secrets").toOption with
          | some j => strings j "transition.secrets" b.maxPredicates
          | none => pure []
        let wheres ← match (t.getObjVal? "wheres").toOption with
          | some j => strings j "transition.wheres" b.maxPredicates
          | none => pure []
        let tr : Transition := { src := ← g "src", dst := ← g "dst", message := ← g "message"
                               , sender := opt "from", receiver := opt "to", term, claim, secrets
                               , wheres
                               , breach := (t.getObjValAs? Bool "breach").toOption.getD false
                               , identified := ← match (t.getObjVal? "identified").toOption with
                                   | some j => do
                                     let ws ← strings j "transition.identified" 2
                                     if ws.all (fun w => w == "receiver" || w == "sender") then pure ws
                                     else throw "transition.identified lists receiver and sender only"
                                   | none => pure []
                               , link := ← match (t.getObjVal? "link").toOption with
                                   | some j => do
                                     let ws ← strings j "transition.link" 2
                                     if ws.all (fun w => w == "onNet" || w == "sealed") then pure ws
                                     else throw "transition.link lists onNet and sealed only"
                                   | none => pure [] }
        return tr
    | some _ => throw "transitions is an array"
    | none => pure []
  -- each distinct conjunct is read once: a protocol's model repeats the same few on thousands of
  -- steps, and reading each copy cost GoServer's draft 9 s of its 12
  let transitions := Id.run do
    let mut seen : Std.HashMap String String := {}
    let mut out : Array Transition := #[]
    for tr in transitions do
      let mut ws : List String := []
      for w in tr.wheres do
        match seen.get? w with
        | some n => ws := n :: ws
        | none =>
          let n := normConjunct w
          seen := seen.insert w n
          ws := n :: ws
      out := out.push { tr with wheres := ws.reverse }
    return out.toList
  let declared : Std.HashSet String := states.foldl (·.insert ·) {}
  let unknown := ([initial] ++ terminals ++ transitions.flatMap (fun t => [t.src, t.dst])).filter (!declared.contains ·)
  if let some s := unknown.head? then throw s!"draft refers to undeclared state \"{s}\""
  let knowers ← match field "knowledge" with
    | some (.obj kvs) =>
      if kvs.size > b.maxPredicates then throw s!"knowledge declares {kvs.size} actors; the bound is {b.maxPredicates}"
      kvs.toList.mapM fun (actor, decl) => do
        let actor ← checkString "knowledge actor" actor
        let initial ← match (decl.getObjVal? "initial").toOption with
          | some (.arr items) =>
            if items.size > b.maxPredicates then throw s!"{actor}'s initial knowledge has {items.size} terms; the bound is {b.maxPredicates}"
            items.toList.mapM boundedTerm
          | some _ => throw "initial is an array of terms"
          | none => pure []
        let seesAll := match (decl.getObjVal? "seesAll").toOption with | some (.bool b) => b | _ => false
        return (actor, initial, seesAll)
    | some _ => throw "knowledge maps each actor to {initial, seesAll}"
    | none => pure []
  if (field "secrets").isSome then
    throw "a draft marks no secrets in a list: name each secret with _secr (nb_secr), and derives asks about it by that name"
  let id := ((field "id").bind str?).getD "draft"
  return { id, states, initial, terminals, transitions, canonical := false, knowers }

def resolveTask (cat : Catalog) (j : Json) (b : Bounds := bounds) : Except String TaskModel :=
  match j with
  | .str id => match cat.tasks.find? (·.id == id) with
    | some t => .ok (ofRequirement t)
    | none => .error s!"unknown canonical task \"{id.take 60}\"; known tasks: {", ".intercalate (cat.tasks.map (·.id))}"
  | .obj _ => parseDraft j b
  | _ => .error "task is a canonical task id string or an inline draft object"

def TaskModel.messages (t : TaskModel) : List String := (t.transitions.map (·.message)).eraseDups

/-- A name ending in _secr, a session copy (`na_secr#2`) included. -/
def markedName (n : String) : Bool := ((n.splitOn "#").headD n).endsWith "_secr"

/-- Whether a derives atom may ask about `v`: it carries an atom or key whose name ends in _secr, the only
mark (selfhost.mcp.logic.secrets). -/
partial def termMarked (v : LeanFM.Session.Knowledge.Msg) : Bool :=
  let rec names : LeanFM.Session.Knowledge.Msg → List String
    | .atom n | .key n => [n]
    | .pk _ | .sk _ => []
    | .pair a b | .enc a b => names a ++ names b
    | .hash b => names b
  (names v).any markedName

/-- Whether a secret field path is the one a secret atom names: the whole path, or its last segment. -/
def secretPathNames (field path : String) : Bool :=
  path == field || path.endsWith ("." ++ field)

def unknownAtoms (t : TaskModel) (f : Formula) : List String :=
  -- the task's messages and states gathered once per formula, not once per atom: a protocol's model
  -- has tens of thousands of steps with a few hundred labels
  let messages : Std.HashSet String := t.transitions.foldl (fun m tr => m.insert tr.message) {}
  let states : Std.HashSet String := t.states.foldl (·.insert ·) {}
  (f.atoms.filterMap fun
    | .atState s => if states.contains s then none else some ("unknown state " ++ s)
    | .after m | .state m _ | .final m => if messages.contains m then none else some ("unknown message " ++ m ++ " for task " ++ t.id)
    | .field m _ _ => if messages.contains m then none else some ("unknown message " ++ m ++ " for task " ++ t.id)
    | .claimed c => if t.transitions.any (·.claim == some c) then none
        else some ("no transition of task " ++ t.id ++ " makes the claim " ++ c)
    | .cut k n =>
        let step := if k == "down" then s!"crashed {n}" else k ++ " " ++ n
        let drop := if k == "down" then s!"crashed {n}" else s!"{k} {n}"
        if t.transitions.any (·.message == step) then none
        else some s!"({k} {n}) is about a step the model of task {t.id} never takes: write allowing ({drop}) on the entry, which adds it"
    | .knows a v => if !t.knowers.any (·.1 == a) then
          some ("actor " ++ a ++ " has no declared knowledge in task " ++ t.id ++ "; add it to the draft's knowledge field")
        -- asking whether an actor knows a term is a secrecy question; marking the term asks it
        else if termMarked v then none
        else some ("derives asks about " ++ v.render ++ ", which is not marked secret: name it with _secr (" ++
          (match v with | .atom n | .key n => n ++ "_secr" | _ => "a name inside it") ++ "), the only way to mark a secret, then ask")
    | .secret a b f =>
      let carrying := t.transitions.filter (!·.secrets.isEmpty)
      if carrying.isEmpty then some ("no transition of task " ++ t.id ++ " carries a secret field (a field path ending in _secr), so a secret atom would hold nowhere")
      else if let some x := f.filter (fun x => !carrying.any (·.secrets.any (secretPathNames x))) then
        some ("no transition of task " ++ t.id ++ " carries a secret field " ++ x)
      -- a role that exists but never handles a secret is a question the check answers, not an error
      else if let some x := (a.toList ++ b.toList).find? (fun x => !t.transitions.any (fun tr => tr.sender == some x || tr.receiver == some x)) then
        some ("task " ++ t.id ++ " has no role " ++ x ++ " (no transition sends or receives as " ++ x ++ ")")
      else none
    | _ => none) ++
  -- a coalition or a knower that is no role of the task would be answered silently, as a role with no
  -- moves or that sees nothing: refused instead, naming it (selfhost.logic.atl, selfhost.logic.knows-that)
  f.namedRoles.filterMap (fun x =>
      if t.transitions.any (fun tr => tr.sender == some x || tr.receiver == some x) then none
      else some ("task " ++ t.id ++ " has no role " ++ x ++ " (no transition sends or receives as " ++ x ++ ")"))
  |>.eraseDups

/-! ## Kripke structure -/

structure Node where
  state : String
  message : Option String
  /-- each declared knower's knowledge, taken apart and kept in one order, so that nodes reached
  with different knowledge stay different -/
  knowledge : List (List LeanFM.Session.Knowledge.Msg) := []
  /-- the claims made on the path here, in one order -/
  claims : List String := []
  /-- the step that reached this node: its sender, receiver and the secret paths it carried -/
  sender : Option String := none
  receiver : Option String := none
  secrets : List String := []
  /-- the where conjuncts the step that reached this node kept -/
  wheres : List String := []
  /-- the step that reached this node was a breach (selfhost.logic.deontic) -/
  breach : Bool := false
  /-- who had verified whom on the step that reached this node (selfhost.session.tls) -/
  identified : List String := []
  /-- what the deployment said of the link of the step that reached this node -/
  link : List String := []
deriving Repr, BEq, Inhabited

def canonTerms (K : List LeanFM.Session.Knowledge.Msg) : List LeanFM.Session.Knowledge.Msg :=
  K.mergeSort (fun x y => decide (x.render ≤ y.render))

/-- What each knower holds after a transition: a term reaches an actor that sends or receives it,
or that sees every channel. -/
def TaskModel.learnOn (t : TaskModel) (tr : Transition) (ks : List (List LeanFM.Session.Knowledge.Msg)) :
    List (List LeanFM.Session.Knowledge.Msg) :=
  (t.knowers.zip ks).map fun ((actor, _, seesAll), K) =>
    match tr.term with
    | some m => if seesAll || tr.sender == some actor || tr.receiver == some actor
        then canonTerms (LeanFM.Session.Knowledge.learn K m) else K
    | none => K

structure Model where
  task : TaskModel
  nodes : Array Node
  succ : Array (Array Nat)
  deadlocks : List String
  /-- each step's senders, beside `succ` (a stutter step has none): whose move a step is, for
  (can ...) (selfhost.logic.atl) -/
  owners : Array (Array (List String)) := #[]
  /-- each step's senders and receivers, beside `succ`: who sees a step, for knowsThat
  (selfhost.logic.knows-that) -/
  parties : Array (Array (List String)) := #[]
deriving Inhabited

/-- A node's identity as a string, for the index: equal exactly when the nodes are equal. -/
def nodeKey (n : Node) : String :=
  -- most models track no knowledge and no claims: then a node is its state and last message
  -- the where conjuncts a step kept join the cheap key, so protocols with where clauses stay fast
  if n.knowledge.all (·.isEmpty) && n.claims.isEmpty && n.secrets.isEmpty then
    s!"{n.knowledge.length}\u0001{n.state}\u0001{n.message.getD "\u0002"}\u0001{"\u0003".intercalate n.wheres}{if n.breach then "\u0004" else ""}\u0005{",".intercalate n.identified}\u0006{",".intercalate n.link}"
  else reprStr n

/-- Breadth-first construction; `none` when the node bound is exceeded. Transitions are indexed by
their source and nodes by their key, so building is linear in the model, not quadratic. -/
def buildModelRaw (t : TaskModel) (b : Bounds := bounds) : Option Model := Id.run do
  let start := t.knowers.map fun (_, init, _) => canonTerms (LeanFM.Session.Knowledge.analz init)
  let first : Node := { state := t.initial, message := none, knowledge := start }
  let mut nodes : Array Node := #[first]
  let mut index : Std.HashMap String Nat := (({} : Std.HashMap String Nat).insert (nodeKey first) 0)
  let mut bySrc : Std.HashMap String (Array Transition) := {}
  for tr in t.transitions do
    bySrc := bySrc.insert tr.src ((bySrc.getD tr.src #[]).push tr)
  let terminals : Std.HashSet String := t.terminals.foldl (·.insert ·) {}
  let mut succ : Array (Array Nat) := #[]
  let mut owners : Array (Array (List String)) := #[]
  let mut parties : Array (Array (List String)) := #[]
  let mut deadlocks : List String := []
  let mut i := 0
  let mut fuel := b.maxModelNodes + 1
  while i < nodes.size && fuel > 0 do
    fuel := fuel - 1
    let n := nodes[i]!
    let outs := (bySrc.getD n.state #[]).toList
    -- where the conversation may stop, stopping is one of the steps, beside any others
    let stutter := terminals.contains n.state || outs.isEmpty
    let mut next : Array Nat := #[]
    let mut own : Array (List String) := #[]
    let mut sees : Array (List String) := #[]
    if stutter then
      next := #[i]
      own := #[[]]
      sees := #[[]]
    do
      for tr in outs do
        let claims := match tr.claim with
          | some c => if n.claims.contains c then n.claims else (c :: n.claims).mergeSort (· ≤ ·)
          | none => n.claims
        -- the sender and receiver distinguish nodes only for steps that carry a secret, so a
        -- model without secrets keeps its size
        let m : Node := { state := tr.dst, message := some tr.message, knowledge := t.learnOn tr n.knowledge, claims
                        , sender := if tr.secrets.isEmpty then none else tr.sender
                        , receiver := if tr.secrets.isEmpty then none else tr.receiver, secrets := tr.secrets
                        , wheres := tr.wheres, breach := tr.breach, identified := tr.identified, link := tr.link }
        let k := nodeKey m
        match index.get? k with
        | some j =>
          -- a step back to the same node is a step, not the stop beside it
          match (next.zipIdx.find? fun (x, q) => x == j && !(stutter && q == 0)).map (·.2) with
          | some q =>
            own := own.modify q (fun os => (tr.sender.toList ++ os).eraseDups)
            sees := sees.modify q (fun os => (tr.sender.toList ++ tr.receiver.toList ++ os).eraseDups)
          | none =>
            next := next.push j; own := own.push tr.sender.toList
            sees := sees.push (tr.sender.toList ++ tr.receiver.toList).eraseDups
        | none =>
          if nodes.size >= b.maxModelNodes then return none
          index := index.insert k nodes.size
          nodes := nodes.push m
          next := next.push (nodes.size - 1)
          own := own.push tr.sender.toList
          sees := sees.push (tr.sender.toList ++ tr.receiver.toList).eraseDups
    succ := succ.push next
    owners := owners.push own
    parties := parties.push sees
    i := i + 1
  -- the states with no way on that may not end, in order of first visit, found after the walk:
  -- updated inside it, this list made the compiler copy the walk's state on every step, and
  -- GoServer's model took 14.4 s instead of 0.1 (selfhost.session.ctl-scale)
  let mut seenDead : Std.HashSet String := {}
  for n in nodes do
    if !terminals.contains n.state && (bySrc.getD n.state #[]).isEmpty && !seenDead.contains n.state then
      seenDead := seenDead.insert n.state
      deadlocks := deadlocks ++ [n.state]
  return some { task := t, nodes, succ, deadlocks, owners, parties }

/-- A model is closed when every node has its successor list and every successor is a node: a
construction that stopped before visiting every node is not (selfhost.mcp.logic.bounds-honest). -/
def Model.closedB (m : Model) : Bool :=
  m.succ.size == m.nodes.size && m.succ.all (·.all (· < m.nodes.size))

/-- The model of a task, `none` past the node bound or when the construction is not closed. -/
def buildModel (t : TaskModel) (b : Bounds := bounds) : Option Model :=
  (buildModelRaw t b).filter Model.closedB

namespace Model

def size (m : Model) : Nat := m.nodes.size
def all (m : Model) (b : Bool) : Array Bool := Array.replicate m.size b
def mapI (m : Model) (f : Nat → Bool) : Array Bool := (Array.range m.size).map f
def get (a : Array Bool) (i : Nat) : Bool := a[i]?.getD false

def lfp (m : Model) (step : Array Bool → Array Bool) : Array Bool := Id.run do
  let mut z := m.all false
  for _ in [0:m.size + 2] do
    let z' := step z
    if z' == z then return z
    z := z'
  return z

def existsSucc (m : Model) (z : Array Bool) (i : Nat) : Bool := (m.succ[i]?.getD #[]).any (get z ·)

/-- The states role r cannot tell apart, as a class number per node: the ends of every step r neither
sends nor receives are joined (union-find with path halving), so a class is a set of states joined by
runs r takes no part in (selfhost.logic.knows-that). -/
def silentClasses (m : Model) (r : String) : Array Nat := Id.run do
  let n := m.size
  let mut parent : Array Nat := Array.range n
  for v in [0:n] do
    let ss := m.succ[v]?.getD #[]
    let ps := m.parties[v]?.getD #[]
    for q in [0:ss.size] do
      if !(ps[q]?.getD []).contains r then
        -- find both roots, halving the paths on the way
        let mut a := v
        for _ in [0:n] do
          if parent[a]! == a then break
          parent := parent.set! a (parent[parent[a]!]!)
          a := parent[a]!
        let mut b := ss[q]!
        for _ in [0:n] do
          if parent[b]! == b then break
          parent := parent.set! b (parent[parent[b]!]!)
          b := parent[b]!
        if a != b then parent := parent.set! (max a b) (min a b)
  -- every node to its root
  let mut cls : Array Nat := Array.replicate n 0
  for v in [0:n] do
    let mut a := v
    for _ in [0:n] do
      if parent[a]! == a then break
      a := parent[a]!
    cls := cls.set! v a
  return cls

/-- knowsThat over a truth set: a node holds when every node of its class does. -/
def knowsSet (m : Model) (r : String) (s : Array Bool) : Array Bool := Id.run do
  let cls := m.silentClasses r
  let mut ok : Array Bool := Array.replicate m.size true
  for v in [0:m.size] do
    if !get s v then ok := ok.set! (cls[v]!) false
  return m.mapI fun v => ok[cls[v]!]!

/-- A step another role can take: one sent by a role outside the coalition, or a stutter step,
which no one sends (selfhost.logic.atl). -/
def advStep (rs : List String) (os : List String) : Bool := os.isEmpty || os.any (!rs.contains ·)
/-- The roles down in a state of a model with crashes (selfhost.mcp.logic.assumptions-dropped): the
copies a crash makes are named `state|R down`, one suffix per role down. -/
def downsOf (state : String) : List String :=
  (state.splitOn "|").drop 1 |>.filterMap fun part =>
    if part.endsWith " down" then some (part.dropEnd 5).toString else none

/-- Who owns a crash or a loss step (selfhost.mcp.logic.assumptions-dropped): no role; a name no role can
have, since role names are identifiers. -/
def environment : String := "the environment"
/-- A step that lets the coalition wait: another role's step or a stutter, never a crash or loss alone,
which may happen but never must (selfhost.mcp.logic.assumptions-dropped). -/
def waitStep (rs : List String) (os : List String) : Bool := advStep rs os && os != [environment]
/-- A step the coalition can take: one sent by one of its roles. -/
def coalStep (rs : List String) (os : List String) : Bool := os.any (rs.contains ·)

/-- The coalition can force the next node into z from node i: every step another role can take
leads into z, and either another role has a step (the coalition may wait: some role moves, as every
check assumes) or one of the coalition's steps leads into z (selfhost.logic.atl). -/
def coalPre (m : Model) (rs : List String) (z : Array Bool) (i : Nat) : Bool :=
  let ss := m.succ[i]?.getD #[]
  let os := m.owners[i]?.getD #[]
  let steps := ss.zipIdx.map fun (j, q) => (j, os[q]?.getD [])
  steps.all (fun (j, o) => !advStep rs o || get z j) &&
    (steps.any (fun (_, o) => waitStep rs o) || steps.any (fun (j, o) => coalStep rs o && get z j))
def allSucc (m : Model) (z : Array Bool) (i : Nat) : Bool := (m.succ[i]?.getD #[]).all (get z ·)

/-- Satisfaction sets by explicit fixpoint labelling, walking the formula as a tree: the meaning the
shared evaluation below must give (tested against it), and the atoms' meaning. -/
partial def satTree (m : Model) : Formula → Array Bool
  | .tt => m.all true
  | .ff => m.all false
  | .atState s => m.nodes.map (·.state == s)
  | .after msg => m.nodes.map (·.message == some msg)
  | f@(.state ..) => satTree m f.expand
  | .start b => m.nodes.map (fun n => n.message.isNone && (m.task.terminals.contains n.state == b))
  | f@(.transition ..) | f@(.final _) => satTree m f.expand
  | .terminal => m.nodes.map (fun n => m.task.terminals.contains n.state)
  | .violated => m.nodes.map (·.breach)
  | .claimed c => m.nodes.map (·.claims.contains c)
  | .cut k n => if k == "down" then m.nodes.map (fun nd => Model.downsOf nd.state |>.contains n)
      else m.nodes.map (·.message == some (k ++ " " ++ n))
  | .secret a b f => m.nodes.map fun n =>
      !n.secrets.isEmpty && (a.all (n.sender == some ·)) && (b.all (n.receiver == some ·)) &&
      (f.all fun x => n.secrets.any (secretPathNames x))
  | .whereAtom c => let k := normConjunct c; m.nodes.map (·.wheres.contains k)
  | .identified w => m.nodes.map (·.identified.contains w)
  | .link w => m.nodes.map (·.link.contains w)
  | .knows a v =>
    match m.task.knowers.findIdx? (·.1 == a) with
    | some k => m.nodes.map fun n => LeanFM.Session.Knowledge.knows (n.knowledge[k]?.getD []) v
    | none => m.all false
  | .not f => (satTree m f).map (!·)
  | .and fs => fs.foldl (fun acc f => (acc.zip (satTree m f)).map fun (a, b) => a && b) (m.all true)
  | .or fs => fs.foldl (fun acc f => (acc.zip (satTree m f)).map fun (a, b) => a || b) (m.all false)
  | .implies a b => satTree m (.or [.not a, b])
  | .stronglyImplies a b => satTree m (.and [.ef a, .ag (.implies a b)])
  | .ifEver a b => satTree m (.implies a b)
  | .outcomes fs => satTree m (.and (fs.map .ef ++ [.af (.or fs)]))
  | f@(.follows ..) | f@(.leadsTo ..) | f@(.precedes ..) | f@(.word ..) => satTree m f.expand
  | .never f => satTree m (.ag (.not f))
  | .ex f => let s := satTree m f; m.mapI (m.existsSucc s)
  | .ax f => satTree m (.not (.ex (.not f)))
  | .ef f => satTree m (.eu .tt f)
  | .af f => satTree m (.au .tt f)
  | .eg f => satTree m (.not (.au .tt (.not f)))
  | .ag f => (satTree m (.ef (.not f))).map (!·)
  | .eu a b =>
    let sa := satTree m a; let sb := satTree m b
    m.lfp fun z => m.mapI fun i => get sb i || (get sa i && m.existsSucc z i)
  | .au a b =>
    let sa := satTree m a; let sb := satTree m b
    m.lfp fun z => m.mapI fun i => get sb i || (get sa i && m.allSucc z i)
  | .ew a b => satTree m (.or [.eu a b, .eg a])
  | .aw a b => (satTree m (.eu (.not b) (.and [.not a, .not b]))).map (!·)
  | .knowsThat r f =>
    -- the reference: each node's class by search over silent steps both ways
    let s := satTree m f
    let n := m.size
    let adj : Array (Array Nat) := Id.run do
      let mut a : Array (Array Nat) := Array.replicate n #[]
      for v in [0:n] do
        let ss := m.succ[v]?.getD #[]
        let ps := m.parties[v]?.getD #[]
        for q in [0:ss.size] do
          if !(ps[q]?.getD []).contains r then
            a := a.modify v (·.push ss[q]!)
            a := a.modify ss[q]! (·.push v)
      return a
    m.mapI fun v => Id.run do
      let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert v
      let mut work := #[v]
      while !work.isEmpty do
        let u := work.back!
        work := work.pop
        if !get s u then return false
        for w in adj[u]! do
          if !seen.contains w then seen := seen.insert w; work := work.push w
      return true
  | .canNext rs f => let s := satTree m f; m.mapI (m.coalPre rs s)
  | .canUntil rs a b =>
    let sa := satTree m a; let sb := satTree m b
    m.lfp fun z => m.mapI fun i => get sb i || (get sa i && m.coalPre rs z i)
  | .canAlways rs f =>
    -- the greatest fixpoint, by iterating down from every node
    let sa := satTree m f
    Id.run do
      let mut z := m.all true
      for _ in [0:m.size + 2] do
        let z' := m.mapI fun i => get sa i && m.coalPre rs z i
        if z' == z then return z
        z := z'
      return z
  | _ => m.all false


/-! ### Shared evaluation (selfhost.session.ctl-scale) -/

/-- The core operators every formula is rewritten into: true, atoms, not, and, and the three temporal
operators every other one is built from (selfhost.session.ctl-scale). -/
inductive COp | tt | atom | not | and | ex | eu | au
  /-- the coalition operators (selfhost.logic.atl); the node's atom is its formula-DAG node, whose
  name carries the roles -/
  | canX | canU | canG
  /-- knowsThat (selfhost.logic.knows-that); the atom is its formula-DAG node, whose name carries the role -/
  | knows
deriving BEq, Hashable, Repr, Inhabited

structure CKey where
  op : COp
  kids : Array Nat
  atom : Nat
deriving BEq, Hashable

/-- The DAG over core operators: atoms point at the formula DAG's atom nodes. -/
structure Core where
  ops : Array COp := #[]
  kids : Array (Array Nat) := #[]
  atom : Array Nat := #[]
  index : Std.HashMap CKey Nat := {}

def Core.mk' (c : Core) (op : COp) (kids : Array Nat) (atom : Nat := 0) : Core × Nat :=
  let key : CKey := { op, kids, atom }
  match c.index.get? key with
  | some i => (c, i)
  | none => let i := c.ops.size
    ({ ops := c.ops.push op, kids := c.kids.push kids, atom := c.atom.push atom, index := c.index.insert key i }, i)

/-- The formula DAG rewritten into core operators, with the meanings satTree gives the derived ones;
the root is the last node. -/
def Core.ofDag (d : Dag) : Core × Nat := Id.run do
  let mut c : Core := {}
  let mut ids : Array Nat := #[]
  let mut root := 0
  for i in [0:d.size] do
    let ks0 := (d.kids[i]!).map (ids[·]!)
    -- a transition is follows; final m is follows (state m stop) [state m stop] (selfhost.mcp.logic.state)
    let ks := if d.ops[i]! == "final" then ks0 ++ ks0 else ks0
    let k0 := ks[0]?.getD 0
    let k1 := ks[1]?.getD 0
    let mk := fun (c : Core) (op : COp) (kids : Array Nat) => c.mk' op kids
    -- the derived operators, each over the core: false is not true, or by De Morgan, AX as not EX
    -- not, EG as not A[true U not]
    let ffOf := fun (c : Core) => let (c, t) := mk c .tt #[]; mk c .not #[t]
    let orOf := fun (c : Core) (ks : Array Nat) =>
      if ks.isEmpty then ffOf c else
      let (c, ns) := ks.foldl (fun (acc : Core × Array Nat) k => let (c, n) := mk acc.1 .not #[k]; (c, acc.2.push n)) (c, #[])
      let (c, a) := mk c .and ns
      mk c .not #[a]
    let axOf := fun (c : Core) (k : Nat) => let (c, n) := mk c .not #[k]; let (c, e) := mk c .ex #[n]; mk c .not #[e]
    let egOf := fun (c : Core) (k : Nat) =>
      let (c, t) := mk c .tt #[]; let (c, n) := mk c .not #[k]; let (c, a) := mk c .au #[t, n]; mk c .not #[a]
    let (c', r) := match (match d.ops[i]! with | "transition" | "final" => "follows" | o => Word.coreOf o) with
      | "true" => mk c .tt #[]
      | "false" => ffOf c
      | "atom" => c.mk' .atom #[] i
      | "not" => mk c .not #[k0]
      | "and" => if ks.isEmpty then mk c .tt #[] else mk c .and ks
      | "or" => orOf c ks
      | "EX" => mk c .ex #[k0]
      | "AX" => axOf c k0
      | "EU" => mk c .eu #[k0, k1]
      | "AU" => mk c .au #[k0, k1]
      | "EG" => egOf c k0
      | "EF" => let (c, t) := mk c .tt #[]; mk c .eu #[t, k0]
      | "AF" => let (c, t) := mk c .tt #[]; mk c .au #[t, k0]
      | "AG" => let (c, t) := mk c .tt #[]; let (c, n) := mk c .not #[k0]; let (c, e) := mk c .eu #[t, n]; mk c .not #[e]
      | "never" => let (c, t) := mk c .tt #[]; let (c, e) := mk c .eu #[t, k0]; mk c .not #[e]
      | "implies" | "ifEver" => let (c, n) := mk c .not #[k0]; orOf c #[n, k1]
      | "stronglyImplies" =>
        let (c, t) := mk c .tt #[]
        let (c, ef) := mk c .eu #[t, k0]
        let (c, na) := mk c .not #[k0]
        let (c, imp) := orOf c #[na, k1]
        let (c, nimp) := mk c .not #[imp]
        let (c, e) := mk c .eu #[t, nimp]
        let (c, ag) := mk c .not #[e]
        mk c .and #[ef, ag]
      | "outcomes" =>
        let (c, t) := mk c .tt #[]
        let (c, efs) := ks.foldl (fun (acc : Core × Array Nat) k => let (c, e) := mk acc.1 .eu #[t, k]; (c, acc.2.push e)) (c, #[])
        let (c, any) := orOf c ks
        let (c, af) := mk c .au #[t, any]
        mk c .and (efs.push af)
      | "follows" =>
        let rest := ks.extract 1 ks.size
        let (c, t) := mk c .tt #[]
        let (c, exs) := rest.foldl (fun (acc : Core × Array Nat) k => let (c, e) := mk acc.1 .ex #[k]; (c, acc.2.push e)) (c, #[])
        let (c, any) := orOf c rest
        let (c, ax) := axOf c any
        let (c, body) := mk c .and (exs.push ax)
        let (c, na) := mk c .not #[k0]
        let (c, imp) := orOf c #[na, body]
        let (c, nimp) := mk c .not #[imp]
        let (c, e) := mk c .eu #[t, nimp]
        mk c .not #[e]
      | "leadsTo" =>
        let (c, t) := mk c .tt #[]
        let (c, ef) := mk c .eu #[t, k0]
        let (c, af) := mk c .au #[t, k1]
        let (c, na) := mk c .not #[k0]
        let (c, imp) := orOf c #[na, af]
        let (c, nimp) := mk c .not #[imp]
        let (c, e) := mk c .eu #[t, nimp]
        let (c, ag) := mk c .not #[e]
        mk c .and #[ef, ag]
      | "precedes" =>
        let (c, na) := mk c .not #[k0]
        let (c, e) := mk c .eu #[na, k1]
        mk c .not #[e]
      | "EW" => let (c, u) := mk c .eu #[k0, k1]; let (c, g) := egOf c k0; orOf c #[u, g]
      | "AW" =>
        let (c, nb) := mk c .not #[k1]
        let (c, na) := mk c .not #[k0]
        let (c, both) := mk c .and #[na, nb]
        let (c, e) := mk c .eu #[nb, both]
        mk c .not #[e]
      | o => if o.startsWith "knowsThat:" then c.mk' .knows #[k0] i else match canOp? o with
        | some ("X", _) => c.mk' .canX #[k0] i
        | some ("U", _) => c.mk' .canU #[k0, k1] i
        | some ("G", _) => c.mk' .canG #[k0] i
        | _ => ffOf c
    c := c'
    ids := ids.push r
    root := r
  return (c, root)

/-- A packed bitset over the model's nodes. -/
abbrev Bits := ByteArray

def bitsNew (n : Nat) (v : Bool) : Bits := Id.run do
  let nb := (n + 7) / 8
  let mut b := ByteArray.mk (Array.replicate nb (if v then 255 else 0))
  -- the bits past n stay clear, so complement and equality are exact
  if v && n % 8 != 0 then b := b.set! (nb - 1) ((1 <<< (n % 8).toUInt8) - 1)
  return b

@[inline] def bitGet (b : Bits) (i : Nat) : Bool := ((b.get! (i / 8)) >>> (i % 8).toUInt8) &&& 1 == 1
@[inline] def bitSet (b : Bits) (i : Nat) : Bits := b.set! (i / 8) (b.get! (i / 8) ||| (1 <<< (i % 8).toUInt8))

def bitsOf (a : Array Bool) : Bits := Id.run do
  let mut b := bitsNew a.size false
  for i in [0:a.size] do
    if a[i]! then b := bitSet b i
  return b

def bitsTo (b : Bits) (n : Nat) : Array Bool := (Array.range n).map (bitGet b ·)

def bitsNot (b : Bits) (n : Nat) : Bits := Id.run do
  let mut r := b
  for i in [0:r.size] do r := r.set! i (~~~ (r.get! i))
  if n % 8 != 0 && r.size > 0 then r := r.set! (r.size - 1) (r.get! (r.size - 1) &&& ((1 <<< (n % 8).toUInt8) - 1))
  return r

def bitsZip (a b : Bits) (f : UInt8 → UInt8 → UInt8) : Bits := Id.run do
  let mut r := a
  for i in [0:r.size] do r := r.set! i (f (r.get! i) (b.get! i))
  return r

/-- The model's steps as offset and target arrays, both ways. -/
structure Csr where
  off : Array Nat
  tgt : Array Nat

def Csr.ofSucc (succ : Array (Array Nat)) : Csr := Id.run do
  let mut off : Array Nat := #[0]
  let mut tgt : Array Nat := #[]
  for ss in succ do
    for j in ss do tgt := tgt.push j
    off := off.push tgt.size
  return { off, tgt }

def Csr.preds (succ : Array (Array Nat)) : Csr := Id.run do
  let n := succ.size
  let mut cnt : Array Nat := Array.replicate (n + 1) 0
  for ss in succ do
    for j in ss do cnt := cnt.modify (j + 1) (· + 1)
  for i in [0:n] do cnt := cnt.set! (i + 1) (cnt[i+1]! + cnt[i]!)
  let off := cnt
  let mut fill := cnt
  let mut tgt : Array Nat := Array.replicate (off[n]!) 0
  for i in [0:n] do
    for j in succ[i]! do
      tgt := tgt.set! (fill[j]!) i
      fill := fill.modify j (· + 1)
  return { off, tgt }

/-- The Büchi set weak fairness of message `msg` gives (selfhost.logic.fairness): the nodes where
`msg` is not possible next, or was just taken. A weakly fair path visits it infinitely often. -/
def fairSet (m : Model) (msg : String) : Array Bool :=
  m.mapI fun i => (m.nodes[i]!).message == some msg ||
    !((m.succ[i]?.getD #[]).any fun j => (m.nodes[j]!).message == some msg)

/-- The strongly connected components among `nodes` (those `inS` admits), each with whether it has
an edge inside (a stutter self-loop counts): one iterative Tarjan pass, linear in the subgraph. -/
def sccsIn (m : Model) (nodes : Array Nat) (inS : Nat → Bool) : Array (Array Nat × Bool) := Id.run do
  let n := m.size
  let unset := n
  let mut index : Array Nat := Array.replicate n unset
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut out : Array (Array Nat × Bool) := #[]
  let mut counter := 0
  for root in nodes do
    if !inS root || index[root]! != unset then continue
    index := index.set! root counter
    low := low.set! root counter
    counter := counter + 1
    stack := stack.push root
    onStack := onStack.set! root true
    let mut call : Array (Nat × Nat) := #[(root, 0)]
    while !call.isEmpty do
      let (v, k) := call.back!
      let ss := m.succ[v]?.getD #[]
      if k < ss.size then
        call := call.set! (call.size - 1) (v, k + 1)
        let w := ss[k]!
        if inS w then
          if index[w]! == unset then
            index := index.set! w counter
            low := low.set! w counter
            counter := counter + 1
            stack := stack.push w
            onStack := onStack.set! w true
            call := call.push (w, 0)
          else if onStack[w]! then
            low := low.set! v (min low[v]! index[w]!)
      else
        call := call.pop
        if let some (u, _) := call.back? then
          low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]! then
          let mut members : Array Nat := #[]
          let mut more := true
          while more do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            members := members.push w
            if w == v then more := false
          out := out.push (members, members.size > 1 || (m.succ[v]?.getD #[]).contains v)
  return out

/-- The nodes from which some path stays in `g` forever and is fair (selfhost.logic.fairness): it
visits each Büchi set of `buchi` infinitely often (weak fairness), and for each pair (possible,
taken) of `streett` it is possible only finitely often or taken infinitely often (strong fairness).
A component with an edge inside that meets every Büchi set is fair when, for every pair, it has no
possible node or has a taken node; otherwise the possible nodes of the failing pairs are removed and
what is left is split again (Emerson and Lei), so each pair removes nodes at most once per round;
one backward walk inside `g` then reaches the fair components. -/
partial def fairCores (m : Model) (g : Array Bool) (buchi : List (Array Bool)) (streett : List (Array Bool × Array Bool) := []) :
    Array (Array Nat) := Id.run do
  let n := m.size
  let inA (a : Array Bool) (i : Nat) := a[i]?.getD false
  let mut cores : Array (Array Nat) := #[]
  let mut alive : Array Bool := g
  let mut work : Array (Array Nat) := #[(Array.range n).filter (inA g ·)]
  while !work.isEmpty do
    let part := work.back!
    work := work.pop
    let inPart : Std.HashSet Nat := part.foldl (·.insert ·) {}
    for (c, cyclic) in sccsIn m part (fun i => inPart.contains i && inA alive i) do
      if !cyclic || !buchi.all (fun b => c.any (inA b ·)) then continue
      let failing := streett.filter fun (e, t) => c.any (inA e ·) && !c.any (inA t ·)
      if failing.isEmpty then
        cores := cores.push c
      else
        let drop := fun (w : Nat) => failing.any (fun (e, _) => inA e w)
        for w in c do if drop w then alive := alive.set! w false
        let rest := c.filter (!drop ·)
        if !rest.isEmpty then work := work.push rest
  return cores

/-- The nodes from which a fair path stays in `g` (selfhost.logic.fairness): one backward walk
inside `g` from the fair components fairCores finds. -/
def fairFrom (m : Model) (g : Array Bool) (buchi : List (Array Bool)) (streett : List (Array Bool × Array Bool) := []) :
    Array Bool := Id.run do
  let n := m.size
  let inA (a : Array Bool) (i : Nat) := a[i]?.getD false
  let mut good : Array Bool := Array.replicate n false
  for c in fairCores m g buchi streett do
    for w in c do good := good.set! w true
  -- backward inside g from the fair components
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  for v in [0:n] do
    for w in m.succ[v]?.getD #[] do preds := preds.modify w (·.push v)
  let mut back : Array Nat := (Array.range n).filter (good[·]!)
  while !back.isEmpty do
    let j := back.back!
    back := back.pop
    for p in preds[j]! do
      if !good[p]! && inA g p then
        good := good.set! p true
        back := back.push p
  return good

/-- Strong fairness of `msg` as a pair: the nodes where it is possible next, the nodes it just reached. -/
def fairPair (m : Model) (msg : String) : Array Bool × Array Bool :=
  (m.mapI fun i => (m.succ[i]?.getD #[]).any fun j => (m.nodes[j]!).message == some msg,
   m.mapI fun i => (m.nodes[i]!).message == some msg)

/-- Satisfaction sets under weak fairness (`sets`, Büchi) and strong fairness (`pairs`, Streett)
(selfhost.logic.fairness), by the reference
evaluator's recursion: EX and EU need a fair continuation at the state reached, EG is fairFrom,
the universal forms are their duals. Every message must be one the model takes. -/
partial def satFair (m : Model) (sets : List (Array Bool)) (f : Formula) (pairs : List (Array Bool × Array Bool) := []) : Array Bool :=
  let fair := fairFrom m (m.all true) sets pairs
  let andA (a b : Array Bool) := (a.zip b).map fun (x, y) => x && y
  let notA (a : Array Bool) := a.map (!·)
  let rec go : Formula → Array Bool
    | .not g => notA (go g)
    | .and gs => gs.foldl (fun acc g => andA acc (go g)) (m.all true)
    | .or gs => gs.foldl (fun acc g => (acc.zip (go g)).map fun (x, y) => x || y) (m.all false)
    | .implies a b => go (.or [.not a, b])
    | .stronglyImplies a b => go (.and [.ef a, .ag (.implies a b)])
    | .ifEver a b => go (.implies a b)
    | .outcomes gs => go (.and (gs.map .ef ++ [.af (.or gs)]))
    | g@(.follows ..) | g@(.leadsTo ..) | g@(.precedes ..) | g@(.word ..) => go g.expand
    | .never g => go (.ag (.not g))
    | .ex g => let s := andA (go g) fair; m.mapI (m.existsSucc s)
    | .ax g => go (.not (.ex (.not g)))
    | .ef g => go (.eu .tt g)
    | .af g => go (.au .tt g)
    | .eg g => fairFrom m (go g) sets pairs
    | .ag g => notA (go (.ef (.not g)))
    | .eu a b =>
      let sa := go a; let sb := andA (go b) fair
      m.lfp fun z => m.mapI fun i => get sb i || (get sa i && m.existsSucc z i)
    | .au a b => go (.not (.or [.eu (.not b) (.and [.not a, .not b]), .eg (.not b)]))
    | .ew a b => go (.or [.eu a b, .eg a])
    | .aw a b => go (.not (.eu (.not b) (.and [.not a, .not b])))
    | g => satTree m g
  go f

/-- Evaluate a formula once over the shared DAG: each distinct subformula once, EX in one pass over
the steps, EU and AU in one backward worklist pass each, every truth set freed once all
its readers are done, and at most `b.maxTruthBytes` held at once. -/
def satE (m : Model) (f : Formula) (b : Bounds := bounds) : Except String (Array Bool) := do
  -- weak fairness (selfhost.logic.fairness): only the whole formula, over messages the model takes
  if let .fairly strong ms g := f then
    if g.subformulas.any (fun | .fairly .. => true | _ => false) then
      throw "fairly is an assumption about the whole check: write it once, around the whole formula"
    if g.subformulas.any (fun | .canNext .. | .canUntil .. | .canAlways .. | .knowsThat .. => true | _ => false) then
      throw "fairly is decided over CTL alone: a (can ...) or knowsThat inside it is not checked under fairness"
    if let some x := ms.find? (fun x => !m.nodes.any (·.message == some x)) then
      throw s!"fairly names {x}, which no step of this model takes"
    return if strong then satFair m [] g (ms.map m.fairPair) else satFair m (ms.map m.fairSet) g
  if f.subformulas.any (fun | .fairly .. => true | _ => false) then
    throw "fairly is an assumption about the whole check: write it once, around the whole formula"
  let n := m.size
  let d := Dag.ofFormula f
  let (c, root) := Core.ofDag d
  let nb := (n + 7) / 8
  let fwd := Csr.ofSucc m.succ
  let bwd := Csr.preds m.succ
  -- each step's source and the steps into each node, only when a coalition operator needs whose
  -- move a step is (selfhost.logic.atl)
  let hasCan := c.ops.any (fun o => o == .canX || o == .canU || o == .canG)
  if c.ops.any (· == .knows) && (m.parties.size != m.succ.size || (m.parties.zip m.succ).any (fun (o, s) => o.size != s.size)) then
    throw "this model does not say who sees each step, so knowsThat cannot be checked over it"
  if hasCan && (m.owners.size != m.succ.size || (m.owners.zip m.succ).any (fun (o, s) => o.size != s.size)) then
    throw "this model does not say whose move each step is, so (can ...) cannot be checked over it"
  let edgeOwners : Array (List String) := if hasCan then m.owners.flatMap id else #[]
  let edgeSrc : Array Nat := if hasCan then (Array.range n).flatMap (fun v => Array.replicate (fwd.off[v+1]! - fwd.off[v]!) v) else #[]
  let into : Csr := if hasCan then Id.run do
      let mut cnt : Array Nat := Array.replicate (n + 1) 0
      for e in [0:fwd.tgt.size] do cnt := cnt.modify (fwd.tgt[e]! + 1) (· + 1)
      for v in [0:n] do cnt := cnt.set! (v + 1) (cnt[v+1]! + cnt[v]!)
      let mut fill := cnt
      let mut tgt : Array Nat := Array.replicate fwd.tgt.size 0
      for e in [0:fwd.tgt.size] do
        let j := fwd.tgt[e]!
        tgt := tgt.set! (fill[j]!) e
        fill := fill.modify j (· + 1)
      return { off := cnt, tgt }
    else { off := #[], tgt := #[] }
  let rolesOf := fun (i : Nat) => match canOp? (d.ops[c.atom[i]!]!) with | some (_, rs) => rs | none => []
  -- readers left for each core node; the root is read by the caller
  let mut readers : Array Nat := Array.replicate c.ops.size 0
  for ks in c.kids do
    for k in ks do readers := readers.modify k (· + 1)
  readers := readers.modify root (· + 1)
  let mut sets : Array Bits := Array.replicate c.ops.size ByteArray.empty
  let mut live := 0
  for i in [0:c.ops.size] do
    let ks := c.kids[i]!
    let get := fun (k : Nat) => sets[k]!
    let r : Bits := match c.ops[i]! with
      | .tt => bitsNew n true
      | .atom => bitsOf (satTree m ((d.atoms[c.atom[i]!]!).getD .ff))
      | .not => bitsNot (get ks[0]!) n
      | .and => ks.foldl (fun acc k => bitsZip acc (get k) (· &&& ·)) (bitsNew n true)
      | .ex => Id.run do
        let s := get ks[0]!
        let mut r := bitsNew n false
        for v in [0:n] do
          let mut hit := false
          for e in [fwd.off[v]!:fwd.off[v+1]!] do
            if !hit && bitGet s (fwd.tgt[e]!) then hit := true
          if hit then r := bitSet r v
        return r
      | .eu => Id.run do
        -- backward from the b-nodes through a-nodes
        let sa := get ks[0]!
        let mut r := get ks[1]!
        let mut work : Array Nat := (Array.range n).filter (bitGet r ·)
        while !work.isEmpty do
          let j := work.back!
          work := work.pop
          for e in [bwd.off[j]!:bwd.off[j+1]!] do
            let p := bwd.tgt[e]!
            if !bitGet r p && bitGet sa p then
              r := bitSet r p
              work := work.push p
        return r
      | .au => Id.run do
        -- a node joins once every successor has (each step counted), when a holds there
        let sa := get ks[0]!
        let mut r := get ks[1]!
        let mut left : Array Nat := (Array.range n).map fun v => fwd.off[v+1]! - fwd.off[v]!
        let mut work : Array Nat := (Array.range n).filter (bitGet r ·)
        while !work.isEmpty do
          let j := work.back!
          work := work.pop
          for e in [bwd.off[j]!:bwd.off[j+1]!] do
            let p := bwd.tgt[e]!
            if !bitGet r p then
              left := left.modify p (· - 1)
              if left[p]! == 0 && bitGet sa p then
                r := bitSet r p
                work := work.push p
        return r
      | .knows => bitsOf (m.knowsSet ((d.ops[c.atom[i]!]!).drop 10).toString (bitsTo (get ks[0]!) n))
      | .canX => Id.run do
        -- one pass over the steps: the controllable predecessor (selfhost.logic.atl)
        let rs := rolesOf i
        let s := get ks[0]!
        let mut r := bitsNew n false
        for v in [0:n] do
          let mut advOk := true
          let mut hasAdv := false
          let mut coalHit := false
          for e in [fwd.off[v]!:fwd.off[v+1]!] do
            let o := edgeOwners[e]!
            let inS := bitGet s (fwd.tgt[e]!)
            if Model.advStep rs o then
              if Model.waitStep rs o then hasAdv := true
              if !inS then advOk := false
            if Model.coalStep rs o && inS then coalHit := true
          -- where another role has a step the coalition may wait (hasAdv); otherwise it must move
          if advOk && (hasAdv || coalHit) then r := bitSet r v
        return r
      | .canU => Id.run do
        -- the least fixpoint backward from b, as AU: a node joins when a holds there, every step
        -- another role can take has joined (counted), and another role has a step (the coalition
        -- waits) or a coalition step has joined
        let rs := rolesOf i
        let sa := get ks[0]!
        let mut r := get ks[1]!
        let mut advLeft : Array Nat := Array.replicate n 0
        let mut hasAdv : Array Bool := Array.replicate n false
        for e in [0:edgeOwners.size] do
          if Model.advStep rs (edgeOwners[e]!) then
            advLeft := advLeft.modify (edgeSrc[e]!) (· + 1)
            if Model.waitStep rs (edgeOwners[e]!) then hasAdv := hasAdv.set! (edgeSrc[e]!) true
        let mut coalHit : Array Bool := Array.replicate n false
        let mut work : Array Nat := (Array.range n).filter (bitGet r ·)
        while !work.isEmpty do
          let j := work.back!
          work := work.pop
          for q in [into.off[j]!:into.off[j+1]!] do
            let e := into.tgt[q]!
            let p := edgeSrc[e]!
            if !bitGet r p then
              let o := edgeOwners[e]!
              if Model.advStep rs o then advLeft := advLeft.modify p (· - 1)
              if Model.coalStep rs o then coalHit := coalHit.set! p true
              if bitGet sa p && advLeft[p]! == 0 && (hasAdv[p]! || coalHit[p]!) then
                r := bitSet r p
                work := work.push p
        return r
      | .canG => Id.run do
        -- the greatest fixpoint as the complement of what the others can force: a node is lost
        -- when f fails there, a step another role can take is lost, or only the coalition can move
        -- there and every one of its steps is lost (selfhost.logic.atl)
        let rs := rolesOf i
        let sa := get ks[0]!
        let mut lost := bitsNot sa n
        let mut coalLeft : Array Nat := Array.replicate n 0
        for e in [0:edgeOwners.size] do
          if Model.coalStep rs (edgeOwners[e]!) then coalLeft := coalLeft.modify (edgeSrc[e]!) (· + 1)
        -- a node where another role has a step is lost only through such a step
        for e in [0:edgeOwners.size] do
          if Model.waitStep rs (edgeOwners[e]!) then coalLeft := coalLeft.set! (edgeSrc[e]!) (n + edgeOwners.size + 1)
        let mut work : Array Nat := (Array.range n).filter (bitGet lost ·)
        while !work.isEmpty do
          let j := work.back!
          work := work.pop
          for q in [into.off[j]!:into.off[j+1]!] do
            let e := into.tgt[q]!
            let p := edgeSrc[e]!
            if !bitGet lost p then
              let o := edgeOwners[e]!
              let mut join := Model.advStep rs o
              if Model.coalStep rs o then
                coalLeft := coalLeft.modify p (· - 1)
                if coalLeft[p]! == 0 then join := true
              if join then
                lost := bitSet lost p
                work := work.push p
        return bitsNot lost n
    live := live + nb
    if live > b.maxTruthBytes then
      throw s!"the check would hold more than {b.maxTruthBytes} bytes of truth sets at once ({c.ops.size} distinct subformulas over {n} nodes); nothing was proved{b.hint "truth"}"
    sets := sets.set! i r
    for k in ks do
      readers := readers.modify k (· - 1)
      if readers[k]! == 0 then
        sets := sets.set! k ByteArray.empty
        live := live - nb
  return bitsTo (sets[root]!) n

/-- Satisfaction sets: the shared evaluation (satE). Past the truth-set bound it gives no node;
check_ctl calls satE and says the check stopped. -/
def sat (m : Model) (f : Formula) (b : Bounds := bounds) : Array Bool :=
  match satE m f b with
  | .ok a => a
  | .error _ => m.all false

/-- Shortest path from `start` through `allowed` nodes to a `goal` node. -/
def bfs (m : Model) (start : Nat) (allowed goal : Nat → Bool) : Option (List Nat) := Id.run do
  if goal start then return some [start]
  if !allowed start then return none
  let mut parent : Array (Option Nat) := Array.replicate m.size none
  let mut seen : Array Bool := (Array.replicate m.size false).set! start true
  let mut queue : Array Nat := #[start]
  let mut head := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    for j in m.succ[i]!.toList do
      if !seen[j]! then
        seen := seen.set! j true
        parent := parent.set! j (some i)
        if goal j then
          let mut path := [j]
          let mut cur := j
          for _ in [0:m.size] do
            match parent[cur]! with
            | some p => path := p :: path; cur := p
            | none => break
          return some path
        if allowed j then queue := queue.push j
  return none

/-- A lasso staying inside `region` (which must be closed under some successor). -/
def lasso (m : Model) (start : Nat) (region : Array Bool) : Option (List Nat × Nat) := Id.run do
  if !get region start then return none
  let mut path : Array Nat := #[start]
  let mut cur := start
  for _ in [0:m.size + 1] do
    match (m.succ[cur]?.getD #[]).find? (get region ·) with
    | none => return none
    | some j =>
      match path.findIdx? (· == j) with
      | some k => return some (path.toList, k)
      | none => path := path.push j; cur := j
  return none

/-- A fair lasso from `start` inside `g` (selfhost.logic.fairness): a shortest prefix through `g`
to a fair component, then a closed walk inside it through one node of each Büchi set and, for each
pair whose message is possible there, one node it reached; the path and the index its last step
returns to, as lasso gives them. -/
def fairLasso (m : Model) (start : Nat) (g : Array Bool) (buchi : List (Array Bool)) (streett : List (Array Bool × Array Bool) := []) :
    Option (List Nat × Nat) := Id.run do
  let inA (a : Array Bool) (i : Nat) := a[i]?.getD false
  let cores := fairCores m g buchi streett
  let mut coreOf : Std.HashMap Nat Nat := {}
  for k in [0:cores.size] do
    for w in cores[k]! do coreOf := coreOf.insert w k
  let some pre := m.bfs start (inA g) (coreOf.contains ·) | return none
  let c := pre.getLastD start
  let comp := cores[coreOf.getD c 0]!
  let inComp : Std.HashSet Nat := comp.foldl (·.insert ·) {}
  let required : List Nat := buchi.filterMap (fun b => comp.find? (inA b ·)) ++
    streett.filterMap (fun (e, t) => if comp.any (inA e ·) then comp.find? (inA t ·) else none)
  -- the walk: c through each required node and back to c, at least one step
  let mut walk : Array Nat := #[c]
  let mut cur := c
  for r in required do
    if r != cur then
      let some seg := m.bfs cur (inComp.contains ·) (· == r) | return none
      walk := walk ++ (seg.drop 1).toArray
      cur := r
  let back : List Nat ← if cur != c then
      match m.bfs cur (inComp.contains ·) (· == c) with
      | some seg => pure (seg.drop 1)
      | none => return none
    else
      match (m.succ[c]?.getD #[]).find? (inComp.contains ·) with
      | none => return none
      | some s => if s == c then pure [c] else
          match m.bfs s (inComp.contains ·) (· == c) with
          | some seg => pure (s :: seg.drop 1)
          | none => return none
  -- the cycle without its closing c: the path ends where its last step returns to c
  let cycle := walk.toList ++ back.dropLast
  return some (pre.dropLast ++ cycle, pre.length - 1)

/-- Node i's steps with their senders. -/
def steps (m : Model) (i : Nat) : Array (Nat × List String) :=
  let os := m.owners[i]?.getD #[]
  (m.succ[i]?.getD #[]).zipIdx.map fun (j, q) => (j, os[q]?.getD [])

/-- The order in which nodes join the coalition's until region (b, or a with the controllable
predecessor): every step a joined node depends on leads to a node that joined earlier, so a move to
an earlier node is progress (selfhost.logic.atl). -/
def coalUntilOrder (m : Model) (rs : List String) (sa sb : Array Bool) : Array (Option Nat) := Id.run do
  let n := m.size
  let mut order : Array (Option Nat) := Array.replicate n none
  let mut k := 0
  let mut preds : Array (Array (Nat × List String)) := Array.replicate n #[]
  let mut advLeft : Array Nat := Array.replicate n 0
  let mut hasAdv : Array Bool := Array.replicate n false
  for v in [0:n] do
    for (j, o) in m.steps v do
      preds := preds.modify j (·.push (v, o))
      if advStep rs o then advLeft := advLeft.modify v (· + 1)
      if waitStep rs o then hasAdv := hasAdv.set! v true
  let mut coalHit : Array Bool := Array.replicate n false
  let mut work : Array Nat := #[]
  for v in [0:n] do
    if get sb v then order := order.set! v (some k); k := k + 1; work := work.push v
  let mut qi := 0
  while qi < work.size do
    let j := work[qi]!
    qi := qi + 1
    for (p, o) in preds[j]! do
      if (order[p]!).isNone then
        if advStep rs o then advLeft := advLeft.modify p (· - 1)
        if coalStep rs o then coalHit := coalHit.set! p true
        if get sa p && advLeft[p]! == 0 && (hasAdv[p]! || coalHit[p]!) then
          order := order.set! p (some k); k := k + 1; work := work.push p
  return order

/-- The order in which the other roles can force a node out of `keep`: a node outside it first, then
one with another role's step to an earlier node, or where only the coalition moves and all its steps
lead to earlier nodes. -/
def advForceOrder (m : Model) (rs : List String) (keep : Array Bool) : Array (Option Nat) := Id.run do
  let n := m.size
  let mut order : Array (Option Nat) := Array.replicate n none
  let mut k := 0
  let mut preds : Array (Array (Nat × List String)) := Array.replicate n #[]
  let mut coalLeft : Array Nat := Array.replicate n 0
  for v in [0:n] do
    let ss := m.steps v
    for (j, o) in ss do
      preds := preds.modify j (·.push (v, o))
      if coalStep rs o then coalLeft := coalLeft.modify v (· + 1)
    -- where another role has a step, only such a step loses the node (the coalition may wait)
    if ss.any (fun (_, o) => waitStep rs o) then coalLeft := coalLeft.set! v (ss.size + 1)
  let mut work : Array Nat := #[]
  for v in [0:n] do
    if !get keep v then order := order.set! v (some k); k := k + 1; work := work.push v
  let mut qi := 0
  while qi < work.size do
    let j := work[qi]!
    qi := qi + 1
    for (p, o) in preds[j]! do
      if (order[p]!).isNone then
        let mut join := advStep rs o
        if coalStep rs o then
          coalLeft := coalLeft.modify p (· - 1)
          if coalLeft[p]! == 0 then join := true
        if join then order := order.set! p (some k); k := k + 1; work := work.push p
  return order

/-- The coalition's moves its strategy reaches from i: at each reached node `choose` names its move
(none where it has no step or need not move); every step of the others is followed, and a node where
`stop` holds is not left. -/
def strategyFrom (m : Model) (rs : List String) (i : Nat) (stop : Nat → Bool) (choose : Nat → Option Nat) :
    List (Nat × Nat) := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert i
  let mut work : Array Nat := #[i]
  let mut out : Array (Nat × Nat) := #[]
  let mut qi := 0
  while qi < work.size do
    let v := work[qi]!
    qi := qi + 1
    if stop v then continue
    let mut nexts : Array Nat := (m.steps v).filterMap fun (j, o) => if advStep rs o then some j else none
    if let some w := choose v then
      out := out.push (v, w)
      nexts := nexts.push w
    for j in nexts do
      if !seen.contains j then seen := seen.insert j; work := work.push j
  return out.toList

/-- The run the others can force from i: at each node the move `pick` names, until `stop` holds or a
node repeats (the run then loops back to it). -/
def forcedRun (m : Model) (i : Nat) (stop : Nat → Bool) (pick : Nat → Option Nat) : List Nat × Option Nat := Id.run do
  let mut path : Array Nat := #[i]
  let mut cur := i
  for _ in [0:m.size + 1] do
    if stop cur then return (path.toList, none)
    match pick cur with
    | none => return (path.toList, none)
    | some j =>
      match path.findIdx? (· == j) with
      | some k => return (path.toList, some k)
      | none => path := path.push j; cur := j
  return (path.toList, none)

end Model

/-! ## Evidence -/

structure Evidence where
  kind : String
  path : List Nat := []
  loopStart : Option Nat := none
  note : String := ""
  /-- for (can ...) proved: the coalition's move (node, next node) at each state it controls that its
  strategy reaches (selfhost.logic.atl) -/
  strategy : List (Nat × Nat) := []
deriving Inhabited

/-- A path followed by the evidence from its last state: the second path continues the first. -/
def extend (e : Evidence) (more : Option Evidence) : Evidence :=
  match more with
  | some e2 =>
    -- a one-state continuation that loops is the end state staying where it is: keep that it stays
    -- a continuation's note (why it fails at the end state) is kept when the path has none
    let e := if e.note.isEmpty then { e with note := e2.note } else e
    if e2.path.length ≤ 1 then (match e2.loopStart with | some _ => { e with loopStart := some (e.path.length - 1) } | none => e) else
    { e with path := e.path ++ e2.path.drop 1,
             loopStart := e2.loopStart.map (· + e.path.length - 1) }
  | none => e

open Model in
/-- `holds = true`: explain why `f` holds at node `i`; `false`: why it fails. -/
partial def evidence (m : Model) (i : Nat) (holds : Bool) (f : Formula) (bd : Bounds := bounds)
    (fair : Option (List (Array Bool) × List (Array Bool × Array Bool)) := none) : Option Evidence :=
  -- under fairness (selfhost.logic.fairness) every path drawn is fair: it ends where a fair path
  -- goes on, and a loop is a fair lasso
  let sat := fun g => match fair with
    | some (bs, ps) => Model.satFair m bs g ps
    | none => Model.sat m g bd
  let fairAll : Array Bool := match fair with
    | some (bs, ps) => Model.fairFrom m (m.all true) bs ps
    | none => m.all true
  -- the nodes where the goal holds, as a set: worked out once for a search, not at every node it visits
  let goalSet := fun (goal : Formula) => (sat goal).zipWith (· && ·) fairAll
  let reach := fun (goal : Formula) (kind : String) =>
    (m.bfs i (fun _ => true) (get (goalSet goal))).map fun p => { kind, path := p }
  let reachThrough := fun (a b : Formula) (kind : String) =>
    (m.bfs i (get (sat a)) (get (goalSet b))).map fun p => { kind, path := p }
  let loop := fun (region : Formula) (kind : String) =>
    let found := match fair with
      | some (bs, ps) => m.fairLasso i (sat region) bs ps
      | none => m.lasso i (sat (.eg region))
    found.map fun (p, k) => { kind, path := p, loopStart := some k }
  let step := fun (goal : Formula) (kind : String) =>
    ((m.succ[i]?.getD #[]).find? (get (goalSet goal))).map fun j => { kind, path := [i, j] }
  let ordLt := fun (ord : Array (Option Nat)) (a b : Nat) => match ord[a]?.join, ord[b]?.join with
    | some x, some y => x < y | _, _ => false
  let inOrd := fun (ord : Array (Option Nat)) (a : Nat) => (ord[a]?.join).isSome
  match holds, f with
  | _, .not g => evidence (bd := bd) (fair := fair) m i (!holds) g
  -- (can ...) (selfhost.logic.atl): proved with the coalition's strategy, disproved with the run the
  -- others can force whatever the coalition does
  | false, .knowsThat r g =>
    let s := sat g
    let cls := m.silentClasses r
    -- the state it cannot tell apart is named in the note, not drawn as a step: no step joins them
    ((List.range m.size).find? (fun j => cls[j]! == cls[i]! && !get s j)).map fun j =>
      let n := m.nodes[j]!
      let place := s!"state {n.state}" ++ (match n.message with | some x => s!" after {x}" | none => " at the start")
      { kind := "indistinguishable", path := [i]
      , note := (if i == j then s!"it fails here, so {r} cannot know it" else
          s!"{r} cannot tell the end of this path from {place}, where it fails: runs {r} takes no part in join them") ++
          s!" (knowledge without memory: {r} may know more from its earlier messages)" }
  | true, .canNext rs g =>
    let s := sat g
    some { kind := "strategy", path := [i], strategy := ((m.steps i).find? (fun (j, o) => Model.coalStep rs o && get s j)).toList.map (fun (j, _) => (i, j))
         , note := "the roles' move here; every move of the others also lands where it holds" }
  | false, .canNext rs g =>
    let s := sat g
    let bad := (m.steps i).find? (fun (j, o) => Model.advStep rs o && !get s j)
    let j? := match bad with | some (j, _) => some j | none => ((m.steps i).find? (fun (st : Nat × List String) => Model.coalStep rs st.2)).map (fun (st : Nat × List String) => st.1)
    j?.map fun j => { kind := "counter-strategy", path := [i, j], note := "a move the roles cannot prevent, or every move they have, leads where it fails" }
  | true, .canUntil rs a b =>
    let sa := sat a; let sb := sat b
    let ord := m.coalUntilOrder rs sa sb
    let choose := fun (v : Nat) => ((m.steps v).find? (fun (j, o) => Model.coalStep rs o && ordLt ord j v)).map (fun (st : Nat × List String) => st.1)
    some { kind := "strategy", path := [i], strategy := m.strategyFrom rs i (get sb) choose
         , note := "the roles' move at each state they control on the way; each brings the goal closer, whatever the others do" }
  | false, .canUntil rs a b =>
    let sa := sat a; let sb := sat b
    let ord := m.coalUntilOrder rs sa sb
    let pick := fun (v : Nat) =>
      match (m.steps v).find? (fun (j, o) => Model.advStep rs o && !inOrd ord j) with
      | some (j, _) => some j
      | none => ((m.steps v).find? (fun (j, o) => Model.coalStep rs o && !inOrd ord j)).map (fun (st : Nat × List String) => st.1)
    let (p, k) := m.forcedRun i (fun v => !get sa v) pick
    some { kind := "counter-strategy", path := p, loopStart := k
         , note := "the others' answers keep the goal out of reach: along this run, any move of the roles is no better" }
  | true, .canAlways rs g =>
    let w := sat (.canAlways rs g)
    let choose := fun (v : Nat) => ((m.steps v).find? (fun (j, o) => Model.coalStep rs o && get w j)).map (fun (st : Nat × List String) => st.1)
    some { kind := "strategy", path := [i], strategy := m.strategyFrom rs i (fun _ => false) choose
         , note := "the roles' move at each state they control; it holds at every state these moves and any of the others' reach" }
  | false, .canAlways rs g =>
    let ord := m.advForceOrder rs (sat g)
    let sg := sat g
    let pick := fun (v : Nat) =>
      match (m.steps v).find? (fun (j, o) => Model.advStep rs o && ordLt ord j v) with
      | some (j, _) => some j
      | none => ((m.steps v).find? (fun (j, o) => Model.coalStep rs o && ordLt ord j v)).map (fun (st : Nat × List String) => st.1)
    let (p, k) := m.forcedRun i (fun v => !get sg v) pick
    some { kind := "counter-strategy", path := p, loopStart := k
         , note := "the others can force this run to a state where it fails, whatever moves the roles make" }
  | true, .ef g => reach g "witness"
  | true, .ex g => step g "witness"
  | true, .eu a b => reachThrough a b "witness"
  | true, .eg g => loop g "witness"
  | true, .ew a b => if get (sat (.eu a b)) i then reachThrough a b "witness" else loop a "witness"
  | true, .stronglyImplies a _ => reach a "witness"
  | true, .or fs => (fs.find? (fun g => get (sat g) i)).bind (evidence (bd := bd) (fair := fair) m i true)
  | true, .implies a b | true, .ifEver a b => if get (sat b) i then evidence (bd := bd) (fair := fair) m i true b else evidence (bd := bd) (fair := fair) m i false a
  -- reach the state where g fails (or, for never, holds), then show why with g's own evidence
  -- from there, so a nested AG(p -> AG q) ends at the step that breaks q, not at p
  | false, .ag g => (reach (.not g) "counterexample").map fun e => extend e (evidence (bd := bd) (fair := fair) m (e.path.getLastD i) false g)
  | false, .never g => (reach g "counterexample").map fun e => extend e (evidence (bd := bd) (fair := fair) m (e.path.getLastD i) true g)
  | false, .ax g => step (.not g) "counterexample"
  | false, .af g => loop (.not g) "counterexample"
  | false, .au a b =>
    match reachThrough (.and [a, .not b]) (.and [.not a, .not b]) "counterexample" with
    | some e => some e
    | none => loop (.and [a, .not b]) "counterexample"
  | false, .aw a b => reachThrough (.and [a, .not b]) (.and [.not a, .not b]) "counterexample"
  | false, .stronglyImplies a b =>
    if !get (sat (.ef a)) i then
      some { kind := "vacuous", path := [i], note := "the antecedent is unreachable, so the claim would hold vacuously; stronglyImplies rejects that" }
    -- reach the state where a holds and b fails, then show why b fails from there (for leadsTo, the
    -- run on which b never comes), as the AG case does
    else (reach (.and [a, .not b]) "counterexample").map fun e => extend e (evidence (bd := bd) (fair := fair) m (e.path.getLastD i) false b)
  | false, .outcomes fs =>
    match fs.find? (fun g => !get (sat (.ef g)) i) with
    | some g => some { kind := "unreachable", path := [i], note := s!"the outcome {g.symbols} can never happen" }
    | none => evidence (bd := bd) (fair := fair) m i false (.af (.or fs))
  | false, .and fs => (fs.find? (fun g => !get (sat g) i)).bind (evidence (bd := bd) (fair := fair) m i false)
  | h, f@(.follows ..) | h, f@(.leadsTo ..) | h, f@(.precedes ..) | h, f@(.word ..) | h, f@(.transition ..) | h, f@(.final _) => evidence (bd := bd) (fair := fair) m i h f.expand
  | false, .implies a b | false, .ifEver a b => (evidence (bd := bd) (fair := fair) m i true a).orElse fun _ => evidence (bd := bd) (fair := fair) m i false b
  | _, _ => none

def nodeJson (m : Model) (i : Nat) : Json :=
  let n := m.nodes[i]!
  let base := [("state", Json.str n.state), ("message", match n.message with | some s => Json.str s | none => Json.null)]
  let held := (m.task.knowers.zip n.knowledge).map fun ((actor, _, _), K) =>
    (actor, Json.arr (K.map (Json.str ·.render)).toArray)
  let base := if held.isEmpty then base else base ++ [("holds", Json.mkObj held)]
  Json.mkObj (if n.claims.isEmpty then base else base ++ [("claims", Json.arr (n.claims.map Json.str).toArray)])

def evidenceJson (m : Model) (e : Evidence) : Json :=
  Json.mkObj <|
    [("kind", Json.str e.kind), ("path", Json.arr (e.path.map (nodeJson m)).toArray)] ++
    (match e.loopStart with | some k => [("loopsBackTo", toJson k)] | none => []) ++
    (if e.note.isEmpty then [] else [("note", Json.str e.note)]) ++
    (if e.strategy.isEmpty then [] else
      [("strategy", Json.arr (e.strategy.map fun (v, w) => Json.mkObj [("at", nodeJson m v), ("move", nodeJson m w)]).toArray)])

/-! ## Tool results -/

/-- `.error` is LogicInputRejected; `.ok` is a LogicVerdict body. -/
abbrev ToolOutcome := Except String Json

/-- The assumptions every CTL answer is checked under (selfhost.mcp.logic.assumptions-stated). Message
order is none of them: the protocol constrains it and the CTL checks it. -/
def Assumptions.defaults : List String := ["no message is lost", "no role crashes"]

/-- The sentence a CTL answer's reading begins with. -/
def Assumptions.sentence : String := s!"Assuming {" and ".intercalate Assumptions.defaults}: "

/-- The sentence for an entry that drops assumptions (selfhost.mcp.logic.assumptions): what it keeps,
then what it allows, as Assuming no message is lost; Server may crash: -/
def Assumptions.sentenceDropping (crashed lost : List String) (assumed : Option String := none) : String :=
  let kept := (if lost.isEmpty then ["no message is lost"] else []) ++ (if crashed.isEmpty then ["no role crashes"] else [])
  let dropped := lost.map (s!"{·} may be lost") ++ crashed.map (s!"{·} may crash")
  let k := " and ".intercalate kept
  let d := " and ".intercalate dropped
  let a := match assumed with | some r => s!"; {r}" | none => ""
  s!"Assuming {k}{if !kept.isEmpty && !dropped.isEmpty then "; " else ""}{d}{a}: "

/-- An assumption about which roles are down together (selfhost.mcp.logic.assumptions-dropped): the
formula of down atoms an always or never states, joined by not, and, or and implies; an error naming
what else it reads. -/
partial def Assumptions.downBody (f : Formula) : Except String Formula :=
  let rec plain : Formula → Bool
    | .tt | .ff | .cut "down" _ => true
    | .not g => plain g
    | .and gs | .or gs => gs.all plain
    | .implies a b => plain a && plain b
    | _ => false
  match f.unfold with
  -- several assumptions together (a list's and an entry's): each must hold
  | .and fs => do return .and (← fs.mapM downBody)
  | .ag g => if plain g then .ok g else .error "an assumption reads only down atoms, joined by not, and, or and implies"
  | .not (.ef g) => if plain g then .ok (.not g) else .error "an assumption reads only down atoms, joined by not, and, or and implies"
  | _ => .error "an assumption is an always or a never over down atoms, such as (never (and (down A) (down B)))"

/-- Whether a set of roles down satisfies an assumption's body. -/
partial def Assumptions.holdsDown (downs : List String) : Formula → Bool
  | .tt => true
  | .ff => false
  | .cut "down" r => downs.contains r
  | .not g => !holdsDown downs g
  | .and gs => gs.all (holdsDown downs)
  | .or gs => gs.any (holdsDown downs)
  | .implies a b => !holdsDown downs a || holdsDown downs b
  | _ => false

/-- The roles an assumption's body names. -/
partial def Assumptions.downRoles : Formula → List String
  | .cut "down" r => [r]
  | .not g => downRoles g
  | .and gs | .or gs => gs.flatMap downRoles
  | .implies a b => downRoles a ++ downRoles b
  | _ => []

/-- A reading without the sentence, for a report that lists many answers and states it once. -/
def Assumptions.strip (reading : String) : String :=
  if reading.startsWith Assumptions.sentence then (reading.drop Assumptions.sentence.length).toString else reading

def verdictJson (tool verdict reading : String) (extra : List (String × Json)) : Json :=
  Json.mkObj ([("tool", Json.str tool), ("verdict", Json.str verdict), ("reading", Json.str reading), ("bounds", boundsJson)] ++ extra)

def lints (f : Formula) (sentence : Option String) : List String :=
  let vacuity := if f.anyPart (fun | .ag (.implies ..) => true | _ => false) then
      ["AG(implies(a, b)) also holds when a never happens. If a is meant to be possible, use stronglyImplies(a, b), which means EF a and AG(a -> b)."]
    else []
  let topImplies := match f with
    | .implies .. => ["A plain implication is checked only at the initial state. Did you mean AG(implies(a, b))?"]
    | _ => []
  let afag := if f.anyPart (fun | .af (.ag _) => true | _ => false) then
      ["AF AG p: on every path p eventually holds forever (it stabilizes). AG AF p is different: p recurs infinitely often."]
    else []
  let agaf := if f.anyPart (fun | .ag (.af _) => true | _ => false) then
      ["AG AF p: on every path p keeps coming back (infinitely often). AF AG p is different: p eventually holds forever."]
    else []
  let efag := if f.anyPart (fun | .ef (.ag _) => true | _ => false) then
      ["EF AG p: some path reaches a point after which p holds on every continuation. If you meant that p always holds, use AG p."]
    else []
  let nextOnTerminal := if f.anyPart (fun | .ex _ | .ax _ => true | _ => false) then
      ["EX/AX at a terminal state look at the same state again, beside its other steps, because the conversation may stop there."]
    else []
  let words := match sentence with
    | some s => (s.toLower.splitOn " ").map (fun (w : String) => String.ofList (w.toList.filter Char.isAlphanum))
    | none => []
  let universalWords := ["always", "never", "every", "all", "must", "cannot", "whenever", "only"]
  let existentialWords := ["can", "may", "possible", "possibly", "some", "might", "could"]
  let m := Formula.mode f
  let quantifier :=
    if words.any (universalWords.contains ·) && m == "possibly" then
      ["The sentence sounds universal (always/never/every/must) but the formula is existential (EF/EX/EU/EG). Did you mean AG or AF?"]
    else if words.any (existentialWords.contains ·) && (m == "always" || m == "never") then
      ["The sentence sounds existential (can/may/possible) but the formula is universal. Did you mean EF?"]
    else []
  vacuity ++ topImplies ++ afag ++ agaf ++ efag ++ nextOnTerminal ++ quantifier

/-- The conditions a formula leans on (selfhost.mcp.logic.vacuity): the condition of each implies
and the second event of each precedes standing under no not or never. If one cannot happen, the
formula holds for free. stronglyImplies, leadsTo and outcomes say their own condition can happen;
follows, transition and final are generated from reachable states. -/
partial def Formula.leanConditionsRef (f : Formula) : List Formula :=
  let rec go : Formula → List Formula
    | .not _ | .never _ => []
    -- implies with a false consequent is a negation: it says its condition never happens
    | .implies _ .ff => []
    | .implies a b => a :: go b
    | .precedes _ b => [b]
    | .stronglyImplies _ b | .leadsTo _ b | .ifEver _ b => go b
    | .and fs | .or fs | .word _ fs => fs.flatMap go
    | .ex f | .ax f | .ef f | .af f | .eg f | .ag f => go f
    | .eu a b | .au a b | .ew a b | .aw a b | .canUntil _ a b => go a ++ go b
    | .canNext _ f | .canAlways _ f | .knowsThat _ f => go f
    | _ => []
  (go f).foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) []

/-- The same, entering each part shared in memory once (selfhost.session.ctl-scale): a part entered
again finds only conditions its first entry found, which the plain walk's removal of repeats drops,
so the answer is leanConditionsRef's, in a time that grows with the DAG, not the tree. -/
unsafe def Formula.leanConditionsUnsafe (f : Formula) : List Formula :=
  let rec go (st : Std.HashSet USize × Array Formula) (f : Formula) : Std.HashSet USize × Array Formula :=
    let p := ptrAddrUnsafe f
    if st.1.contains p then st else
    let st := (st.1.insert p, st.2)
    match f with
    | .not _ | .never _ => st
    | .implies _ .ff => st
    | .implies a b => go (st.1, st.2.push a) b
    | .precedes _ b => (st.1, st.2.push b)
    | .stronglyImplies _ b | .leadsTo _ b | .ifEver _ b => go st b
    | .and fs | .or fs | .word _ fs => fs.foldl go st
    | .ex f | .ax f | .ef f | .af f | .eg f | .ag f => go st f
    | .eu a b | .au a b | .ew a b | .aw a b | .canUntil _ a b => go (go st a) b
    | .canNext _ f | .canAlways _ f | .knowsThat _ f => go st f
    | _ => st
  (go ({}, #[]) f).2.toList.foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) []

@[implemented_by Formula.leanConditionsUnsafe]
def Formula.leanConditions (f : Formula) : List Formula := f.leanConditionsRef

/-- The conditions of the formula's ifEver parts: allowed never to happen, reported when they cannot. -/
partial def Formula.neverConditionsRef (f : Formula) : List Formula :=
  ((f.subformulas.filterMap fun | .ifEver a _ => some a | _ => none)).foldl
    (fun acc c => if acc.contains c then acc else acc ++ [c]) []

/-- The same, entering each part shared in memory once, in subformulas' order: a part met again holds
only ifEver parts already met, so after removing repeats the answer is neverConditionsRef's. -/
unsafe def Formula.neverConditionsUnsafe (f : Formula) : List Formula :=
  (f.foldPartsOnce #[] fun acc g => match g with | .ifEver a _ => acc.push a | _ => acc).toList.foldl
    (fun acc c => if acc.contains c then acc else acc ++ [c]) []

@[implemented_by Formula.neverConditionsUnsafe]
def Formula.neverConditions (f : Formula) : List Formula := f.neverConditionsRef

def unsupportedIn (f : Formula) : List String :=
  (f.atoms.filterMap fun | .unsupported op => some op | _ => none).eraseDups

def unobservableIn (f : Formula) : List String :=
  (f.atoms.filterMap fun
    | .predicate t => some ("predicate \"" ++ t ++ "\"")
    | .derived n => some ("derived " ++ n)
    | .field m n _ => some ("field " ++ m ++ "." ++ n ++ " (field values are not in the task model; check them with check_trace)")
    | _ => none).eraseDups

def explainFormula (cat : Catalog) (args : Json) : ToolOutcome := do
  let fj ← match (args.getObjVal? "formula").toOption with
    | some j => pure j
    | none => throw "explain_formula needs a formula"
  let f ← parseBounded fj
  let sentence := (args.getObjVal? "sentence").toOption.bind str?
  let unknown ← match (args.getObjVal? "task").toOption with
    | some tj => do let t ← resolveTask cat tj; pure (unknownAtoms t f)
    | none => pure []
  let neg := f.negate
  -- the formula written back as an s-expression, when every atom has that form
  let dag := Dag.ofFormula f
  let sx : List (String × Json) := match dag.sexprBlocker with
    | none => [("sexpr", Json.str dag.toSexpr), ("sexprPretty", Json.str dag.toSexprPretty)]
    | some k => [("sexpr", Json.null), ("sexprPretty", Json.null),
        ("sexprNote", Json.str s!"a {k} atom has no s-expression form; write this formula in the JSON form")]
  let u := f.unfold
  let ud := Dag.ofFormula u
  let unfolded := Json.mkObj [("sexpr", if ud.sexprBlocker.isNone then Json.str (ud.toSexprPretty (core := true)) else Json.null), ("notation", Json.str u.coreSymbols)]
  return verdictJson "explain_formula" "explained" f.reading <| sx ++ [("readingIndented", Json.str dag.toReadingIndented), ("unfolded", unfolded)] ++
    [ ("formula", f.toJson), ("notation", f.symbols), ("mode", Formula.mode f)
    , ("negation", Json.mkObj [("formula", neg.toJson), ("notation", neg.symbols), ("reading", neg.reading)])
    , ("typingErrors", Json.arr #[])
    , ("unknownAtoms", Json.arr (unknown.map Json.str).toArray)
    , ("unsupportedOperators", Json.arr ((unsupportedIn f).map Json.str).toArray)
    , ("unobservableAtoms", Json.arr ((unobservableIn f).map Json.str).toArray)
    , ("lints", Json.arr ((lints f sentence).map Json.str).toArray) ]

/-- What check_ctl decides, before any answer is written (selfhost.mcp.logic.bounds-honest). -/
inductive CtlOutcome where
  | unsupported (ops : List String)
  | unobservable (atoms : List String)
  | modelTooLarge
  | cut (reason : String)
  | checked (m : Model) (holds : Bool) (empty never : List Formula)

def CtlOutcome.verdict : CtlOutcome → String
  | .unsupported _ => "unsupported"
  | .unobservable _ => "unknown"
  | .modelTooLarge => "resource-limit"
  | .cut _ => "resource-limit"
  | .checked _ holds empty _ => if !holds then "disproved" else if empty.isEmpty then "proved" else "vacuous"

/-- The conditions among `cs` that no path from the start reaches; the first bound hit stops it. -/
def unreached (m : Model) (cs : List Formula) (b : Bounds) : Except String (List Formula) :=
  cs.filterMapM fun c => do
    let s ← Model.satE m (.ef c) b
    pure (if Model.get s 0 then none else some c)

/-- ctlOutcome over a model built at most once: `built` is forced only when the formula is decided, so
several formulas over one task share one model (SessionTools.ctlMany). -/
def ctlOutcomeIn (built : Thunk (Option Model)) (f : Formula) (b : Bounds) : CtlOutcome :=
  let unsupported := unsupportedIn f
  if !unsupported.isEmpty then .unsupported unsupported else
  let unobservable := unobservableIn f
  if !unobservable.isEmpty then .unobservable unobservable else
  match built.get with
  | none => .modelTooLarge
  | some m =>
    match Model.satE m f b with
    | .error e => .cut e
    | .ok sats =>
      let holds := Model.get sats 0
      match (if holds then unreached m f.leanConditions b else .ok []) with
      | .error e => .cut e
      | .ok empty =>
        let never := if holds && empty.isEmpty then ((unreached m f.neverConditions b).toOption.getD []) else []
        .checked m holds empty never

/-- check_ctl's decision: unsupported and unobservable atoms first, then the model within its node
bound, then the formula within the truth-set bound, then (when it holds) whether each condition it
leans on can happen, each step that hits a bound giving no verdict but resource-limit. -/
def ctlOutcome (t : TaskModel) (f : Formula) (b : Bounds) : CtlOutcome :=
  ctlOutcomeIn (Thunk.mk fun _ => buildModel t b) f b

/-- The most nodes a formula may have, written out as a tree, for an answer to write it as one. -/
def treeLimit : Nat := 4096

/-- check_ctl over a resolved task and parsed formula: the outcome and the answer, whose verdict is
the outcome's. -/
def checkCtlOnIn (t : TaskModel) (built : Thunk (Option Model)) (f : Formula) (b : Bounds := bounds) : Except String (CtlOutcome × Json) := do
  let unknown := unknownAtoms t f
  if !unknown.isEmpty then
    throw ("formula names atoms the task does not declare: " ++ "; ".intercalate unknown)
  -- a formula too large to write out as a tree is given as an s-expression with its shared parts
  -- labelled, never expanded (selfhost.session.ctl-scale)
  let dag := Dag.ofFormula f
  let asTree := dag.treeSize (treeLimit + 1) ≤ treeLimit
  let reading := if asTree then f.reading else s!"a formula of {dag.size} distinct subformulas, too large to read out as a tree"
  let common : List (String × Json) :=
    [("task", t.id), ("formula", if asTree then f.toJson else Json.str dag.toSexpr),
     ("notation", if asTree then f.symbols else dag.toSexprPretty), ("mode", Formula.mode f), ("terminalConvention", terminalConvention),
     ("readingIndented", if dag.size ≤ treeLimit then Json.str dag.toReadingIndented else Json.null)]
  let o := ctlOutcomeIn built f b
  let (reading, extra) : String × List (String × Json) := match o with
    | .unsupported ops => (reading,
      [("unsupportedOperators", Json.arr (ops.map Json.str).toArray),
       ("evidence", Json.mkObj [("kind", "none"), ("note", "knowledge, obligation, permission and probability modalities are not evaluated by these tools yet")])])
    | .unobservable atoms => (reading,
      [("unobservableAtoms", Json.arr (atoms.map Json.str).toArray),
       ("evidence", Json.mkObj [("kind", "none"), ("note", "the task model cannot decide these atoms; run classify_requirement to restate them over events")])])
    | .modelTooLarge => (reading,
      [("evidence", Json.mkObj [("kind", "none"), ("note", s!"the reachable model exceeds {b.maxModelNodes} nodes; nothing was proved{b.hint "model"}")])])
    | .cut e => (reading, [("evidence", Json.mkObj [("kind", "none"), ("note", e)])])
    | .checked m holds empty never =>
      -- under fairness the path drawn is itself fair (selfhost.logic.fairness)
      let evJson := if let .fairly strong ms g := f then
          let sets := if strong then ([], ms.map m.fairPair) else (ms.map m.fairSet, [])
          match evidence m 0 holds g b (fair := some sets) with
          | some e => (evidenceJson m e).setObjVal! "note" (Json.str "a fair path: on it every message the formula assumes fair is taken as often as fairness asks")
          | none => Json.mkObj [("kind", "exhaustive"), ("note", s!"decided under fairness over all {m.size} reachable nodes")]
        else match evidence m 0 holds f b with
        | some e => evidenceJson m e
        | none => Json.mkObj [("kind", "exhaustive"), ("note", s!"evaluated over all {m.size} reachable nodes")]
      -- a proof that leans on a condition that never happens says nothing (selfhost.mcp.logic.vacuity)
      let reading := if empty.isEmpty then reading else
        s!"proved only because {" and ".intercalate (empty.map fun c => "(" ++ c.reading ++ ")")} never happens: " ++ reading
      -- an ifEver condition may never happen; that is said, not counted against the proof
      let reading := if never.isEmpty then reading else
        reading ++ s!" ({" and ".intercalate (never.map fun c => "(" ++ c.reading ++ ")")} never happens)"
      (reading,
        (if empty.isEmpty then [] else [("vacuousParts", Json.arr (empty.map fun c =>
          Json.mkObj [("notation", Json.str c.symbols), ("reading", Json.str c.reading)]).toArray)]) ++
        (if never.isEmpty then [] else [("neverHappens", Json.arr (never.map fun c =>
          Json.mkObj [("notation", Json.str c.symbols), ("reading", Json.str c.reading)]).toArray)]) ++
        [ ("reachableNodes", toJson m.size)
        , ("deadlocks", Json.arr (m.deadlocks.map Json.str).toArray)
        , ("evidence", evJson) ])
  -- the one answer: its verdict is the outcome's (selfhost.mcp.logic.bounds-honest), and it says what
  -- it assumed (selfhost.mcp.logic.assumptions-stated)
  return (o, verdictJson "check_ctl" o.verdict (Assumptions.sentence ++ reading)
    (common ++ extra ++ [("assumptions", Json.arr (Assumptions.defaults.map Json.str).toArray)]))

def checkCtlOn (t : TaskModel) (f : Formula) (b : Bounds := bounds) : Except String (CtlOutcome × Json) :=
  checkCtlOnIn t (Thunk.mk fun _ => buildModel t b) f b

/-- Where a formula holds over a draft (selfhost.mcp.protocol-view.typestate-properties): each node
of the checker's model, by the draft state it is a node of, with whether the formula holds there.
Node 0 is the first state, so its truth is the verdict. -/
def truthByNode (task formula : Json) (b : Bounds := bounds) : Except String (Array (String × Bool)) := do
  let t ← resolveTask {} task b
  let f ← parseShared formula b
  let some m := buildModel t b | throw "the model is larger than its bounds"
  let s ← Model.satE m f b
  return m.nodes.mapIdx fun i n => (n.state, s[i]?.getD false)

/-- The same for several formulas over one draft, its model built once: each node's draft state, and
per formula its truth at each node or why it was not decided. -/
def truthByNodeMany (task : Json) (formulas : List Json) (b : Bounds := bounds) :
    Except String (Array String × List (Except String (Array Bool))) := do
  let t ← resolveTask {} task b
  let some m := buildModel t b | throw "the model is larger than its bounds"
  return (m.nodes.map (·.state), formulas.map fun fj => do Model.satE m (← parseShared fj b) b)

/-- check_ctl's answer for several formulas over one task, its model built once (when first needed). -/
def checkCtlMany (cat : Catalog) (task : Json) (formulas : List Json) (b : Bounds := bounds) : Except String (List (Except String Json)) := do
  let t ← resolveTask cat task b
  let built : Thunk (Option Model) := Thunk.mk fun _ => buildModel t b
  return formulas.map fun fj => do
    let f ← parseShared fj b
    return (← checkCtlOnIn t built f b).2

def checkCtl (cat : Catalog) (args : Json) (b : Bounds := bounds) : ToolOutcome := do
  let tj ← match (args.getObjVal? "task").toOption with
    | some j => pure j
    | none => throw "check_ctl needs a task (canonical id or inline draft)"
  let fj ← match (args.getObjVal? "formula").toOption with
    | some j => pure j
    | none => throw "check_ctl needs a formula"
  let t ← resolveTask cat tj b
  let f ← parseShared fj b
  return (← checkCtlOn t f b).2

/-- A generated model's verdict (check_protocol, check_reassembly): resource-limit when its
exploration was cut, check_ctl's otherwise (selfhost.mcp.logic.bounds-honest). -/
def generatedVerdict (truncated : Bool) (o : CtlOutcome) : String :=
  if truncated then "resource-limit" else o.verdict

/-- One marked secret's verdict: kept or leaked only when check_ctl decided AG not knows over an
uncut model, resource-limit otherwise. -/
def secretVerdict (truncated : Bool) (o : Except String CtlOutcome) : String :=
  if truncated then "resource-limit" else
  match o with
  | .ok o => if o.verdict == "proved" then "kept" else if o.verdict == "disproved" then "leaked" else "resource-limit"
  | .error _ => "resource-limit"

/-- check_protocol's verdict without a formula: disproved when a secret leaked, proved only when
every secret was kept, resource-limit otherwise. -/
def secretsVerdict (vs : List String) : String :=
  if vs.contains "leaked" then "disproved" else if vs.all (· == "kept") then "proved" else "resource-limit"

/-! ## Traces -/

structure Event where
  id : String
  prevIds : List String
  causeIds : List String
  task : String
  src : String
  dst : String
  message : String
  /-- Optional timestamp (ms); when present, no prev/cause edge may run backwards in time. -/
  timeAt : Option Nat := none
deriving Repr, Inhabited

def parseEvent (j : Json) : Except String Event := do
  let g := fun (k : String) => match (j.getObjVal? k).toOption.bind str? with
    | some v => checkString ("event." ++ k) v
    | none => .error s!"each event needs a string {k}"
  let ids := fun (k : String) => match (j.getObjVal? k).toOption with
    | some a => strings a ("event." ++ k) bounds.maxEvents
    | none => .ok []
  return { id := ← g "id", prevIds := ← ids "prevIds", causeIds := ← ids "causeIds"
         , task := ← g "task", src := ← g "src", dst := ← g "dst", message := ← g "message"
         , timeAt := (j.getObjVal? "timeAt").toOption.bind (·.getNat?.toOption) }

def mermaidName (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

def mermaidLabel (s : String) : String :=
  String.ofList (s.toList.filter fun c => c != ';' && c != '#' && c != '"' && c != '\n' && c != '`')

def checkTrace (cat : Catalog) (args : Json) : ToolOutcome := do
  let events ← match (args.getObjVal? "events").toOption with
    | some (.arr items) =>
      if items.size > bounds.maxEvents then throw s!"trace has {items.size} events; the bound is {bounds.maxEvents}"
      items.toList.mapM parseEvent
    | _ => throw "check_trace needs an events array"
  let drafts ← match (args.getObjVal? "drafts").toOption with
    | some (.arr items) => items.toList.mapM parseDraft
    | some _ => throw "drafts is an array of draft tasks"
    | none => pure []
  let ev := events.toArray
  let n := ev.size
  let index := fun (id : String) => ev.findIdx? (·.id == id)
  let mut issues : List String := []
  -- identifiers
  for i in [0:n] do
    if (ev.toList.take i).any (·.id == ev[i]!.id) then issues := issues ++ [s!"duplicate id {ev[i]!.id}"]
  -- references
  let mut edges : List (Nat × Nat × String) := []
  for i in [0:n] do
    let e := ev[i]!
    for (kind, refs) in [("prev", e.prevIds), ("cause", e.causeIds)] do
      for r in refs do
        match index r with
        | none => issues := issues ++ [s!"{e.id}: {kind} id {r} does not exist"]
        | some j =>
          edges := edges ++ [(j, i, kind)]
          if j >= i then issues := issues ++ [s!"{e.id}: {kind} {r} does not precede it in the trace"]
          match ev[j]!.timeAt, e.timeAt with
          | some before, some after =>
            if before > after then issues := issues ++ [s!"{e.id}: {kind} {r} has a later timeAt ({before} > {after})"]
          | _, _ => pure ()
  -- cycles (Kahn)
  let mut indeg := Array.replicate n 0
  for (_, b, _) in edges do indeg := indeg.modify b (· + 1)
  let mut ready := (List.range n).filter (indeg[·]! == 0)
  let mut done := 0
  for _ in [0:n + 1] do
    match ready with
    | [] => break
    | i :: rest =>
      ready := rest
      done := done + 1
      for (a, b, _) in edges do
        if a == i then
          indeg := indeg.modify b (· - 1)
          if indeg[b]! == 0 then ready := ready ++ [b]
  let acyclic := done == n
  if !acyclic then issues := issues ++ ["the prev/cause references form a cycle"]
  -- message schemas and task acceptance
  let taskFor : String → Option TaskModel := fun id =>
    match drafts.find? (·.id == id) with
    | some d => some d
    | none => (cat.tasks.find? (·.id == id)).map ofRequirement
  for e in events do
    match cat.messages.find? (·.name == e.message) with
    | some s =>
      if s.src != e.src || s.dst != e.dst then
        issues := issues ++ [s!"{e.id}: {e.message} is declared {s.src} -> {s.dst}, not {e.src} -> {e.dst}"]
    | none =>
      match taskFor e.task with
      | some t =>
        match t.transitions.find? (·.message == e.message) with
        | some tr =>
          if (tr.sender.isSome && tr.sender != some e.src) || (tr.receiver.isSome && tr.receiver != some e.dst) then
            issues := issues ++ [s!"{e.id}: {e.message} is declared {tr.sender.getD "?"} -> {tr.receiver.getD "?"}, not {e.src} -> {e.dst}"]
        | none => pure ()
      | none => pure ()
  let taskIds := (events.map (·.task)).eraseDups
  let mut acceptance : Array Json := #[]
  for tid in taskIds do
    match taskFor tid with
    | none =>
      issues := issues ++ [s!"unknown task {tid}; pass an inline draft in drafts"]
      acceptance := acceptance.push (Json.mkObj [("task", tid), ("accepted", false), ("reason", "unknown task")])
    | some t =>
      let mut cur : List String := [t.initial]
      let mut rejected : Option Json := none
      for e in events.filter (·.task == tid) do
        if rejected.isNone then
          let next := ((t.transitions.filter fun tr => cur.contains tr.src && tr.message == e.message).map (·.dst)).eraseDups
          if next.isEmpty then
            let expected := ((t.transitions.filter fun tr => cur.contains tr.src).map (·.message)).eraseDups
            rejected := some (Json.mkObj [("event", e.id), ("message", e.message),
              ("expected", Json.arr (expected.map Json.str).toArray)])
          else cur := next
      let complete := cur.any (t.terminals.contains ·)
      acceptance := acceptance.push <| Json.mkObj <|
        [("task", Json.str tid), ("accepted", rejected.isNone), ("reachedTerminal", complete),
         ("states", Json.arr (cur.map Json.str).toArray)] ++
        (match rejected with | some r => [("firstRejected", r)] | none => [])
      if let some r := rejected then
        issues := issues ++ [s!"task {tid}: event {(r.getObjValD "event").getStr?.toOption.getD "?"} is not accepted by the task's transitions"]
  -- happens-before and concurrency
  let mut concurrent : Array Json := #[]
  let mut concurrentCount := 0
  if acyclic then
    let mut anc : Array (Array Bool) := Array.replicate n (Array.replicate n false)
    for i in [0:n] do
      let mut row := Array.replicate n false
      for (a, b, _) in edges do
        if b == i && a < i then
          row := row.set! a true
          row := (row.zip anc[a]!).map fun (x, y) => x || y
      anc := anc.set! i row
    for i in [0:n] do
      for j in [i+1:n] do
        if !anc[j]![i]! && !anc[i]![j]! then
          concurrentCount := concurrentCount + 1
          if concurrent.size < bounds.maxConcurrentPairs then
            concurrent := concurrent.push (Json.arr #[ev[i]!.id, ev[j]!.id])
  -- diagrams
  let participants := (events.flatMap fun e => [e.src, e.dst]).eraseDups
  let seqLines := ["sequenceDiagram"] ++
    participants.map (fun p => "    participant " ++ mermaidName p) ++
    events.map (fun e => "    " ++ mermaidName e.src ++ "->>" ++ mermaidName e.dst ++ ": " ++ mermaidLabel (e.id ++ " " ++ e.message))
  let causalLines := ["flowchart TD"] ++
    (List.range n).map (fun i => "    e" ++ toString i ++ "[\"" ++ mermaidLabel (ev[i]!.id ++ ": " ++ ev[i]!.message) ++ "\"]") ++
    edges.map (fun (a, b, kind) => "    e" ++ toString a ++ (if kind == "prev" then " --> " else " -.-> ") ++ "e" ++ toString b)
  let verdict := if issues.isEmpty then "admissible" else "inadmissible"
  return verdictJson "check_trace" verdict
    (s!"{n} events over {taskIds.length} task(s); {concurrentCount} concurrent pair(s)")
    [ ("issues", Json.arr (issues.map Json.str).toArray)
    , ("acceptance", Json.arr acceptance)
    , ("concurrent", Json.arr concurrent), ("concurrentCount", toJson concurrentCount)
    , ("sequenceDiagram", "\n".intercalate seqLines)
    , ("causalGraph", "\n".intercalate causalLines) ]

/-! ## Observability -/

def stopWords : List String :=
  ["the", "a", "an", "is", "are", "be", "of", "to", "in", "on", "and", "or", "that", "it", "its",
   "always", "never", "every", "all", "must", "should", "has", "have", "with", "by", "for", "not", "no"]

def camel (w : String) : String :=
  match w.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => ""

def proposedEventName (text : String) : String :=
  let words := (text.splitOn " ").map (fun w => String.ofList (w.toList.filter Char.isAlphanum))
  let significant := (words.filter fun w => !w.isEmpty && !stopWords.contains w.toLower).take 3
  (String.join (significant.map (camel ·.toLower))) ++ "Observed"

def tokens (text : String) : List String :=
  ((text.splitOn " ").map fun w => String.ofList (w.toList.filter fun c => c.isAlphanum || c == '_')).filter (!·.isEmpty)

/-- The declared names a predicate text mentions. -/
def mentionedNames (cat : Catalog) (task : Option TaskModel) (text : String) : List String :=
  let names := match task with
    | some t => t.messages ++ t.states
    | none => cat.messages.map (fun (m : MessageSchema) => m.name)
  (tokens text).filter (names.contains ·) |>.eraseDups

/-- The class of a predicate text: derived when it mentions declared names, implementation-only
otherwise, never observable (selfhost.mcp.logic.bounds-honest). -/
def textClass (cat : Catalog) (task : Option TaskModel) (text : String) : String :=
  if (mentionedNames cat task text).isEmpty then "implementation-only" else "derived"

def classifyText (cat : Catalog) (task : Option TaskModel) (text : String) : Json :=
  let mentioned := mentionedNames cat task text
  if !mentioned.isEmpty then
    Json.mkObj [("atom", text), ("class", textClass cat task text),
      ("reason", "the text refers to declared events or states, but a predicate over them is computed, not observed"),
      ("needs", "a reducer declaration over " ++ ", ".intercalate mentioned ++ " (state it in Requirements.lean as a derived predicate), then use {\"derived\": name}")]
  else
    let ev := proposedEventName text
    Json.mkObj [("atom", text), ("class", textClass cat task text),
      ("reason", "no declared message or state reveals this; no event trace can test it"),
      ("advice", "move it to Implementation.lean as an internal invariant, or restate it over an event that exposes it"),
      ("proposedEvent", Json.mkObj [("message", ev), ("from", "the actor that owns this state"), ("to", "an observer that can check it"),
        ("fields", Json.arr #["subject", "holds", "observed_at"])]),
      ("restated", (Formula.ag (.implies (.after ev) (.field ev "holds" "true"))).toJson)]

/-- The class classify_requirement gives an atom. -/
def atomClass (cat : Catalog) (task : Option TaskModel) : Formula → String
  | .atState s => if task.map (·.states.contains s) |>.getD true then "observable" else "unknown name"
  | .after m => if task.map (·.messages.contains m) |>.getD true then "observable" else "unknown name"
  | .derived _ => "derived"
  | .predicate t => textClass cat task t
  | .claimed c => if task.map (·.transitions.any (·.claim == some c)) |>.getD true then "observable" else "unknown name"
  | .knows a _ => if task.map (·.knowers.any (·.1 == a)) |>.getD false then "observable" else "derived"
  | .unsupported _ => "derived"
  | _ => "observable"

def classifyAtomBody (cat : Catalog) (task : Option TaskModel) : Formula → Json
  | .atState s =>
    let ok := task.map (·.states.contains s) |>.getD true
    Json.mkObj [("atom", "at " ++ s), ("class", if ok then "observable" else "unknown name"),
      ("reason", if ok then "a task state reached by delivered messages" else "the task does not declare this state")]
  | .after m =>
    let ok := task.map (·.messages.contains m) |>.getD true
    Json.mkObj [("atom", "on " ++ m), ("class", if ok then "observable" else "unknown name"),
      ("reason", if ok then "a delivered message" else "the task does not send this message")]
  | .terminal => Json.mkObj [("atom", "stop"), ("class", "observable"), ("reason", "a state where the conversation may stop")]
  | .field m n _ => Json.mkObj [("atom", m ++ "." ++ n), ("class", "observable"), ("reason", "a field of a delivered message")]
  | .derived n => Json.mkObj [("atom", "derived " ++ n), ("class", "derived"),
      ("needs", "a declared reducer, policy or knowledge rule named " ++ n ++ " in Requirements.lean")]
  | .predicate t => classifyText cat task t
  | .claimed c =>
    let ok := task.map (·.transitions.any (·.claim == some c)) |>.getD true
    Json.mkObj [("atom", "claimed " ++ c), ("class", if ok then "observable" else "unknown name"),
      ("reason", if ok then "a claim made by a transition on the path" else "no transition of the task makes this claim")]
  | .secret .. => Json.mkObj [("atom", "secret"), ("class", "observable"), ("reason", "a secret field (named _secr) on the message just delivered")]
  | .link w => Json.mkObj [("atom", w), ("class", "observable"), ("reason", "the deployment's machines and interface kinds, seen on the link the message just delivered travelled on")]
  | .identified w => Json.mkObj [("atom", "identified " ++ w), ("class", "observable"), ("reason", "the TLS the roles demand, seen at the handshake of the connection the message just delivered travelled on")]
  | .whereAtom c => Json.mkObj [("atom", "where " ++ c), ("class", "observable"), ("reason", "a where conjunct the message just delivered keeps, in the protocol it was sent under")]
  | .knows a v =>
    let declared := task.map (·.knowers.any (·.1 == a)) |>.getD false
    Json.mkObj [("atom", a ++ " derives " ++ v.render), ("class", if declared then "observable" else "derived"),
      ("reason", if declared then "computed from the terms delivered to " ++ a ++ " on the path, by the declared derivation rules"
        else "needs terms on the task's transitions and " ++ a ++ "'s initial knowledge in the draft's knowledge field")]
  | .unsupported op =>
    let kind := if ["K", "B", "believes", "C", "common"].contains op then "knowledge over indistinguishable histories"
      else if ["Pr", "probability"].contains op then "a probability over declared branch weights"
      else "an obligation or permission over a declared normative code"
    let tool := if ["K", "B", "believes", "C", "common"].contains op then "; for what a role knows to be true, use knowsThat; for what an actor can derive, use the derives atom or the derives tool" else ""
    Json.mkObj [("atom", op), ("class", "derived"), ("needs", kind ++ tool)]
  | f => Json.mkObj [("atom", f.reading), ("class", "observable")]

/-- An atom's classification, its class always atomClass's. -/
def classifyAtom (cat : Catalog) (task : Option TaskModel) (f : Formula) : Json :=
  (classifyAtomBody cat task f).setObjVal! "class" (Json.str (atomClass cat task f))

def classifyRequirement (cat : Catalog) (args : Json) : ToolOutcome := do
  let task ← match (args.getObjVal? "task").toOption with
    | some tj => some <$> resolveTask cat tj
    | none => pure none
  let items ← match (args.getObjVal? "formula").toOption, (args.getObjVal? "predicates").toOption with
    | some fj, _ => do
      let f ← parseBounded fj
      pure ((f.atoms.eraseDups).map (classifyAtom cat task))
    | none, some pj => do
      let texts ← strings pj "predicates" bounds.maxPredicates
      pure (texts.map (classifyText cat task))
    | none, none => throw "classify_requirement needs a formula or a predicates array"
  let classes := items.map fun j => (j.getObjValD "class").getStr?.toOption.getD ""
  let summary :=
    if classes.all (· == "observable") then "every atom is observable; check_ctl or check_trace can decide it"
    else if classes.any (· == "implementation-only") then "some atoms are implementation-only; restate them over proposed events before the requirements gate"
    else "some atoms are derived; declare their reducers before the requirements gate"
  return verdictJson "classify_requirement" "classified" summary [("atoms", Json.arr items.toArray)]

/-! ## knows (decision logic-knows)

What an actor can derive from the messages it has seen by an event. Terms are symbolic
(`LeanFM.Session.Knowledge.Msg`); the decision is `Knowledge.synth` over the pieces the actor
holds, proved sound by `Knowledge.knows_sound`. Every held piece carries the event that first gave
it, so an answer says not only that a value leaked but where. -/

section Knows
open LeanFM.Session.Knowledge

structure KEvent where
  id : String
  prevIds : List String
  causeIds : List String
  src : String
  dst : String
  term : Msg

def parseKEvent (j : Json) : Except String KEvent := do
  let g := fun (k : String) => match (j.getObjVal? k).toOption.bind str? with
    | some v => checkString ("event." ++ k) v
    | none => .error s!"each event needs a string {k}"
  let ids := fun (k : String) => match (j.getObjVal? k).toOption with
    | some a => strings a ("event." ++ k) bounds.maxEvents
    | none => .ok []
  let term ← match (j.getObjVal? "term").toOption with
    | some t => boundedTerm t
    | none => throw "each event needs a term"
  return { id := ← g "id", prevIds := ← ids "prevIds", causeIds := ← ids "causeIds",
           src := ← g "src", dst := ← g "dst", term }

/-- A piece the actor holds, the event that first gave it, and how it was obtained. -/
structure Held where
  term : Msg
  source : String
  how : String

def Held.json (h : Held) : Json :=
  Json.mkObj [("term", Json.str h.term.render), ("from", Json.str h.source), ("how", Json.str h.how)]

/-- The parts one held piece gives up, with how. -/
def partsWhy (S : List Msg) (h : Held) : List Held :=
  match h.term with
  | .pair a b =>
    [⟨a, h.source, s!"first part of {h.term.render}"⟩, ⟨b, h.source, s!"second part of {h.term.render}"⟩]
  | .enc k b =>
    if synth S k.inverse then [⟨b, h.source, s!"opened {h.term.render} with {k.inverse.render}"⟩] else []
  | _ => []

/-- Take everything apart until a round adds nothing. Each round adds at least one subterm of a
starting term, so their total size bounds the rounds. -/
def analyseHeld (start : List Held) : List Held := Id.run do
  let mut held : List Held := []
  for h in start do
    unless held.any (·.term == h.term) do held := held ++ [h]
  let fuel := start.foldl (fun n h => n + h.term.size) 1
  for _ in [0:fuel] do
    let S := held.map (·.term)
    let mut added := false
    for h in held do
      for p in partsWhy S h do
        unless held.any (·.term == p.term) do
          held := held ++ [p]; added := true
    if !added then break
  return held

/-- Why `v` can be built from the held pieces, as a tree; `none` when it cannot. Mirrors `synth`. -/
partial def derivation (held : List Held) : Msg → Option Json
  | v =>
    match held.find? (·.term == v) with
    | some h => some (Json.mkObj [("term", Json.str v.render), ("held", Json.str h.source), ("how", Json.str h.how)])
    | none =>
      let node := fun (op : String) (subs : List (Option Json)) =>
        if subs.all Option.isSome then
          some (Json.mkObj [("term", Json.str v.render), ("built", Json.str op),
            ("from", Json.arr (subs.filterMap id).toArray)])
        else none
      match v with
      | .pair a b => node "pair" [derivation held a, derivation held b]
      | .enc k b => node "encrypt" [derivation held k, derivation held b]
      | .hash b => node "hash" [derivation held b]
      | _ => none

end Knows

def knows (args : Json) : ToolOutcome := do
  let field := fun (k : String) => (args.getObjVal? k).toOption
  let events ← match field "events" with
    | some (.arr items) =>
      if items.size > bounds.maxEvents then throw s!"trace has {items.size} events; the bound is {bounds.maxEvents}"
      items.toList.mapM parseKEvent
    | _ => throw "knows needs an events array"
  let actor ← match (field "actor").bind str? with
    | some a => checkString "actor" a
    | none => throw "knows needs a string actor"
  let atId ← match (field "at").bind str? with
    | some a => checkString "at" a
    | none => throw "knows needs the id of the event to ask at"
  let initial ← match field "initial" with
    | some (.arr items) =>
      if items.size > bounds.maxPredicates then throw s!"initial has {items.size} terms; the bound is {bounds.maxPredicates}"
      items.toList.mapM boundedTerm
    | some _ => throw "initial is an array of terms"
    | none => pure []
  let query ← match field "query" with
    | some q => some <$> boundedTerm q
    | none => pure none
  let seesAll := match field "seesAll" with | some (.bool b) => b | _ => false
  -- ids are unique, references resolve, the asked-at event exists
  let ids := events.map (·.id)
  if ids.eraseDups.length != ids.length then throw "event ids must be unique"
  for e in events do
    for r in e.prevIds ++ e.causeIds do
      unless ids.contains r do throw s!"event {e.id} refers to unknown event {r}"
  unless ids.contains atId do throw s!"no event has id {atId}"
  -- the causal past of the asked-at event: everything reachable backwards through prev and cause
  let past := Id.run do
    let mut seen : List String := [atId]
    let mut frontier : List String := [atId]
    for _ in [0:events.length + 1] do
      let next := frontier.flatMap fun i =>
        match events.find? (·.id == i) with
        | some e => (e.prevIds ++ e.causeIds).filter (fun r => !seen.contains r)
        | none => []
      if next.isEmpty then break
      seen := seen ++ next.eraseDups
      frontier := next.eraseDups
    return seen
  let visible := events.filter fun e => past.contains e.id && (seesAll || e.src == actor || e.dst == actor)
  let start := initial.map (fun t => (⟨t, "initial", "known at the start"⟩ : Held)) ++
    visible.map (fun e => (⟨e.term, e.id, s!"delivered in {e.id} ({e.src} to {e.dst})"⟩ : Held))
  let held := analyseHeld start
  let common : List (String × Json) :=
    [ ("actor", Json.str actor), ("at", Json.str atId)
    , ("causalPast", Json.arr ((events.filter (past.contains ·.id)).map (Json.str ·.id)).toArray)
    , ("visible", Json.arr (visible.map (Json.str ·.id)).toArray)
    , ("holds", Json.arr (held.map Held.json).toArray) ]
  match query with
  | none =>
    return verdictJson "derives" "derived" s!"what {actor} holds at {atId}" <| common ++
      [("evidence", Json.mkObj [("kind", "analysis"),
        ("note", s!"{held.length} pieces from {visible.length} visible events and {initial.length} initial terms, taken apart until nothing new appeared")])]
  | some v =>
    let reading := fun (yes : Bool) => s!"{actor} {if yes then "can" else "cannot"} derive {v.render} at {atId}"
    match derivation held v with
    | some tree =>
      return verdictJson "derives" "proved" (reading true) <| common ++
        [("query", Json.str v.render), ("evidence", Json.mkObj [("kind", "derivation"), ("derivation", tree)])]
    | none =>
      return verdictJson "derives" "disproved" (reading false) <| common ++
        [("query", Json.str v.render), ("evidence", Json.mkObj [("kind", "exhaustive"),
          ("note", s!"no derivation from the {held.length} pieces held once analysis reached its fixpoint")])]

/-! ## check_protocol (decision logic-protocol)

A security protocol declared as data: honest roles as scripts over message patterns, an attacker
who is the network, and one formula. The state space is generated by `LeanFM.Session.Attack` and
decided by `check_ctl`, so the answer has the same verdicts and evidence, plus the messages that
crossed the wire on the returned path. -/

section ProtocolTool
open LeanFM.Session.Knowledge LeanFM.Session.Attack

/-- A pattern: a term, `{"var": x}`, or a constructor over patterns. `pk` and `sk` take a name or a
pattern for one. -/
partial def parsePat (depth : Nat) (j : Json) : Except String Pat := do
  if depth > bounds.maxDepth then throw s!"a pattern is nested deeper than {bounds.maxDepth}"
  let sub := parsePat (depth + 1)
  match j with
  | .obj kvs =>
    match kvs.toList with
    | [("var", v)] => match str? v with
      | some x => return .var (← checkString "var" x)
      | none => throw "var takes a variable name"
    | [("pk", v)] => match str? v with
      | some n => return .lit (.pk (← checkString "pk" n))
      | none => return .pk (← sub v)
    | [("sk", v)] => match str? v with
      | some n => return .lit (.sk (← checkString "sk" n))
      | none => return .sk (← sub v)
    | [("pair", v)] => match v with
      | .arr #[a, b] => return .pair (← sub a) (← sub b)
      | _ => throw "pair takes exactly two patterns"
    | [("tuple", v)] => match v with
      | .arr items =>
        if items.size < 2 then throw "tuple takes two or more patterns"
        return Pat.tuple (← items.toList.mapM sub)
      | _ => throw "tuple takes an array of patterns"
    | [("enc", v)] =>
      let key ← match (v.getObjVal? "key").toOption with | some k => sub k | none => throw "enc needs a key"
      let body ← match (v.getObjVal? "body").toOption with | some b => sub b | none => throw "enc needs a body"
      return .enc key body
    | [("hash", v)] => return .hash (← sub v)
    | _ => return .lit (← parseTerm depth j)
  | _ => throw "a pattern is an object such as {\"var\": \"x\"} or {\"atom\": \"na\"}"

def patNodes : Pat → Nat
  | .pair a b | .enc a b => 1 + patNodes a + patNodes b
  | .hash b | .pk b | .sk b => 1 + patNodes b
  | .lit m => m.size
  | .var _ => 1

def boundedPat (j : Json) : Except String Pat := do
  let p ← parsePat 0 j
  if patNodes p > bounds.maxFormulaNodes then throw s!"a pattern has {patNodes p} nodes; the bound is {bounds.maxFormulaNodes}"
  return p

def maxRoles : Nat := 8
/-- sessions of one role; every session is a thread, and all threads together stay within `maxRoles` -/
def maxSessions : Nat := 4
def maxSteps : Nat := 32

def parseStep (role : String) (i : Nat) (j : Json) : Except String Step := do
  let here := s!"{role}, step {i + 1}"
  match j with
  | .obj kvs =>
    match kvs.toList with
    | [("choose", v)] =>
      let x ← match (v.getObjVal? "var").toOption.bind str? with
        | some x => checkString "choose.var" x
        | none => throw s!"{here}: choose needs a var"
      let values ← match (v.getObjVal? "values").toOption with
        | some (.arr items) =>
          if items.isEmpty || items.size > bounds.maxPredicates then throw s!"{here}: choose takes 1 to {bounds.maxPredicates} values"
          items.toList.mapM boundedTerm
        | _ => throw s!"{here}: choose needs an array of values"
      return .choose x values
    | [("send", v)] =>
      let to ← match (v.getObjVal? "to").toOption with | some t => boundedPat t | none => throw s!"{here}: send needs to"
      let msg ← match (v.getObjVal? "message").toOption with | some m => boundedPat m | none => throw s!"{here}: send needs a message"
      return .send to msg
    | [("recv", v)] => return .recv (← boundedPat v)
    | [("claim", v)] =>
      let name ← match (v.getObjVal? "name").toOption.bind str? with
        | some n => checkString "claim.name" n
        | none => throw s!"{here}: claim needs a name"
      let args ← match (v.getObjVal? "args").toOption with
        | some (.arr items) =>
          if items.size > bounds.maxPredicates then throw s!"{here}: too many claim arguments"
          items.toList.mapM boundedPat
        | none => pure []
        | _ => throw s!"{here}: claim args is an array of patterns"
      return .claim name args
    | [("fresh", v)] => match v with
      | .str x =>
        let x ← checkString "fresh" x
        if x.contains '#' then throw s!"{here}: a fresh variable's name may not contain #"
        return .fresh x
      | _ => throw s!"{here}: fresh takes a variable name"
    | _ => throw s!"{here}: a step is one of choose, fresh, send, recv or claim"
  | _ => throw s!"{here}: a step is an object"

/-- A send or a claim may use only variables an earlier choose, fresh or recv of the same role bound. -/
def checkBindings (r : Role) : Except String Unit := do
  let mut bound : List String := []
  for (st, i) in r.steps.zipIdx do
    match st with
    | .choose x _ | .fresh x => bound := x :: bound
    | .recv p => bound := p.vars ++ bound
    | .send to p =>
      for x in to.vars ++ p.vars do
        unless bound.contains x do throw s!"{r.name}, step {i + 1}: sends {x} before anything binds it"
    | .claim _ args =>
      for x in args.flatMap Pat.vars do
        unless bound.contains x do throw s!"{r.name}, step {i + 1}: claims with {x} before anything binds it"

def parseProtocol (args : Json) : Except String Protocol := do
  let field := fun (k : String) => (args.getObjVal? k).toOption
  let roles ← match field "roles" with
    | some (.arr items) =>
      if items.isEmpty || items.size > maxRoles then throw s!"check_protocol takes 1 to {maxRoles} roles"
      items.toList.mapM fun rj => do
        let name ← match (rj.getObjVal? "name").toOption.bind str? with
          | some n => checkString "role.name" n
          | none => throw "each role needs a name"
        let steps ← match (rj.getObjVal? "steps").toOption with
          | some (.arr ss) =>
            if ss.size > maxSteps then throw s!"{name} has {ss.size} steps; the bound is {maxSteps}"
            ss.toList.zipIdx.mapM fun (sj, i) => parseStep name i sj
          | _ => throw s!"{name} needs an array of steps"
        if name.contains '#' then throw s!"role {name}: a role's name may not contain #; later sessions are named {name}#2, ..."
        let sessions ← match (rj.getObjVal? "sessions").toOption with
          | none => pure 1
          | some j => match j.getNat? with
            | .ok n => if n < 1 || n > maxSessions then throw s!"{name}: sessions is 1 to {maxSessions}" else pure n
            | .error _ => throw s!"{name}: sessions is a whole number"
        let r : Role := { name, steps }
        checkBindings r
        return (r, sessions)
    | _ => throw "check_protocol needs an array of roles"
  let declaredNames := roles.map (·.1.name)
  if declaredNames.eraseDups.length != declaredNames.length then throw "role names must be unique"
  let freshVars := roles.flatMap (·.1.freshVars)
  if freshVars.eraseDups.length != freshVars.length then
    throw "each fresh variable is made by one step of one role, so its values in different sessions stay distinct"
  let threadCount := (roles.map (·.2)).foldl (· + ·) 0
  if threadCount > maxRoles then throw s!"the roles' sessions add up to {threadCount} threads; the bound is {maxRoles}"
  let roles := roles.flatMap fun (r, n) => r.sessions n
  let names := roles.map (·.name)
  let (attacker, attackerKnows) ← match field "attacker" with
    | some aj => do
      let n ← match (aj.getObjVal? "name").toOption.bind str? with
        | some n => checkString "attacker.name" n
        | none => throw "the attacker needs a name"
      if names.contains n then throw "the attacker is not one of the honest roles"
      let ks ← match (aj.getObjVal? "knows").toOption with
        | some (.arr items) =>
          if items.size > bounds.maxPredicates then throw s!"the attacker's initial knowledge has {items.size} terms; the bound is {bounds.maxPredicates}"
          items.toList.mapM boundedTerm
        | none => pure []
        | _ => throw "attacker.knows is an array of terms"
      pure (n, ks)
    | none => throw "check_protocol needs an attacker {name, knows}"
  let terms := fun (what : String) (j : Json) => match j with
    | .arr items =>
      if items.size > bounds.maxPredicates then .error s!"{what} has {items.size} values; the bound is {bounds.maxPredicates}"
      else items.toList.mapM boundedTerm
    | _ => .error s!"{what} is an array of terms"
  let domain ← match field "domain" with | some j => terms "domain" j | none => pure []
  let domains ← match field "domains" with
    | some (.obj kvs) => kvs.toList.mapM fun (x, j) => do return (x, ← terms s!"domains.{x}" j)
    | some _ => throw "domains maps variable names to arrays of terms"
    | none => pure []
  for (x, v) in freshValues roles do
    if LeanFM.Session.Knowledge.knows attackerKnows v then
      throw s!"fresh {x} makes {v.render}, which the attacker already knows; a fresh value is new to everyone"
  let domain := coverFresh roles domain
  let domains := domains.map fun (x, vs) => (x, coverFresh roles vs)
  let defender ← match field "defender" with
    | none => pure none
    | some dj => do
      let n ← match (dj.getObjVal? "name").toOption.bind str? with
        | some n => checkString "defender.name" n
        | none => throw "the defender needs a name"
      if declaredNames.contains n || n == attacker then throw "the defender is neither an honest role nor the attacker"
      let protects ← match (dj.getObjVal? "protects").toOption with
        | some (.arr items) =>
          if items.isEmpty then throw "defender.protects names at least one role"
          items.toList.mapM fun j => match str? j with
            | some r => if declaredNames.contains r then pure r else throw s!"the defender protects {r}, which is not a declared role"
            | none => throw "defender.protects is an array of role names"
        | _ => throw "the defender needs protects: an array of role names"
      let items := fun (k : String) => match (dj.getObjVal? k).toOption with
        | none => pure []
        | some (.arr xs) =>
          if xs.size > bounds.maxPredicates then .error s!"defender.{k} has {xs.size} entries; the bound is {bounds.maxPredicates}"
          else pure xs.toList
        | some _ => .error s!"defender.{k} is an array"
      let knows ← (← items "knows").mapM boundedTerm
      let drop ← (← items "drop").mapM boundedPat
      let rewrite ← (← items "rewrite").mapM fun rj => do
        let pat ← match (rj.getObjVal? "match").toOption with | some j => boundedPat j | none => throw "a rewrite needs match"
        let replace ← match (rj.getObjVal? "replace").toOption with | some j => boundedPat j | none => throw "a rewrite needs replace"
        for x in replace.vars do
          unless pat.vars.contains x do throw s!"a rewrite's replacement uses {x}, which its match does not bind"
        return ({ pat, replace } : Rewrite)
      pure (some ({ name := n, protects, knows, drop, rewrite } : Inline))
  return { attacker, attackerKnows, domain, domains, roles, flags := [], defender }

/-! ### Secrets (selfhost.mcp.logic.secrets)

Marking a secret is asking a question: the attacker never derives it. A secret is marked by name
(an atom or symmetric key whose name ends in `_secr`) or listed in the `secrets` argument. -/

def maxSecrets : Nat := 16

/-- A name without its session suffix: `na_secr#2` is a copy of `na_secr`. -/
def baseName (n : String) : String := (n.splitOn "#").headD n

def secretName (n : String) : Bool := (baseName n).endsWith "_secr"

/-- Every atom, key and agent name inside a term. -/
def msgNames : Msg → List String
  | .atom n | .key n | .pk n | .sk n => [n]
  | .pair a b | .enc a b => msgNames a ++ msgNames b
  | .hash b => msgNames b

/-- The atoms and symmetric keys inside a term. -/
def msgLeaves : Msg → List Msg
  | .atom n => [.atom n]
  | .key n => [.key n]
  | .pk _ | .sk _ => []
  | .pair a b | .enc a b => msgLeaves a ++ msgLeaves b
  | .hash b => msgLeaves b

/-- Is `s` the term `m` or inside it? -/
def msgHas (m s : Msg) : Bool :=
  m == s || match m with
    | .pair a b | .enc a b => msgHas a s || msgHas b s
    | .hash b => msgHas b s
    | _ => false

def patLits : Pat → List Msg
  | .lit m => [m]
  | .var _ => []
  | .pair a b | .enc a b => patLits a ++ patLits b
  | .hash b | .pk b | .sk b => patLits b

def patText : Pat → String
  | .lit m => m.render
  | .var x => x
  | .pair a b => patText a ++ ", " ++ patText b
  | .enc k b => "{" ++ patText b ++ "}" ++ patText k
  | .hash b => s!"h({patText b})"
  | .pk a => s!"pk({patText a})"
  | .sk a => s!"sk({patText a})"

/-- The key that opens a ciphertext sealed under this key pattern. -/
def openerText : Pat → String
  | .lit m => m.inverse.render
  | .pk a => s!"sk({patText a})"
  | .sk a => s!"pk({patText a})"
  | k => patText k

/-- Every term the protocol itself mentions: step literals, choices, fresh values and domains. -/
def protocolTerms (p : Protocol) : List Msg :=
  p.roles.flatMap (fun r => r.steps.flatMap fun
    | .choose _ vs => vs
    | .send to m => patLits to ++ patLits m
    | .recv m => patLits m
    | .claim _ args => args.flatMap patLits
    | .fresh _ => []) ++
  (freshValues p.roles).map (·.2) ++ p.domain ++ p.domains.flatMap (·.2)

/-- Secrets marked by name: atoms and symmetric keys whose name ends in `_secr`. -/
def namedSecrets (p : Protocol) : List Msg :=
  ((protocolTerms p).flatMap msgLeaves |>.filter fun
    | .atom n | .key n => secretName n
    | _ => false).eraseDups

/-- The secrets a pattern carries: secret terms inside it (a pattern without variables is matched as
the whole term it builds, so a marked hash is found), and variables holding secrets. -/
def patSecrets (secrets : List Msg) (secretVars : List String) (q : Pat) : List String :=
  match q.vars, q.inst [] with
  | [], some m => (secrets.filter (msgHas m ·)).map Msg.render
  | _, _ => match q with
    | .lit m => (secrets.filter (msgHas m ·)).map Msg.render
    | .var x => if secretVars.contains x then [x] else []
    | .pair a b | .enc a b => patSecrets secrets secretVars a ++ patSecrets secrets secretVars b
    | .hash b | .pk b | .sk b => patSecrets secrets secretVars b

/-- Every ciphertext inside a pattern, as (key pattern, body pattern). -/
def patSealed : Pat → List (Pat × Pat)
  | .enc k b => (k, b) :: (patSealed k ++ patSealed b)
  | .pair a b => patSealed a ++ patSealed b
  | .hash b | .pk b | .sk b => patSealed b
  | _ => []

/-- What protects each secret: the opening key of every ciphertext a role sends with a secret
inside, with the role and step that sends it. -/
def protectors (p : Protocol) (secrets : List Msg) : List Json := Id.run do
  let mut out : List Json := []
  for r in p.roles.filter (·.session == 1) do
    let secretVars := r.steps.flatMap fun
      | .choose x vs => if secretName x || vs.any (fun v => secrets.any (msgHas v ·)) then [x] else []
      | .fresh x => if secretName x then [x] else []
      | .recv pat => pat.vars.filter secretName
      | _ => []
    for (st, i) in r.steps.zipIdx do
      if let .send _ msg := st then
        for (k, b) in patSealed msg do
          let carried := (patSecrets secrets secretVars b).eraseDups
          unless carried.isEmpty do
            out := out ++ [Json.mkObj [("protector", Json.str (openerText k)),
              ("protects", toJson carried), ("sentBy", Json.str s!"{r.name}, step {i + 1}"),
              ("message", Json.str (patText msg))]]
  return out

/-- Names that look secret but are not marked: a forgotten marker is reported, never silently unchecked. -/
def secretLint (p : Protocol) (secrets : List Msg) : List String :=
  let looks := fun (n : String) =>
    let l := n.toLower
    ["passw", "secret", "token", "priv", "cred"].any fun w => (l.splitOn w).length > 1
  let listedLeaves := secrets.filterMap fun | .atom n | .key n => some n | _ => none
  let leafNames := (protocolTerms p).flatMap msgLeaves |>.filterMap fun | .atom n | .key n => some n | _ => none
  let varNames := p.roles.flatMap fun r => r.steps.flatMap fun
    | .choose x _ | .fresh x => [x]
    | .send to m => to.vars ++ m.vars
    | .recv m => m.vars
    | .claim _ args => args.flatMap Pat.vars
  ((leafNames ++ varNames).map baseName).eraseDups.filter fun n =>
    looks n && !secretName n && !listedLeaves.contains n

end ProtocolTool

/-- Ask `check_ctl` a formula over a generated protocol model. -/
def _root_.LeanFM.Session.Attack.Protocol.check (p : LeanFM.Session.Attack.Protocol)
    (m : LeanFM.Session.Attack.Model) (id : String) (formula : Json) : Json :=
  match checkCtl {} (Json.mkObj [("task", p.draft m id), ("formula", formula)]) with
  | .ok j => j
  | .error e => Json.mkObj [("verdict", "error"), ("reason", e)]

/-- check_protocol with the model's state bound as a parameter, so the cut-off answer can be tested on a
small model; the tool always uses `bounds.maxModelNodes`. -/
def checkProtocolWith (limit : Nat) (args : Json) : ToolOutcome := do
  let p ← parseProtocol args
  -- secrets: marked by name (_secr), the only mark; each is a question (selfhost.mcp.logic.secrets)
  if (args.getObjVal? "secrets").toOption.isSome then
    throw "secrets is not an argument: name each secret with _secr (passwd_secr; a hash a server accepts in place of the password as hpasswd_secr)"
  let secrets := namedSecrets p
  if secrets.length > maxSecrets then
    throw s!"the protocol marks {secrets.length} secrets; the bound is {maxSecrets}"
  let f? ← match (args.getObjVal? "formula").toOption with
    | some fj => some <$> parseBounded fj
    | none => pure none
  if f?.isNone && secrets.isEmpty then
    throw "check_protocol needs a formula or a secret (a name ending in _secr)"
  let m := p.explore limit
  let size : List (String × Json) := [("states", toJson m.states.size), ("transitions", toJson m.edges.length)]
  let draft := p.draft m "protocol"
  let wireOf := fun (r : Json) =>
    let path := match (r.getObjValD "evidence").getObjValD "path" with
      | .arr ps => ps.toList.filterMap fun s => (s.getObjValD "message").getStr?.toOption
      | _ => []
    (p.replayWire path).map LeanFM.Session.Attack.Hop.toJson
  let secretResults : List (String × Json) := secrets.map fun s =>
    let base := [("term", Json.str s.render), ("json", LeanFM.Session.Attack.termJson s),
      ("marked", Json.str "by name")]
    if m.truncated then ("resource-limit", Json.mkObj (base ++ [("verdict", Json.str "resource-limit")]))
    else
      let q := Json.mkObj [("AG", Json.mkObj [("not", Json.mkObj [("derives", Json.mkObj [("actor", Json.str p.attacker), ("term", LeanFM.Session.Attack.termJson s)])])])]
      let checked : Except String (CtlOutcome × Json) := do
        let t ← resolveTask {} draft
        let f ← parseShared q bounds
        checkCtlOn t f
      -- the secret's verdict is secretVerdict's (selfhost.mcp.logic.bounds-honest)
      let v := secretVerdict m.truncated (checked.map (·.1))
      match checked with
      | .ok (_, r) =>
        if v == "leaked" then (v, Json.mkObj (base ++ [("verdict", Json.str v), ("evidence", r.getObjValD "evidence"),
            ("wire", Json.arr (wireOf r).toArray)]))
        else (v, Json.mkObj (base ++ [("verdict", Json.str v)]))
      | .error e => (v, Json.mkObj (base ++ [("verdict", Json.str v), ("reason", Json.str e)]))
  let warnings := (secretLint p secrets).map fun n =>
    s!"{n} looks secret but is not marked: name it {n}_secr, or it is not checked"
  let extras : List (String × Json) :=
    (if secrets.isEmpty then [] else
      [("secrets", Json.arr (secretResults.map (·.2)).toArray),
       ("protectors", Json.arr (protectors p secrets).toArray)]) ++
    (if warnings.isEmpty then [] else [("warnings", toJson warnings)])
  let note := ("note", Json.str ("bounded: each session runs once, with the declared number of sessions per role; variables bind values from the declared domains; every channel is the attacker's" ++
        (match p.defender with
         | some g => s!", except {g.name}'s links to the roles it protects; {g.name} sees inside a ciphertext only with a key it holds"
         | none => "")))
  match f? with
  | none =>
    let leaked := secretResults.filter (·.1 == "leaked")
    let verdict := secretsVerdict (secretResults.map (·.1))
    let reading := s!"{(secretResults.filter (·.1 == "kept")).length} of {secrets.length} secrets kept from {p.attacker}" ++
      (if leaked.isEmpty then "" else ": " ++ ", ".intercalate (leaked.map fun (_, j) => ((j.getObjValD "term").getStr?.toOption.getD "?") ++ " leaked"))
    return Json.mkObj ([("tool", Json.str "check_protocol"), ("bounds", boundsJson), ("verdict", Json.str verdict), ("reading", Json.str reading)] ++
      size ++ extras ++ [note])
  | some f =>
  if m.truncated then
    return verdictJson "check_protocol" "resource-limit" f.reading <| size ++
      [("evidence", Json.mkObj [("kind", "none"), ("note", s!"the generated model exceeds {limit} states; nothing was proved")])] ++ extras
  let (o, r) ← checkCtlOn (← resolveTask {} draft) (← parseShared f.toJson bounds)
  let wire := wireOf r
  let keep := ["reading", "mode", "evidence", "deadlocks"]
  let body := match r with
    | .obj kvs => kvs.toList.filter (fun (k, _) => keep.contains k)
    | _ => []
  -- the verdict is generatedVerdict's (selfhost.mcp.logic.bounds-honest)
  return Json.mkObj ([("tool", Json.str "check_protocol"), ("bounds", boundsJson), ("verdict", Json.str (generatedVerdict m.truncated o))] ++ body ++ size ++
    [("wire", Json.arr wire.toArray)] ++ extras ++ [note])

def checkProtocol (args : Json) : ToolOutcome := checkProtocolWith bounds.maxModelNodes args

/-! ## check_reassembly (decision logic-reassembly)

A defender and the host behind it reassemble the same attacker-segmented stream, each with its own
overlap policy. The model is `LeanFM.Session.Reassembly`; `check_ctl` decides the formula over it. -/

def maxSignature : Nat := 4

def parsePolicy (what : String) : Option Json → Except String LeanFM.Session.Reassembly.Policy
  | none => throw s!"internal: no default for {what}"
  | some (.str "first") => pure .first
  | some (.str "last") => pure .last
  | some _ => throw s!"{what} is \"first\" (old bytes win an overlap) or \"last\" (new bytes win)"

def checkReassembly (args : Json) : ToolOutcome := do
  let field := fun (k : String) => (args.getObjVal? k).toOption
  let signature ← match field "signature" with
    | none => pure "EVIL"
    | some (.str sig) =>
      if sig.isEmpty || sig.length > maxSignature then throw s!"the signature is 1 to {maxSignature} characters"
      if sig.contains '.' then throw "the signature may not contain . (it marks a byte that is not the signature's)"
      checkString "signature" sig
    | some _ => throw "signature is a string"
  let box ← parsePolicy "box" (some ((field "box").getD (Json.str "first")))
  let host ← parsePolicy "host" (some ((field "host").getD (Json.str "last")))
  let blocking ← match field "mode" with
    | none | some (.str "blocking") => pure true
    | some (.str "passive") => pure false
    | some _ => throw "mode is \"blocking\" (an IPS resets the stream on a match) or \"passive\" (an IDS alerts)"
  let c : LeanFM.Session.Reassembly.Config := { signature, box, host, blocking }
  let fj := (field "formula").getD c.defaultFormula
  let f ← parseBounded fj
  let m := c.explore bounds.maxModelNodes
  let size : List (String × Json) := [("states", toJson m.states.size), ("transitions", toJson m.edges.length)]
  if m.truncated then
    return verdictJson "check_reassembly" "resource-limit" f.reading <| size ++
      [("evidence", Json.mkObj [("kind", "none"), ("note", s!"the model exceeds {bounds.maxModelNodes} states; nothing was proved")])]
  let (o, r) ← checkCtlOn (← resolveTask {} (c.draft m)) (← parseShared f.toJson bounds)
  let path : List String := match (r.getObjValD "evidence").getObjValD "path" with
    | .arr ps => ps.toList.filterMap fun (s : Json) => (s.getObjValD "message").getStr?.toOption
    | _ => []
  let segments := (path.filter (fun (l : String) => l.startsWith "segment" && !l.endsWith "(host)")).map fun (l : String) =>
    match (l.drop "segment @".length).toString.splitOn ": " with
    | [off, data] => Json.mkObj [("offset", Json.str off), ("data", Json.str data)]
    | _ => Json.str l
  let keep := ["reading", "mode", "evidence", "deadlocks"]
  let body := match r with
    | .obj kvs => kvs.toList.filter (fun (k, _) => keep.contains k)
    | _ => []
  return Json.mkObj ([("tool", Json.str "check_reassembly"), ("bounds", boundsJson), ("verdict", Json.str (generatedVerdict m.truncated o))] ++ body ++ size ++
    [("segments", Json.arr segments.toArray),
     ("defender", Json.mkObj [("policy", Json.str box.name), ("mode", Json.str (if blocking then "blocking" else "passive"))]),
     ("host", Json.mkObj [("policy", Json.str host.name)]),
     ("note", Json.str s!"every segmentation of a {signature.length}-byte stream: any offset and length, each byte the signature's or another, sent any number of times; '.' is a byte that is not the signature's")])

/-! ## Reference -/

/-- The rule every requirement follows (selfhost.mcp.logic.implication), stated where requirements are written. -/
def implicationRule : String :=
  "**Features with strong implication, security guarantees with weak implication.** A feature is required with (stronglyImplies a b) = (and (possibly a) (always (implies a b))), or its usual shape (leadsTo a b) = (stronglyImplies a (eventually b)): the trigger a must be able to happen, so a system that never lets a happen fails the requirement instead of passing for free. A security guarantee is required with (weaklyImplies a b) = (always (ifEver a b)): whenever a happens b holds, and a system where a can never happen passes, as it should (a door that never opens lets no one in). The difference is possibly, a claim that some future reaches a; LTL speaks of every path only and cannot say it, which is why requirements need CTL. (always (implies a b)) is neither: when a cannot happen it is reported vacuous."

def reference : String := String.intercalate "\n"
  [ "# LeanFM logic reference (MCP)"
  , ""
  , implicationRule
  , ""
  , renamedWords
  , ""
  , "Formulas, tasks and traces are JSON data. They are parsed into closed types and never executed."
  , ""
  , "## Formula grammar"
  , ""
  , "| JSON | Meaning |"
  , "|---|---|"
  , "| `true`, `false` | constants |"
  , "| `{\"at\": \"s\"}` | the task is in state s (observable) |"
  , "| `{\"on\": \"M\"}` | on delivery of M: true in the state that delivery reaches, until the next message (observable); after, the old name, is refused |"
  , "| `\"stop\"` | the conversation may stop here (observable); terminal, the old name, is refused |"
  , "| `{\"field\": {\"message\": \"M\", \"name\": \"f\", \"value\": \"v\"}}` | last message M had f = v (observable in traces; not in task models) |"
  , "| `{\"where\": \"c.amount = p.amount\"}`, `(where \"c.amount = p.amount\")` | the message just delivered keeps this where conjunct in the protocol: session_ctl decides it over a protocol's restrictions (a message written in several places keeps only what all keep); a draft's transitions name theirs in wheres |"
  , "| `{\"derived\": \"name\"}` | a declared reducer, policy or knowledge predicate |"
  , "| `{\"claimed\": \"commit(B, A)\"}` | some transition on the path made this claim (drafts with claims, and check_protocol) |"
  , "| `(crashed R)` `{\"crashed\": \"R\"}`, `(lost M)` `{\"lost\": \"M\"}` | the step just taken was R crashing (R takes no further step; the others go on, and a message to R is lost), or M being lost (an allowing (lost M) ends that conversation, stop not holding); only in an entry whose allowing drops that assumption, which adds those steps (selfhost.mcp.logic.assumptions-dropped); refused elsewhere |"
  , "| `{\"secret\": {\"from\": \"A\", \"to\": \"B\", \"field\": \"card_secr\"}}` | the step just taken carried a secret field (a path ending in _secr), from A to B and named card_secr; each key is optional and `{}` is any secret (drafts whose transitions carry secrets, and session_ctl, which reads them from the message types). Secrecy is a question a protocol test asks, not a rule: `{\"AG\": {\"not\": {\"secret\": {\"to\": \"Log\"}}}}` |"
  , "| `{\"derives\": {\"actor\": \"Ivo\", \"term\": t}}` (once named knows, now refused naming derives) | the actor can derive term t from what reached it on the path (observable when the draft declares the actor's knowledge; terms as in the derives tool). t must carry a name ending in _secr, the only way to mark a secret: derives(Ivo, nb) is refused, derives(Ivo, nb_secr) is the question |"
  , "| `{\"predicate\": \"text\"}` | free text: never observable; classify it first |"
  , "| `{\"not\": f}`, `{\"and\": [..]}`, `{\"or\": [..]}`, `{\"implies\": [a, b]}` | Boolean |"
  , "| `{\"stronglyImplies\": [a, b]}` | EF a and AG(a -> b): non-vacuous always |"
  , "| `{\"ifEver\": [a, b]}` | a -> b where a never happening is fine (an error, a fault, outside input): never vacuous; an a that cannot happen is reported as neverHappens. A request or feature takes stronglyImplies, a failure takes ifEver |"
  , "| `{\"outcomes\": [a, b, ...]}` | EF a and EF b and ... and AF (a or b or ...): the outcomes of a choice, each possible and one inevitable (not AF a or AF b, which says one particular outcome is inevitable); two or more |"
  , "| `{\"follows\": [a, b, ...]}` | AG(a -> (EX b and ... and AX (b or ...))): right after a, the next step is one of b, ..., each possible; a and one or more |"
  , "| `{\"leadsTo\": [a, b]}` | stronglyImplies(a, AF b): a can happen, and every a is eventually followed by b (never vacuous, unlike AG(a -> AF b)); the shape of a feature |"
  , "| `{\"weaklyImplies\": [a, b]}` | AG(ifEver(a, b)): whenever a happens, b; a that can never happen passes; the shape of a security guarantee |"
  , "| `{\"eventually\": f}` | AF f, the same as inevitably: on every path, at some point |"
  , "| `{\"precedes\": [a, b]}` | not (not a EU b): b never happens before a, and need not happen |"
  , "| `{\"never\": f}` | AG not f |"
  , "| `{\"possibly\": f}` `{\"inevitably\": f}` `{\"always\": f}` `{\"someAlways\": f}` `{\"allNext\": f}` `{\"someNext\": f}` | words for EF, AF, AG, EG, AX, EX: written back as written, decided as the primitive |"
  , "| `{\"allUntil\": [a, b]}` `{\"someUntil\": [a, b]}` `{\"allUnless\": [a, b]}` `{\"someUnless\": [a, b]}` | words for a AU b, a EU b, a AW b, a EW b; the notation writes them infix, a allUntil b |"
  , "| `{\"AG\": f}` `{\"AF\": f}` `{\"EG\": f}` `{\"EF\": f}` `{\"AX\": f}` `{\"EX\": f}` | CTL unary |"
  , "| `{\"AU\": [a, b]}` `{\"EU\": [a, b]}` | a until b, and b happens |"
  , "| `{\"AW\": [a, b]}` `{\"EW\": [a, b]}` | a unless b, b need not happen |"
  , "| `{\"identified\": \"receiver\"}` `{\"identified\": \"sender\"}` (`(identified receiver)`) | the message just delivered went to a receiver its sender has verified, or came from a sender its receiver has verified, by the TLS the protocol's roles demand (`Api tls`, `Api mtls`); a secret to an unverified role: `(possibly (and (secret) (not (identified receiver))))` |"
  , "| `\"onNet\"` `\"sealed\"` (`(onNet)`, `(sealed)`) | the message just delivered crossed the network between two machines (outside counting as its own), or was encrypted on every hop, by the deployment the protocol's text gives; false without one; a secret readable on the network: `(possibly (and (secret) (onNet) (not (sealed))))` |"
  , "| `\"violated\"` (bare `violated` in an s-expression) | the step just taken was marked breach in the protocol (a message written with breach before its semicolon) |"
  , "| `{\"permitted\": f}` `{\"forbidden\": f}` `{\"obliged\": f}` | over breach messages, read as the CTL they mean: permitted f is not violated EU (f and not violated), some run reaches f with no breach on the way (a possibility); forbidden f is its negation (a guarantee); obliged f is not stop AW (f or violated), f or a breach before the conversation stops (weak: a conversation that never stops is no failure) |"
  , "| `{\"knowsThat\": {\"role\": R, \"that\": f}}` | f holds at every state R cannot tell apart from this one: states joined by runs of steps R neither sends nor receives; knowledge without memory, so proved is knowledge R has, disproved may only mean R cannot be sure from what it saw since its last message; decided with one union-find pass per role; refused on a recorded run |"
  , "| `{\"can\": {\"roles\": [R, ...], \"eventually\": f}}`, with `next`, `always`, `never` or `until` ([a, b]) in place of eventually | ATL: the roles have a strategy making it hold whatever the other roles do; a step is the move of the role that sends it, a stutter step another role's; decided in one pass over the model per operator, like AU; refused on a recorded run |"
  , ""
  , "Bare F, G, X, U and W are typing errors: quantify them with A (every path) or E (some path)."
  , ""
  , "## S-expressions"
  , ""
  , "Wherever a formula is read, a JSON string beginning with ( or # is an s-expression over the same operators: `(AG (implies (on Ping) (AX (or (on Pong) (on SlowPong)))))`. `(outcomes a b ...)` and `(follows a b ...)` take two or more formulas and `(leadsTo a b)` and `(precedes a b)` two; `(knowsThat R f)` takes a role and a formula; `(can (R ...) (eventually f))` takes roles and one goal, next, eventually, until (two formulas), always or never; `(on M)`, `(at s)` and `(claimed c)` take a name; `stop`, `true` and `false` are bare; `(secret from A to B field f)` with each pair optional. A name is letters, digits and `_ . : / @ $ -`, or a double-quoted string. A part written once may be labelled `#1=` and reused as `#1#`, so a formula with shared parts is written with each part once. The reader is data only: no other # form and nothing evaluated; a label must be defined before it is used, which rules out cycles. derives, field, predicate and derived have structure the string form does not carry: write them in JSON."
  , ""
  , "To parse or format one, call explain_formula with the formula alone (no task): besides its reading it answers `formula` (the JSON tree), `sexpr` (the canonical one-line s-expression: single spaces, names quoted only where needed, a part shared by two or more parents written once with a label) and `sexprPretty` (the same, indented: every line within 72 columns where it can be: a part that fits there, closing parentheses included, stays on one line, otherwise each argument goes on its own line two spaces in). Both read back to the same formula. A formula with a derives, field, predicate or derived atom gets null for both, with `sexprNote` saying why. Every formula also gets `readingIndented`: its English as an indented outline (a part that fits in 72 columns on one line, otherwise its leading phrase ending in a colon and its parts below, lists bulleted, a shared part read once as (#n)); check_ctl and session_ctl answers carry it too."
  , ""
  , "check_ctl evaluates a formula as its DAG: each distinct subformula once, so its size bound counts distinct subformulas, and an answer writes a formula too large to write as a tree as an s-expression with its shared parts labelled."
  , "K, O, P, B and Pr are parsed and reported as unsupported inside formulas: knowledge over states is knowsThat, and the derives tool decides what an actor can derive at an event of a trace."
  , ""
  , "## derives (once named knows)"
  , ""
  , "Arguments: events (envelopes {id, prevIds, causeIds, src, dst, term}), actor, at (an event id), initial (terms the actor starts with), query (optional term), seesAll (optional: the actor sees every channel)."
  , ""
  , "Terms: `{\"atom\": n}`, `{\"key\": n}`, `{\"pk\": a}`, `{\"sk\": a}`, `{\"pair\": [x, y]}`, `{\"tuple\": [x, y, ...]}`, `{\"enc\": {\"key\": k, \"body\": b}}`, `{\"hash\": x}`."
  , ""
  , "Only events in the causal past of at count. Pairs split; a ciphertext opens with the private key for pk, the public key for sk (a signature), the key itself otherwise; nothing recovers a hash input. Without a query the verdict is derived and holds lists every piece with the event that gave it; with one, proved carries the derivation and disproved an exhaustive note."
  , ""
  , "## check_protocol"
  , ""
  , "Arguments: roles ([{name, steps, sessions?}]; sessions 1 to 4, default 1, every session a thread named name, name#2, ...; at most 8 threads in all), attacker ({name, knows: [terms]}), domain ([terms] for received variables), domains ({var: [terms]}), formula. A name ending in _secr is the only way to mark a secret: each is the question never derives(attacker, secret), answered kept, leaked or resource-limit, with the keys that protect it and warnings for names that look secret but are unmarked; with secrets the formula is optional. A hash hides its input, so a hash a server accepts in place of the password is its own secret, named so (hpasswd_secr)."
  , ""
  , "Steps: `{\"choose\": {\"var\": x, \"values\": [terms]}}`, `{\"send\": {\"to\": p, \"message\": p}}`, `{\"recv\": p}`, `{\"claim\": {\"name\": n, \"args\": [p]}}`, `{\"fresh\": x}` (binds x to a value new in this session: x in the first, x#2 in the second; no two roles make the same fresh variable, and the attacker may not already know it). A domain that holds a fresh value also holds its copies in other sessions. Patterns are terms with `{\"var\": x}` anywhere; `pk` and `sk` take a name or a pattern."
  , ""
  , "Every channel is the attacker's: honest sends go to the attacker, honest receives accept any matching message the attacker can build. An optional defender ({name, protects, knows, drop, rewrite: [{match, replace}]}) stands between the attacker and the roles it protects: it drops a message when a drop pattern matches any part it can see, opening ciphertexts only with keys it can build from its knows, rewrites a whole message that matches a rewrite (the replacement uses only variables its match binds), and otherwise forwards it; the link from the defender to a protected role is not the attacker's. The formula may use claimed and derives atoms. Bounded: each session runs once, with as many sessions as declared; variables bind values from the domains; a model over 4096 states answers resource-limit."
  , ""
  , "## check_reassembly"
  , ""
  , "Arguments, all optional: signature (1 to 4 characters, default EVIL), box and host (first or last: which bytes win an overlap; defaults first and last), mode (blocking or passive), formula."
  , ""
  , "The attacker sends any segments of the stream, any number of times; each byte is the signature's or another, shown as . in the answer. The claims alerted(sig) and delivered(sig) mark the defender's copy and the host's copy first holding the signature. The search covers every segmentation; the answer lists the segments of an evasion."
  , ""
  , "## check_signal"
  , ""
  , "Arguments: claim (an s-expression), and samples ([{t: seconds, label?, field: number, ...}] in time order), log (event lines with ts in nanoseconds, label and payload numbers), or serverLog (a log server_logs lists, read on the server, with fromLine and lineCount or lastLines; devices is logs/devices.log, for a project's own devices). A log over the 64 KiB a client may send is checked by serverLog. from: a time in seconds to start the claim at."
  , ""
  , "Claims over measured values on one recorded run, in linear time. Words: (above f c), (below f c), (on M), not, and, or, implies, (within d p), (throughout d p), always, never, possibly and inevitably (the same over one run). A field's value is its latest reading. A claim starts once every field it reads has a reading; a claim whose branches would start at different samples is refused (a branch gives the same answer inside a claim as alone), unless from (seconds) says where to start. The margin says how far the claim is from failing, in the readings' units: positive is room left, negative is how far it failed. Example: (always (implies (below food 20) (within 600 (on Dispense))))."
  , ""
  , "## Requirement modes"
  , ""
  , "always = AG p; never = AG not p; eventually = AF p; possibly = EF p."
  , "AG(implies(a, b)) is vacuous when a is unreachable; prefer stronglyImplies(a, b)."
  , ""
  , "## Tasks"
  , ""
  , "A task is a canonical id string, or a draft: `{\"id\", \"states\": [..], \"initial\", \"terminals\": [..], \"transitions\": [{\"src\", \"dst\", \"message\", \"from\"?, \"to\"?, \"term\"?}], \"knowledge\"?: {actor: {\"initial\": [terms], \"seesAll\": bool}}}`."
  , ""
  , "With knowledge declared, a state of the model is a task state together with what each declared actor holds; a transition's term reaches its from and to actors and every actor that sees all channels."
  , ""
  , "## Terminal convention"
  , ""
  , terminalConvention
  , ""
  , "## Verdicts"
  , ""
  , "- proved: holds on every reachable node; existential claims carry a witness path."
  , "- disproved: fails; universal claims carry a counterexample path (a lasso with loopsBackTo for AF and EG)."
  , "- unknown: a derived, predicate or field atom cannot be decided from the task model."
  , "- unsupported: a modality outside the implemented logic."
  , "- resource-limit: the model exceeded the node bound; nothing was proved."
  , "- Malformed or oversized input is rejected with a reason (isError)."
  , ""
  , "## Traces"
  , ""
  , "check_trace takes `{\"events\": [{\"id\", \"prevIds\", \"causeIds\", \"task\", \"src\", \"dst\", \"message\"}], \"drafts\"?: [task]}`."
  , "prevIds orders events within an actor or task; causeIds names the events that caused it (for example the HTTP request a response answers)."
  , "References must point to earlier events. Events unordered by the transitive closure of both are concurrent."
  , ""
  , "## Observability"
  , ""
  , "observable: decided by the event trace. derived: computed from it by a declared reducer. implementation-only: no event reveals it."
  , "classify_requirement proposes an event for each implementation-only atom so it can be restated and tested."
  , ""
  , "## Example"
  , ""
  , "```json"
  , "{\"task\": \"mcp_logic_consult\", \"formula\": {\"AG\": {\"implies\": [{\"on\": \"LogicConsultRequested\"}, {\"AF\": \"stop\"}]}}}"
  , "```" ]

/-! ## Dispatch -/

def run (cat : Catalog) (name : String) (args : Json) : Option ToolOutcome :=
  -- a log the server read itself (serverLog: logWindow beside it) is bounded by its window, not by
  -- the bound on what a client sends
  let sent := match args with
    | .obj kvs => if kvs.contains "logWindow" then Json.obj ((kvs.erase "log").erase "logWindow") else args
    | j => j
  let cap := LeanFM.CallLimits.get args "argumentBytes"
  if sent.compress.length > cap then
    some (.error (s!"arguments exceed {cap} bytes; name a log with serverLog instead of sending it, or " ++
      LeanFM.CallLimits.raise "argumentBytes" cap))
  else match name with
    | "explain_formula" => some (explainFormula cat args)
    | "check_ctl" => some (checkCtl cat args (boundsOf args))
    | "check_trace" => some (checkTrace cat args)
    | "classify_requirement" => some (classifyRequirement cat args)
    -- derives, and knows, its earlier name, still answered (selfhost.logic.knows-that)
    | "derives" | "knows" => some (knows args)
    | "check_protocol" => some (checkProtocol args)
    | "check_reassembly" => some (checkReassembly args)
    | "check_signal" => some (LeanFM.Signal.check args)
    | _ => none

end LeanFM.Logic
