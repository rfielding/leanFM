import LeanFM.SessionTools
import LeanFM.Ears

/-! What a protocol already says may follow a label no requirement names, offered as an EARS
requirement to accept or correct (clause selfhost.requirements.handled): the labels of the steps out
of the states a step with that label reaches, whether one of those states may stop, and the first of
WHEN `L` is sent THE SYSTEM SHALL send `A` or `B` next, or the same without next, that the protocol
proves, read back by kiro_check's reading so the CTL shown is the one the sentence means. -/

namespace LeanFM.SessionTools

open Lean
open LeanFM.Session

/-- What may follow `l` in protocol `p`: the labels of the next steps, and whether it may stop there. -/
def followsOf (p : Protocol) (l : String) : List String × Bool :=
  match p.global.stateGraph with
  | .ok sg =>
    let targets := (sg.edges.filter (·.2.2.label == l)).map (·.2.1) |>.eraseDups
    ((sg.edges.filter fun (src, _, _) => targets.contains src).map (·.2.2.label) |>.eraseDups,
     targets.any sg.terminals.contains)
  | .error _ => ([], false)

/-- The EARS offered for `l` and the formula it reads back to, when the protocol proves it; none
where the protocol may stop right after `l`, where nothing follows, or where no offer is proved. -/
def offerOf (p : Protocol) (l : String) : Option (String × String) :=
  -- every label the protocol has, its included protocols' too, so the reading drops none
  let labels := p.global.labels.eraseDups
  let (next, mayStop) := followsOf p l
  if next.isEmpty || mayStop then none else
  let alts := " or ".intercalate (next.map fun m => s!"`{m}`")
  let decide (f : String) : String :=
    match ctl (Json.mkObj [("lean", Json.str p.lean), ("protocolName", Json.str p.name), ("formula", Json.str f)]) with
    | .ok a => (a.getObjValAs? String "verdict").toOption.getD "unknown"
    | .error _ => "not checked"
  [s!"WHEN `{l}` is sent THE SYSTEM SHALL send {alts} next", s!"WHEN `{l}` is sent THE SYSTEM SHALL send {alts}"].findSome? fun sentence =>
    let tr := LeanFM.Ears.translate labels { id := "offer", text := sentence }
    -- the sentence must read back to exactly these responses, or the CTL shown would mean less than it says
    let same := tr.trigger == l && tr.responses.length == next.length && next.all tr.responses.contains
    match tr.formula with
    | some f => if same && decide f == "proved" then some (sentence, f) else none
    | none => none

/-- What follows `l`, in words: The protocol lets A or B follow it, or may stop. -/
def followsWords (p : Protocol) (l : String) : String :=
  let (next, mayStop) := followsOf p l
  let words := match next.reverse with
    | [] => "" | [x] => x | x :: rest => s!"{", ".intercalate rest.reverse} or {x}"
  if next.isEmpty then (if mayStop then "The protocol may stop after it." else "")
  else s!"The protocol lets {words} follow it{if mayStop then ", or may stop" else ""}."

end LeanFM.SessionTools
