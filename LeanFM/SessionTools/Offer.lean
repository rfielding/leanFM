import LeanFM.SessionTools
import LeanFM.Ears

/-! What a protocol already says may follow a label no requirement names, offered as an EARS
requirement to accept or correct (clause selfhost.requirements.handled): the labels of the steps out
of the states a step with that label reaches, whether one of those states may stop, and the first of
WHEN `L` is sent THE SYSTEM SHALL send `A` or `B` next, or the same without next, that the protocol
proves, read back by kiro_check's reading so the CTL shown is the one the sentence means. The labels
of one protocol are answered together: one state graph and one batch of formulas for all of them. -/

namespace LeanFM.SessionTools

open Lean
open LeanFM.Session

/-- What may follow `l` in a state graph: the labels of the next steps, and whether it may stop there. -/
def followsIn (sg : StateGraph) (l : String) : List String × Bool :=
  let targets := (sg.edges.filter (·.2.2.label == l)).map (·.2.1) |>.eraseDups
  ((sg.edges.filter fun (src, _, _) => targets.contains src).map (·.2.2.label) |>.eraseDups,
   targets.any sg.terminals.contains)

/-- What may follow each of `ls` in protocol `p`, its state graph built once. -/
def followsAll (p : Protocol) (ls : List String) : List (String × (List String × Bool)) :=
  match p.global.stateGraph with
  | .ok sg => ls.map fun l => (l, followsIn sg l)
  | .error _ => ls.map fun l => (l, ([], false))

/-- What follows a label, in words: The protocol lets A or B follow it, or may stop. -/
def followsText : List String × Bool → String
  | (next, mayStop) =>
    let words := match next.reverse with
      | [] => "" | [x] => x | x :: rest => s!"{", ".intercalate rest.reverse} or {x}"
    if next.isEmpty then (if mayStop then "The protocol may stop after it." else "")
    else s!"The protocol lets {words} follow it{if mayStop then ", or may stop" else ""}."

/-- The verdict session_ctl gives each formula over `p`, decided in one batch (ctlMany: the model
built once, not once per formula). Not inlined, so the batch is not copied into its lookups. -/
@[noinline] def verdictsOver (p : Protocol) (fs : List String) : List (String × String) :=
  fs.zip ((ctlMany (Json.mkObj [("lean", Json.str p.lean), ("protocolName", Json.str p.name)]) fs).map fun
    | .ok a => (a.getObjValAs? String "verdict").toOption.getD "unknown"
    | .error _ => "not checked")

/-- Each of `ls` with what may follow it and the EARS offered for it with the formula it reads back
to, when the protocol proves it: none where the protocol may stop right after the label, where
nothing follows, or where no offer is proved. Of WHEN `L` is sent THE SYSTEM SHALL send `A` or `B`
next and the same without next, the first proved is offered; every candidate of every label is
decided in one batch. -/
def offersOf (p : Protocol) (ls : List String) : List (String × (List String × Bool) × Option (String × String)) :=
  -- every label the protocol has, its included protocols' too, so the reading drops none
  let labels := p.global.labels.eraseDups
  let follows := followsAll p ls
  let candidates : List (String × List (String × String)) := follows.map fun (l, (next, mayStop)) =>
    if next.isEmpty || mayStop then (l, []) else
    let alts := " or ".intercalate (next.map fun m => s!"`{m}`")
    (l, [s!"WHEN `{l}` is sent THE SYSTEM SHALL send {alts} next", s!"WHEN `{l}` is sent THE SYSTEM SHALL send {alts}"].filterMap fun sentence =>
      let tr := LeanFM.Ears.translate labels { id := "offer", text := sentence }
      -- the sentence must read back to exactly these responses, or the CTL shown would mean less than it says
      let same := tr.trigger == l && tr.responses.length == next.length && next.all tr.responses.contains
      if same then tr.formula.map (sentence, ·) else none)
  let verdicts := verdictsOver p (candidates.flatMap fun (_, cs) => cs.map (·.2)).eraseDups
  follows.map fun (l, f) => (l, f, ((candidates.lookup l).getD []).find? fun (_, φ) => verdicts.lookup φ == some "proved")

end LeanFM.SessionTools
