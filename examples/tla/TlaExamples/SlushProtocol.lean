import TlaExamples.Model

/-! Transliterated from specifications/SlushProtocol of github.com/tlaplus/Examples (MIT licence):
Slush.tla (its PlusCal translation) with three hosts, HostMapping {{n1, l1, q1}, {n2, l2, q2},
{n3, l3, q3}}. Host i runs node i, loop process i and query process i (i = 0, 1, 2). A color is 0 (Red)
or 1 (Blue), `noColor` is 2. A message is a number (see `query`, `reply`, `term`); the message set is a
sorted list. -/

namespace TlaExamples.SlushProtocol
open LeanFM.Inductive

def noColor : Nat := 2
def hosts : List Nat := [0, 1, 2]

/-- [type |-> QueryMessageType, src |-> loop l, dst |-> query q, color |-> c]. -/
def query (l q c : Nat) : Nat := ((0 * 3 + l) * 3 + q) * 2 + c
/-- [type |-> QueryReplyMessageType, src |-> query q, dst |-> loop l, color |-> c]. -/
def reply (q l c : Nat) : Nat := ((1 * 3 + q) * 3 + l) * 2 + c
/-- [type |-> TerminationMessageType, pid |-> loop l]. -/
def term (l : Nat) : Nat := ((2 * 3 + l) * 3) * 2

def mType (m : Nat) : Nat := m / 18
def mA (m : Nat) : Nat := m / 6 % 3
def mB (m : Nat) : Nat := m / 2 % 3
def mColor (m : Nat) : Nat := m % 2

structure Params where
  iterations : Nat
  sampleSize : Nat
  threshold : Nat

structure St where
  pick : List Nat
  message : List Nat
  pcQuery : List String
  pcLoop : List String
  pcClient : String
  sampleSet : List (List Nat)
  loopVariant : List Nat

def add (ms : List Nat) (l : List Nat) : List Nat := (l ++ ms.filter (· ∉ l)).mergeSort

def terminate (s : St) : Bool := s.message == hosts.map term

def pendingQuery (s : St) (q : Nat) : List Nat := s.message.filter fun m => mType m == 0 && mB m == q

def pendingReply (s : St) (l : Nat) : List Nat := s.message.filter fun m => mType m == 1 && mB m == l

def subsetsOfSize : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (subsetsOfSize xs k).map (x :: ·) ++ subsetsOfSize xs (k + 1)

def actions (p : Params) : List (String × (St → List St)) :=
  [("ClientRequestLoop", fun s => if s.pcClient ≠ "ClientRequestLoop" then [] else
      [{ s with pcClient := if s.pick.any (· == noColor) then "AssignColorToNode" else "Done" }]),
   ("AssignColorToNode", fun s => if s.pcClient ≠ "AssignColorToNode" then [] else
      hosts.flatMap fun n => [0, 1].map fun c =>
        { s with pick := if s.pick[n]! == noColor then s.pick.set n c else s.pick,
                 pcClient := "ClientRequestLoop" }),
   ("QueryReplyLoop", fun s => hosts.filterMap fun q => if s.pcQuery[q]! ≠ "QueryReplyLoop" then none else
      some { s with pcQuery := s.pcQuery.set q (if !terminate s then "WaitForQueryMessageOrTermination" else "Done") }),
   ("WaitForQueryMessageOrTermination", fun s => hosts.filterMap fun q =>
      if s.pcQuery[q]! = "WaitForQueryMessageOrTermination" ∧ (!(pendingQuery s q).isEmpty || terminate s) then
        some { s with pcQuery := s.pcQuery.set q (if terminate s then "QueryReplyLoop" else "RespondToQueryMessage") }
      else none),
   ("RespondToQueryMessage", fun s => hosts.flatMap fun q =>
      if s.pcQuery[q]! ≠ "RespondToQueryMessage" then [] else
      (pendingQuery s q).map fun m =>
        let color := if s.pick[q]! == noColor then mColor m else s.pick[q]!
        { s with pick := s.pick.set q color,
                 message := add [reply q (mA m) color] (s.message.erase m),
                 pcQuery := s.pcQuery.set q "QueryReplyLoop" }),
   ("RequireColorAssignment", fun s => hosts.filterMap fun l =>
      if s.pcLoop[l]! = "RequireColorAssignment" ∧ s.pick[l]! ≠ noColor then
        some { s with pcLoop := s.pcLoop.set l "ExecuteSlushLoop" } else none),
   ("ExecuteSlushLoop", fun s => hosts.filterMap fun l => if s.pcLoop[l]! ≠ "ExecuteSlushLoop" then none else
      let next := if s.loopVariant[l]! < p.iterations then "QuerySampleSet" else "SlushLoopTermination"
      some { s with pcLoop := s.pcLoop.set l next }),
   ("QuerySampleSet", fun s => hosts.flatMap fun l => if s.pcLoop[l]! ≠ "QuerySampleSet" then [] else
      (subsetsOfSize (hosts.filter (· ≠ l)) p.sampleSize).map fun ss =>
        { s with sampleSet := s.sampleSet.set l ss,
                 message := add (ss.map fun q => query l q s.pick[l]!) s.message,
                 pcLoop := s.pcLoop.set l "TallyQueryReplies" }),
   ("TallyQueryReplies", fun s => hosts.filterMap fun l =>
      let ss := s.sampleSet[l]!
      let pr := pendingReply s l
      if s.pcLoop[l]! = "TallyQueryReplies" ∧ ss.all (fun q => pr.any fun m => mA m == q) then
        let fromSample := pr.filter fun m => mA m ∈ ss
        let red := (fromSample.filter fun m => mColor m == 0).length
        let blue := (fromSample.filter fun m => mColor m == 1).length
        some { s with
          pick := if red ≥ p.threshold then s.pick.set l 0
                  else if blue ≥ p.threshold then s.pick.set l 1 else s.pick,
          message := s.message.filter (· ∉ fromSample),
          sampleSet := s.sampleSet.set l [],
          loopVariant := s.loopVariant.set l (s.loopVariant[l]! + 1),
          pcLoop := s.pcLoop.set l "ExecuteSlushLoop" }
      else none),
   ("SlushLoopTermination", fun s => hosts.filterMap fun l =>
      if s.pcLoop[l]! = "SlushLoopTermination" then
        some { s with message := add [term l] s.message, pcLoop := s.pcLoop.set l "Done" } else none),
   ("Terminating", fun s =>
      if s.pcQuery.all (· = "Done") ∧ s.pcLoop.all (· = "Done") ∧ s.pcClient = "Done" then [s] else [])]

def spec (p : Params) : Search St where
  init := [⟨[noColor, noColor, noColor], [], List.replicate 3 "QueryReplyLoop",
            List.replicate 3 "RequireColorAssignment", "ClientRequestLoop", [[], [], []], [0, 0, 0]⟩]
  actions := actions p
  key := fun s =>
    s!"{s.pick}|{s.message}|{s.pcQuery}|{s.pcLoop}|{s.pcClient}|{s.sampleSet}|{s.loopVariant}"

def typeInvariant (s : St) : Bool := s.pick.all (· ≤ noColor) && s.message.all fun m => mType m ≤ 2

def models : List Model :=
  [Model.ofSearch "SlushProtocol" "Slush.tla" "SlushSmall.cfg" (spec ⟨1, 2, 2⟩)
    [("TypeInvariant", typeInvariant)] (manifest := some 274678)]

end TlaExamples.SlushProtocol

-- not included: SlushMedium.cfg: over 5.8 million distinct states (TLC run here, stopped), too large
-- not included: SlushLarge.cfg: TLC takes about 50 minutes (manifest), too large
