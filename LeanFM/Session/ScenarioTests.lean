import LeanFM.Session.Scenario

/-! Tests for reply_ends% and scenarioWords (selfhost.requirements.openspec.handler-scenarios,
decision openspec-handler-scenarios): a reply is matched by the message its constructor ends, and a
message no constructor ends, or more than one ends, is refused. -/

namespace LeanFM.Session.ScenarioTests

inductive Reply | played | rejected (why : String)
inductive Twice | done | wellDone

#guard reply_ends% Reply.played "MovePlayed"
#guard reply_ends% (Reply.rejected "occupied") "RequestRejected"
#guard !(reply_ends% Reply.played "RequestRejected")
#guard reply_ends% ((3, Reply.played) : Nat × Reply).2 "MovePlayed"
-- no constructor ends the name: refused
/-- error: reply_ends%: no constructor of LeanFM.Session.ScenarioTests.Reply, capitalized, ends Nope -/
#guard_msgs in #check reply_ends% Reply.played "Nope"
-- two constructors end the name: refused
/-- error: reply_ends%: 2 constructors of LeanFM.Session.ScenarioTests.Twice end WellDone -/
#guard_msgs in #check reply_ends% Twice.done "WellDone"
-- a reply of another type: its constructors end no reply message, refused
/-- error: reply_ends%: no constructor of String, capitalized, ends MovePlayed -/
#guard_msgs in #check reply_ends% "played" "MovePlayed"

#guard scenarioWords "  player 1\tto move\n" == ["player", "1", "to", "move"]
#guard scenarioWords "" == []

-- scenario_case% opens a plain state, and a dependent pair with the body generic in the constant
#guard scenario_case% false (some 3) s => s == 3
#guard scenario_case% true (none : Option Nat) s => s == 3
def sized (n : Nat) : Option ((m : Nat) × Fin (m + 1)) := some ⟨n, Fin.last n⟩
def top {m : Nat} (i : Fin (m + 1)) : Nat := m - i.val
#guard scenario_case% false (sized 5) s => top s == 0
#guard (scenario_case% (none : Option Nat) (sized 4) s => some s.val) == some 4
-- an answer that is not an Option is refused
/-- error: scenario_case%: scenarioState's answer has type Nat, not an Option -/
#guard_msgs in #check scenario_case% false (3 : Nat) s => s == 3

-- sent%: a reply alone, an outgoing list alone, or both
inductive Out | shipped | billed
#guard sent% Reply.played "MovePlayed"
#guard !(sent% Reply.played "RequestRejected")
#guard sent% ((Reply.played, [Out.billed, Out.shipped]) : Reply × List Out) "Shipped"
#guard sent% ((Reply.played, [Out.billed]) : Reply × List Out) "MovePlayed"
#guard !(sent% ((Reply.played, [Out.billed]) : Reply × List Out) "Shipped")
#guard !(sent% ((Reply.rejected "no", []) : Reply × List Out) "Billed")
#guard sent% [Out.shipped] "Shipped"
#guard !(sent% ([] : List Out) "Shipped")
inductive One | only
#guard reply_ends% One.only "TheOnly"
#guard sent% [One.only] "TheOnly"
#guard !(sent% ([] : List One) "TheOnly")
/-- error: sent%: no reply or outgoing constructor of Reply × List Out, capitalized, ends Nope -/
#guard_msgs in #check sent% ((Reply.played, []) : Reply × List Out) "Nope"

end LeanFM.Session.ScenarioTests
