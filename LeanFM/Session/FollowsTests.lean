import LeanFM.RequirementCtl

/-! Tests of an API's grammar followed (clause selfhost.session.api-grammar). -/

namespace LeanFM.Session.FollowsTests

open Lean LeanFM

def grammar : String := "protocol FileApi (Caller, File) {
  o: Open from Caller to File;
  Opened from File to Caller cause o;
  loop Use {
    choice {
      r: Read from Caller to File;
      Data from File to Caller cause r;
      continue Use;
    } or {
      c: Close from Caller to File;
      Closed from File to Caller cause c;
    }
  }
}
"

def good : String := grammar ++ "
protocol Good (Client, Server, Disk) {
  q: Ask from Client to Server;
  o: Open from Server to Disk;
  Opened from Disk to Server cause o;
  r: Read from Server to Disk;
  Data from Disk to Server cause r;
  c: Close from Server to Disk;
  Closed from Disk to Server cause c;
  Answer from Server to Client cause q;
}

protocol ReadFirst (Client, Server, Disk) {
  q: Ask from Client to Server;
  r: Read from Server to Disk;
  Data from Disk to Server cause r;
  Answer from Server to Client cause q;
}

protocol LeftOpen (Client, Server, Disk) {
  q: Ask from Client to Server;
  o: Open from Server to Disk;
  Opened from Disk to Server cause o;
  Answer from Server to Client cause q;
}

requirements {
  \"Good uses the disk as its grammar allows\" => Good follows FileApi as Server Disk;
  \"ReadFirst uses the disk as its grammar allows\" => ReadFirst follows FileApi as Server Disk;
  \"LeftOpen uses the disk as its grammar allows\" => LeftOpen follows FileApi as Server Disk;
}
"

def entries : List (String × Session.Text.Pointer) :=
  match Session.Text.readMaps good with
  | .ok (_, acc) => (acc.reqMap.getD #[]).toList
  | .error _ => []

def checked (i : Nat) : RequirementCtl.Checked :=
  match entries[i]? with
  | some (_, ptr) => RequirementCtl.checkPointer good ptr
  | none => RequirementCtl.failed "no entry"

-- the entries read as follows, with their roles
#guard entries.map (·.2) == [.follows "Good" "FileApi" ["Server", "Disk"], .follows "ReadFirst" "FileApi" ["Server", "Disk"],
  .follows "LeftOpen" "FileApi" ["Server", "Disk"]]
-- opened, read, closed: met
#guard (checked 0).met && (checked 0).verdict == "follows"
-- a read before the open: broken at the read, the run shown
#guard (checked 1).failing && ((checked 1).reading.splitOn "does not allow Read").length > 1 && ((checked 1).reading.splitOn "Ask -> Read").length > 1
-- opened and never closed: the protocol may stop with the grammar waiting for Read or Close
#guard (checked 2).failing && ((checked 2).reading.splitOn "the protocol may stop here, but the grammar cannot").length > 1

-- a role the protocol does not have, or the wrong number of roles, is refused where it is written
def refusal (pointer : String) : String :=
  match Session.Text.readMaps (good.replace "requirements {" ("requirements {\n  \"x\" => " ++ pointer ++ ";")) with
  | .ok _ => ""
  | .error e => e
#guard ((refusal "Good follows FileApi as Server Bank").splitOn "Bank is not a role of Good").length > 1
#guard ((refusal "Good follows FileApi as Server").splitOn "as names 2 roles of Good, not 1").length > 1
#guard ((refusal "Good follows NoSuch as Server Disk").splitOn "no grammar NoSuch").length > 1

end LeanFM.Session.FollowsTests
