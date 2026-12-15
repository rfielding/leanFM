import LeanFM.SessionTools

/-!
Tests of TLS in a protocol (selfhost.session.tls): a role that accepts messages demands `tls` or
`mtls`, and the atoms `(identified receiver)` and `(identified sender)` say who has verified whom on
the connection the message just delivered travelled on. An anonymous client that signs in to a tls
server is sent a secret token it was never verified for; over mtls it was.
-/

namespace LeanFM.Session.TlsTests
open Lean

def ctl (args : List (String × Json)) : Json :=
  match LeanFM.SessionTools.run "session_ctl" (Json.mkObj args) with
  | some (.ok j) => j
  | some (.error e) => Json.mkObj [("error", Json.str e)]
  | none => Json.null
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def verdict (text formula : String) : String := str (ctl [("lean", Json.str text), ("formula", Json.str formula)]) "verdict"

/-- A client signs in; the server answers with a token carrying a secret. `t` is the server's TLS. -/
def signIn (t : String) : String :=
  s!"structure Token where\n  value_secr : String\nprotocol SignIn (Client, Server{t}) \{ l: Login from Client to Server; Token from Server to Client cause l; }"

def guarantee := "(never (and (secret) (not (identified receiver))))"

-- over tls the client has verified the server, both ways on its connection, and the server has
-- verified nobody: Login reaches a verified receiver, and the Token reply comes from a verified sender
#guard verdict (signIn " tls") "(always (implies (on Login) (identified receiver)))" == "proved"
#guard verdict (signIn " tls") "(always (implies (on Login) (not (identified sender))))" == "proved"
#guard verdict (signIn " tls") "(always (implies (on Token) (not (identified receiver))))" == "proved"
#guard verdict (signIn " tls") "(always (implies (on Token) (identified sender)))" == "proved"
-- so the token's secret goes to a role the server has not verified, and the path says how
#guard verdict (signIn " tls") guarantee == "disproved"
#guard str (ctl [("lean", Json.str (signIn " tls")), ("formula", Json.str guarantee)]) "report" == "counterexample: Login -> Token"
#guard verdict (signIn " tls") "(possibly (and (secret) (not (identified receiver))))" == "proved"

-- over mtls the server has verified the client, so the guarantee holds
#guard verdict (signIn " mtls") guarantee == "proved"
#guard verdict (signIn " mtls") "(always (implies (on Token) (identified receiver)))" == "proved"
#guard verdict (signIn " mtls") "(always (implies (on Login) (identified sender)))" == "proved"

-- with no declaration nobody is verified, and identified never holds at the start
#guard verdict (signIn "") "(never (identified receiver))" == "proved"
#guard verdict (signIn "") "(never (identified sender))" == "proved"
#guard verdict (signIn " mtls") "(not (identified receiver))" == "proved"

-- a message the server opens itself is no reply: it is verified only when the client demands tls
def push (c : String) : String :=
  s!"protocol Notify (Client{c}, Server tls) \{ l: Login from Client to Server; Push from Server to Client; }"
#guard verdict (push " tls") "(always (implies (on Push) (identified receiver)))" == "proved"
#guard verdict (push "") "(always (implies (on Push) (identified receiver)))" == "disproved"
-- an event travels on no connection
#guard verdict "protocol T (A, B tls) { Tick at B; Ping from A to B; }" "(always (implies (on Tick) (not (identified receiver))))" == "proved"

-- the declarations change no state graph and no verdict that does not read identified
def states (text : String) : Json := (ctl [("lean", Json.str text), ("formula", Json.str "(always (possibly stop))")]).getObjValD "states"
#guard states (signIn " tls") == states (signIn "")
#guard verdict (signIn " mtls") "(leadsTo (on Login) (on Token))" == verdict (signIn "") "(leadsTo (on Login) (on Token))"

-- the JSON form's transport gives the same answer, and is written into the text it answers with
def jsonSignIn (t : String) : Json := (Json.parse s!"\{\"name\": \"SignIn\", \"roles\": [\"Client\", \"Server\"], \"transport\": \{\"Server\": \"{t}\"},
  \"types\": [\{\"name\": \"Token\", \"fields\": [\"value_secr : String\"]}],
  \"steps\": [\{\"msg\": \"Login\", \"id\": \"l\", \"from\": \"Client\", \"to\": \"Server\"},
            \{\"msg\": \"Token\", \"from\": \"Server\", \"to\": \"Client\", \"cause\": \"l\"}]}").toOption.getD Json.null
#guard str (ctl [("protocol", jsonSignIn "tls"), ("formula", Json.str guarantee)]) "verdict" == "disproved"
#guard str (ctl [("protocol", jsonSignIn "mtls"), ("formula", Json.str guarantee)]) "verdict" == "proved"
#guard (str (ctl [("protocol", jsonSignIn "tls"), ("formula", Json.str guarantee)]) "lean").contains "(Client, Server tls)"
#guard (str (ctl [("protocol", jsonSignIn "ssl"), ("formula", Json.str guarantee)]) "error").contains "tls or mtls"

-- identified names the receiver or the sender, nothing else
#guard (str (ctl [("lean", Json.str (signIn " tls")), ("formula", Json.str "(identified client)")]) "error").contains "receiver or sender"

-- a protocol that sends a secret is offered the guarantee, decided
def suggested : List Json :=
  ((ctl [("lean", Json.str (signIn " tls"))]).getObjValD "suggestions").getArr?.toOption.getD #[] |>.toList
#guard suggested.any fun s => str s "name" == "No secret is ever sent to a role its sender has not verified" && str s "verdict" == "disproved"

end LeanFM.Session.TlsTests
