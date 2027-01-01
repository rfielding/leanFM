import LeanFMBook.BookListing
import LeanFM.SessionTools
import Lean.Data.Json.Elab

/-! Generates the book's chapter "Transports and Deployment" from
examples/deployment/PlaceOrderDeployed.leanfm: the protocol and deployment as an excerpt, the links
session_deployment derives with their conditions, its drawing, the two rules about the card number
(card_secr) asked of session_ctl, session_review's findings, and the deployment that keeps both rules. Nothing here is written by hand: every
listing is the file or a tool's answer.
Run from the LeanFM root: `lake -d book/lean env lean --run book/lean/TransportChapterExample.lean`. -/

namespace TransportChapterExample
open Lean LeanFM LeanFM.SessionTools

def out := "book/generated/"
def file := "examples/deployment/PlaceOrderDeployed.leanfm"

def listing (body : String) : String :=
  LeanFMBook.BookListing.listingWith ",basicstyle=\\ttfamily\\small,breaklines=true" (body.trimAscii.toString)

def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD ""

def strs (j : Json) (k : String) : List String :=
  match j.getObjValD k with
  | .arr a => a.toList.filterMap fun (x : Json) => x.getStr?.toOption
  | _ => []

def tex (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '_' => "\\_" | '{' => "\\{" | '}' => "\\}" | '#' => "\\#" | '&' => "\\&" | c => c.toString) ""

def tool (name : String) (r : Except String Json) : IO Json :=
  match r with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"{name}: {e}"

def write (name body : String) : IO Unit := IO.FS.writeFile (out ++ name) body

/-- A session_ctl answer as the reader needs it: the verdict, and the path when there is one. -/
def verdictText (j : Json) : String :=
  let report := str j "report"
  str j "verdict" ++ (if report.isEmpty then "" else "\n" ++ report)

def main : IO Unit := do
  let text ← IO.FS.readFile file
  let args (more : List (String × Json) := []) := Json.mkObj ([("lean", Json.str text)] ++ more)
  -- the protocol and its deployment, an excerpt named by its file
  let lines := text.splitOn "\n"
  write "transport-protocol.tex" (listing (s!"-- from {file}\n" ++
    "\n".intercalate (lines.dropWhile (!·.startsWith "protocol PlaceOrderDeployed"))))
  -- the links, their conditions, and whether each crosses the network and with TLS
  let dep ← tool "session_deployment" (deployment (args [("theme", "light")]))
  let net (l : Json) : String :=
    let on := (l.getObjValD "onNet").getBool?.toOption.getD false
    let sealed := (l.getObjValD "sealed").getBool?.toOption.getD false
    let broker := str l "broker"
    if !on then "one machine" else
      (if sealed then "network, TLS" else "network, plain") ++ (if broker.isEmpty then "" else ", broker")
  let rows := match dep.getObjValD "links" with
    | .arr a => a.toList.map fun l =>
      let conds := strs l "conditions"
      s!"{tex (str l "from")} $\\to$ {tex (str l "to")} & {tex (", ".intercalate (strs l "labels"))} & " ++
        s!"\\texttt\{{tex (str l "via")}} & {net l} & {if conds.isEmpty then "none" else tex (", ".intercalate conds)} \\\\"
    | _ => []
  write "transport-links.tex" ("\n".intercalate (["\\begin{tabular}{@{}p{.11\\textwidth}p{.14\\textwidth}p{.27\\textwidth}p{.12\\textwidth}p{.2\\textwidth}@{}}",
    "\\toprule", "Link & Messages & Interface & Crosses & Conditions it adds \\\\", "\\midrule"] ++ rows ++ ["\\bottomrule", "\\end{tabular}"]) ++ "\n")
  write "transport-deployment-light.svg" (str dep "svg")
  let depDark ← tool "session_deployment" (deployment (args [("theme", "dark")]))
  write "transport-deployment-dark.svg" (str depDark "svg")
  -- a queue only its own machine can reach, called from another machine: refused
  let localText := text.replace "Ledger { internal q : queue; }" "Ledger { local q : queue; }"
  let refused ← tool "session_deployment" (deployment (Json.mkObj [("lean", Json.str localText)]))
  unless str refused "verdict" == "refused" do throw <| IO.userError s!"a local queue reached from another machine: {str refused "verdict"}"
  write "transport-refused.tex" (listing ("refused\n" ++ str refused "reading"))
  -- the two rules, each with its answer: no secret readable on the network, from the deployment's
  -- link atoms, and no secret to a receiver its sender has not verified
  let plain := "(never (and (secret) (onNet) (not (sealed))))"
  let plainAnswer ← tool "session_ctl" (ctl (args [("formula", Json.str plain)]))
  let identity := "(never (and (secret) (not (identified receiver))))"
  let idAnswer ← tool "session_ctl" (ctl (args [("formula", Json.str identity)]))
  write "transport-rules.tex" (listing (plain ++ "\n" ++ verdictText plainAnswer ++ "\n\n" ++ identity ++ "\n" ++ verdictText idAnswer))
  -- the Bank declared tls in the protocol, although the deployment still reaches it over ingressHttp
  let bothText := text.replace "(Client, Shop tls, Bank, Ledger)" "(Client, Shop tls, Bank tls, Ledger)"
  let bothAnswer ← tool "session_ctl" (ctl (Json.mkObj [("lean", Json.str bothText), ("formula", Json.str identity)]))
  unless str bothAnswer "verdict" == "disproved" do throw <| IO.userError "the role list's tls was believed over the deployment"
  let bothDep ← tool "session_deployment" (deployment (Json.mkObj [("lean", Json.str bothText)]))
  write "transport-both-tls-placed.tex" (listing (str bothDep "verdict" ++ "\n" ++ str bothDep "reading"))
  -- session_review joins all of it
  let reviewText (j : Json) : String := str j "verdict" ++ "\n" ++ str j "reading" ++
    (if (str j "report").isEmpty then "" else "\n" ++ str j "report")
  let rev ← tool "session_review" (review (args))
  write "transport-review.tex" (listing (reviewText rev))
  -- and the deployment that keeps both rules: the Bank declared tls and reached over ingressHttps
  let fixedText := bothText.replace "Bank { ingress api : ingressHttp; }" "Bank { ingress api : ingressHttps; }"
  let fixed ← tool "session_review" (review (Json.mkObj [("lean", Json.str fixedText)]))
  unless str fixed "verdict" == "clean" do throw <| IO.userError s!"the chapter says this deployment passes: {reviewText fixed}"
  write "transport-provenance.txt" <| "\n".intercalate
    [ "prompt: let's explicitly handle http, tls, and queues. when these are all declared, we should be able to easily do security analysis. mainly: never send a secret to an unidentified peer, and never send secrets as plaintext across the network. when we get down into internal API calls, secrets are fine to pass around when on one machine."
    , "question: Where does each message of PlaceOrderDeployed travel, with what conditions, and does the card number ever reach an unverified role or cross a readable link?"
    , s!"eventSource: {file} (protocol PlaceOrderDeployed and deployment Production)"
    , "reducer: session_deployment (links and conditions), session_ctl (identity and secret atoms), session_review"
    , "unit: links (distinct sender and receiver pairs); verdicts with their paths"
    , "boundary: one session of PlaceOrderDeployed; no message lost, no role crashed"
    , "generator: book/lean/TransportChapterExample.lean" ] ++ "\n"
  IO.println s!"wrote book/generated/transport-*: {str dep "verdict"}, identity {str idAnswer "verdict"}, plaintext {str plainAnswer "verdict"}, both tls {str bothAnswer "verdict"}, review {str rev "verdict"}, fixed {str fixed "verdict"}"

end TransportChapterExample

def main : IO Unit := TransportChapterExample.main
