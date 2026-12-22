import LeanFMBook.BookListing
import LeanFM.SessionTools
import Lean.Data.Json.Elab

/-! Generates the book's chapter "Transports and Deployment" from
examples/deployment/PlaceOrderDeployed.leanfm: the protocol and deployment as an excerpt, the links
session_deployment derives with their conditions, its drawing, and four questions about the card
number (card_secr) asked of session_ctl and session_review. Nothing here is written by hand: every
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
  -- the links and their conditions
  let dep ← tool "session_deployment" (deployment (args [("theme", "light")]))
  let rows := match dep.getObjValD "links" with
    | .arr a => a.toList.map fun l =>
      let conds := strs l "conditions"
      s!"{tex (str l "from")} $\\to$ {tex (str l "to")} & {tex (", ".intercalate (strs l "labels"))} & " ++
        s!"\\texttt\{{tex (str l "via")}} & {if conds.isEmpty then "none" else tex (", ".intercalate conds)} \\\\"
    | _ => []
  write "transport-links.tex" ("\n".intercalate (["\\begin{tabular}{@{}p{.16\\textwidth}p{.19\\textwidth}p{.29\\textwidth}p{.28\\textwidth}@{}}",
    "\\toprule", "Link & Messages & Interface & Conditions it adds \\\\", "\\midrule"] ++ rows ++ ["\\bottomrule", "\\end{tabular}"]) ++ "\n")
  write "transport-deployment-light.svg" (str dep "svg")
  let depDark ← tool "session_deployment" (deployment (args [("theme", "dark")]))
  write "transport-deployment-dark.svg" (str depDark "svg")
  write "transport-placed.tex" (listing (str dep "reading"))
  -- rule 2, as LeanFM already states it: no secret to a receiver its sender has not verified
  let identity := "(never (and (secret) (not (identified receiver))))"
  let idAnswer ← tool "session_ctl" (ctl (args [("formula", Json.str identity)]))
  write "transport-identity.tex" (listing (verdictText idAnswer))
  -- the same question when Pay names no cause: it opens its own connection to the Shop
  let ownText := text.replace "p: Pay from Client to Shop cause q route" "p: Pay from Client to Shop route"
  let ownAnswer ← tool "session_ctl" (ctl (Json.mkObj [("lean", Json.str ownText), ("formula", Json.str identity)]))
  write "transport-own-connection.tex" (listing (verdictText ownAnswer))
  -- and with the Bank declared tls in the protocol, although the deployment still reaches it over ingressHttp
  let bothText := ownText.replace "(Client, Shop tls, Bank, Ledger)" "(Client, Shop tls, Bank tls, Ledger)"
  let bothAnswer ← tool "session_ctl" (ctl (Json.mkObj [("lean", Json.str bothText), ("formula", Json.str identity)]))
  write "transport-both-tls.tex" (listing (verdictText bothAnswer))
  let bothDep ← tool "session_deployment" (deployment (Json.mkObj [("lean", Json.str bothText)]))
  write "transport-both-tls-placed.tex" (listing (str bothDep "verdict" ++ "\n" ++ str bothDep "reading"))
  -- rule 1's evidence: the card number does cross the Shop to Bank link, which the deployment marks readable
  let toBank ← tool "session_ctl" (ctl (args [("formula", json% {never: {secret: {«from»: "Shop", to: "Bank"}}})]))
  write "transport-to-bank.tex" (listing (verdictText toBank))
  -- and session_review, which today joins neither fact to the other
  let rev ← tool "session_review" (review (args))
  write "transport-review.tex" (listing (str rev "verdict" ++ "\n" ++ str rev "reading"))
  write "transport-provenance.txt" <| "\n".intercalate
    [ "prompt: let's explicitly handle http, tls, and queues. when these are all declared, we should be able to easily do security analysis. mainly: never send a secret to an unidentified peer, and never send secrets as plaintext across the network. when we get down into internal API calls, secrets are fine to pass around when on one machine."
    , "question: Where does each message of PlaceOrderDeployed travel, with what conditions, and does the card number ever reach an unverified role or cross a readable link?"
    , s!"eventSource: {file} (protocol PlaceOrderDeployed and deployment Production)"
    , "reducer: session_deployment (links and conditions), session_ctl (identity and secret atoms), session_review"
    , "unit: links (distinct sender and receiver pairs); verdicts with their paths"
    , "boundary: one session of PlaceOrderDeployed; no message lost, no role crashed"
    , "generator: book/lean/TransportChapterExample.lean" ] ++ "\n"
  IO.println s!"wrote book/generated/transport-*: {str dep "verdict"}, identity {str idAnswer "verdict"}, own connection {str ownAnswer "verdict"}, to Bank {str toBank "verdict"}, review {str rev "verdict"}"

end TransportChapterExample

def main : IO Unit := TransportChapterExample.main
