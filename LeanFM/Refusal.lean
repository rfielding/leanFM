import Lean.Data.Json

/-! Why a tool call was refused (clause selfhost.session.real-events): a value the tool returns with
its text, so the label the server logs for the answer is chosen from the kind, never from the
wording. An error that mentions a bound or a list is not, on that account, either one. -/

namespace LeanFM
open Lean

inductive Refusal.Kind where
  /-- a file or project the server does not list -/
  | notListed
  /-- an answer over its bound, or a page that starts past the end of what it pages -/
  | overBound
  /-- any other refusal -/
  | other
  deriving BEq, Repr, Inhabited, DecidableEq

structure Refusal where
  kind : Refusal.Kind := .other
  text : String
  deriving Repr, Inhabited

def Refusal.Kind.code : Refusal.Kind → String
  | .notListed => "notListed" | .overBound => "overBound" | .other => "other"

def Refusal.Kind.ofCode? : String → Option Refusal.Kind
  | "notListed" => some .notListed | "overBound" => some .overBound | "other" => some .other | _ => none

def Refusal.notListed (text : String) : Refusal := { kind := .notListed, text }
def Refusal.overBound (text : String) : Refusal := { kind := .overBound, text }

/-- Any other refusal, from a plain error text. -/
instance : Coe String Refusal := ⟨fun text => { text }⟩

/-- An `Except String` as a refusal of kind other. -/
def Refusal.lift {α : Type} : Except String α → Except Refusal α
  | .ok a => .ok a
  | .error e => .error { text := e }

/-- The kind as JSON, for an error's data or a result's structuredContent. -/
def Refusal.json (r : Refusal) : Json := Json.mkObj [("refusal", Json.str r.kind.code)]

end LeanFM
