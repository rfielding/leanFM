import PrismExamples.Model

/-! Transliterated from models/ctmcs/kanban of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the Kanban manufacturing system of Ciardo and Tilgner, ICASE report 96-35, 1996).
Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/ctmc/kanban, computed by Storm.

Four cells in a line, each holding at most `t` kanban tokens. A part enters cell 1 (action `in`); in a cell
it is worked (`x`), may need redoing (`y`, then `back` to `x`), and once fine (`z`) waits to move on. Cell 1
hands a finished part to cells 2 and 3 together (`s1`), cells 2 and 3 hand theirs to cell 4 together (`s2`),
and cell 4's parts leave. `throughput` is the long-run rate of parts entering.

How the PRISM constructs are written here:
- A state is the 16 variables `w1 x1 y1 z1 … w4 x4 y4 z4` in one array (module `k` holds positions
  `4(k-1) .. 4(k-1)+3`); all start at 0, the variables' lower bound, and `key` renders all 16.
- Each module's commands for an action are a list of (rate, update), empty where the guard is false.
  An unlabelled command is a choice of its own; the commands labelled `s1` (cells 1, 2, 3) or `s2`
  (cells 2, 3, 4) are combined by `sync`: one transition per combination of one enabled command per
  module, the rates multiplied (the cells taking part synchronise with rate 1, the leading one with
  `synch123` or `synch234`), the updates applied together. A module with no enabled command for the action
  blocks it (the product of an empty list is empty). `in` is used by cell 1 alone.
- In a CTMC every transition is a choice of its own; `build` adds the rates of those reaching one state.
- The reward `[in] true : 1` (an action reward) is written as the state reward it amounts to in the long
  run: the rate of the `in` transitions in that state. -/

namespace PrismExamples.Kanban
open LeanFM.Probabilistic

/-- The variables `w x y z` of the four cells, cell k at `4(k-1)`. -/
abbrev St := Array Nat

section
variable {W : Type} [Weight W]

def in1 : W := 1.0
def out4 : W := 0.9
def synch123 : W := 0.4
def synch234 : W := 0.5
def back : W := 0.3
/-- Cell k's rates of `redo` and `ok`. -/
def redo : Nat → W | 0 => 0.36 | 1 => 0.42 | 2 => 0.39 | _ => 0.33
def ok : Nat → W | 0 => 0.84 | 1 => 0.98 | 2 => 0.91 | _ => 0.77

end

def w (k : Nat) : Nat := 4 * k
def x (k : Nat) : Nat := 4 * k + 1
def y (k : Nat) : Nat := 4 * k + 2
def z (k : Nat) : Nat := 4 * k + 3

/-- One module's enabled commands for an action: each a rate and an update. -/
abbrev Cmds (W : Type) := List (W × (St → St))

/-- A command: present when its guard holds. -/
def cmd {W : Type} (guard : Bool) (rate : W) (u : St → St) : Cmds W := if guard then [(rate, u)] else []

def inc (i : Nat) (s : St) : St := s.modify i (· + 1)
def dec (i : Nat) (s : St) : St := s.modify i (· - 1)

/-- Modules synchronising on one action: every combination of one enabled command per module, the rates
multiplied, the updates applied together (each changes only its own module's variables). -/
def sync {W : Type} [Weight W] (s : St) (mods : List (Cmds W)) : List (W × St) :=
  (product mods).map fun (r, us) => (r, us.foldl (fun a u => u a) s)

section
variable {W : Type} [Weight W]

/-- Cell k's unlabelled commands: redo, ok, back (cell 4's leaving is added in `choices`). -/
def local_ (t : Nat) (s : St) (k : Nat) : List (String × List (W × St)) :=
  let mv (a b : Nat) := fun st => inc b (dec a st)
  [("redo", cmd (s[x k]! > 0 && s[y k]! < t) (redo k) (mv (x k) (y k))),
   ("ok", cmd (s[x k]! > 0 && s[z k]! < t) (ok k) (mv (x k) (z k))),
   ("back", cmd (s[y k]! > 0 && s[x k]! < t) back (mv (y k) (x k)))].map fun (n, c) => (n, sync s [c])

/-- A cell taking a part in: w and x up. -/
def takes (t : Nat) (s : St) (k : Nat) (rate : W) : Cmds W :=
  cmd (s[w k]! < t && s[x k]! < t) rate fun st => inc (x k) (inc (w k) st)

/-- A cell handing a finished part on: z and w down. -/
def hands (s : St) (k : Nat) (rate : W) : Cmds W :=
  cmd (s[z k]! > 0 && s[w k]! > 0) rate fun st => dec (w k) (dec (z k) st)

def choices (t : Nat) (s : St) : List (String × List (W × St)) :=
  let all :=
    [("in", sync s [takes t s 0 in1]),
     ("s1", sync s [hands s 0 synch123, takes t s 1 1, takes t s 2 1]),
     ("s2", sync s [hands s 1 1, hands s 2 1, takes t s 3 synch234]),
     ("out", sync s [hands s 3 out4])] ++ (List.range 4).flatMap (local_ t s)
  all.filter fun (_, d) => !d.isEmpty

end

/-- The system over any weight type: `chain` (floats) is checked; its `Rat` instance has exact rates, for
proofs (LeanFM.ProbabilisticExactCtmc). -/
def chainOf (W : Type) [Weight W] (t : Nat) : ChainOf W St where
  kind := .ctmc
  init := [.replicate 16 0]
  choices := choices t
  key := fun s => ",".intercalate (s.toList.map toString)

abbrev chain (t : Nat) : Chain St := chainOf Float t

/-- The rate of the `in` transitions: reward `[in] true : 1` as a rate. -/
def inRateOf (W : Type) [Weight W] (t : Nat) (s : St) : W :=
  ((choices (W := W) t s).filter (·.1 == "in")).foldl (fun a (_, d) => d.foldl (fun b (r, _) => b + r) a) 0

abbrev inRate (t : Nat) (s : St) : Float := inRateOf Float t s

def throughput (t : Nat) (ref : Option Float) : Property St :=
  { name := "throughput", prism := "R{\"throughput\"}=? [ S ]", eval := Rsteady (inRate t),
    reference := ref, source := "QVBS kanban, Storm" }

def model (t : Nat) (ref : Option Float) (states transitions : Nat) (slow := false) : Model :=
  Model.ofChain "ctmcs/kanban" "kanban.sm" (chain t) [throughput t ref] (some states) (some transitions)
    (params := s!"t={t}") (slow := slow)
    (note := if ref.isNone then s!"QVBS records no value for t={t}" else "")

/-- t=1..7 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 1 (some 0.0925846346333826) 160 616,
   model 2 none 4600 28120,
   model 3 none 58400 446400,
   model 4 none 454475 3979850 (slow := true),
   model 5 (some 0.3071247593) 2546432 24460016 (slow := true),
   model 6 none 11261376 115708992 (slow := true),
   model 7 none 41644800 450455040 (slow := true)]

end PrismExamples.Kanban
