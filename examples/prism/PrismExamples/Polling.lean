import PrismExamples.Model

/-! Transliterated from models/ctmcs/polling of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the cyclic server polling system of Ibe and Trivedi, IEEE JSAC 1990).
Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/ctmc/polling, computed by Storm.

A server visits N stations in a cycle. Each station is empty or holds one job, which arrives at rate 1/N.
At station i the server polls (rate 200): an empty station is skipped (`loopia`), a full one is served
(`loopib`, then `servei` at rate 1, which empties the station and moves the server on). `s1` is the
long-run probability that station 1 is waiting to be served; `s1_before_s2` the probability that station 1
is served before station 2.

How the PRISM constructs are written here:
- `poll3.sm` … `poll20.sm` differ only in N, so `chain` is a function of N. A state is the server's `s`
  (1..N) and `a` (0 polling, 1 serving) and each station's bit `s1 … sN` (the renamed copies of module
  `station1`), in a structure; they start at their lower bounds (s=1, the rest 0), and `key` renders all.
- The server's `loopia`, `loopib`, `servei` are labelled with station i, whose own command for the label
  has rate 1: the synchronised transition has the server's rate times 1, and is blocked unless station i
  is empty (`loopia`) or full (`loopib`, `servei`). Only station i's label is enabled at the server's
  `s=i`, so each state has at most one server transition. A station's job arrival is unlabelled.
- In a CTMC every transition is a choice of its own; `build` adds the rates of those reaching one state.
- `S=? [ … ]` is `S`. The until `P=? [ !(s=2 & a=1) U (s=1 & a=1) ]` is `U` (Model.lean, the checker's
  `untilProb`): reaching the right side with the states where the left fails (and the right does not)
  made absorbing.

Left out: `served` and `waiting` (R=? [C<=T]) and `station1_polled` (P=? [F<=T …]): QVBS records no value
for them. -/

namespace PrismExamples.Polling
open LeanFM.Probabilistic

structure St where
  s : Nat
  a : Nat
  /-- station i's bit at index i-1 -/
  st : Array Nat
  deriving DecidableEq

def mu {W : Type} [Weight W] : W := 1
def gamma {W : Type} [Weight W] : W := 200

/-- The system over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/Polling.lean proves. -/
def chainOf (W : Type) [Weight W] (n : Nat) : ChainOf W St where
  kind := .ctmc
  init := [⟨1, 0, .replicate n 0⟩]
  choices := fun x =>
    let i := x.s
    let full := x.st[i - 1]! == 1
    let next := if i == n then 1 else i + 1
    let server : List (String × List (W × St)) :=
      if x.a == 0 && !full then [(s!"loop{i}a", [(gamma * 1, { x with s := next })])]
      else if x.a == 0 && full then [(s!"loop{i}b", [(gamma * 1, { x with a := 1 })])]
      else if x.a == 1 && full then [(s!"serve{i}", [(mu * 1, { s := next, a := 0, st := x.st.set! (i - 1) 0 })])]
      else []
    let arrivals := (List.range n).filterMap fun j =>
      if x.st[j]! == 0 then some (s!"arrive{j+1}", [(mu / Weight.ofNat n, { x with st := x.st.set! j 1 })]) else none
    server ++ arrivals
  key := fun x => s!"{x.s},{x.a}," ++ ",".intercalate (x.st.toList.map toString)

abbrev chain (n : Nat) : Chain St := chainOf Float n

def s1 (ref : Option Float) : Property St :=
  { name := "s1", prism := "S=? [ s1=1 & !(s=1 & a=1) ]",
    eval := S fun x => x.st[0]! == 1 && !(x.s == 1 && x.a == 1), reference := ref,
    source := "QVBS polling, Storm (exact)" }

def s1BeforeS2 (ref : Option Float) (src := "Storm (exact)") : Property St :=
  { name := "s1_before_s2", prism := "P=? [ !(s=2 & a=1) U (s=1 & a=1) ]",
    eval := U (fun x => !(x.s == 2 && x.a == 1)) (fun x => x.s == 1 && x.a == 1), reference := ref,
    source := s!"QVBS polling, {src}" }

def model (n : Nat) (props : List (Property St)) (states transitions : Nat) (slow := false)
    (note := "") : Model :=
  Model.ofChain "ctmcs/polling" s!"poll{n}.sm" (chain n) props (some states) (some transitions)
    (params := s!"N={n}") (slow := slow) (note := note)

/-- Neither property has a QVBS value for N. -/
def bare (n states transitions : Nat) (slow := false) : Model :=
  model n [s1 none, s1BeforeS2 none] states transitions (slow := slow) (note := s!"QVBS records no value for N={n}")

/-- poll3..poll20 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 3 [s1 (some 0.1308020365834841), s1BeforeS2 (some 0.5214543254248217)] 36 84,
   model 4 [s1 (some 0.14119036379818742), s1BeforeS2 (some 0.5309288026594966)] 96 272,
   model 5 [s1 (some 0.14492709367584383), s1BeforeS2 (some 0.5357405856065404)] 240 800,
   model 6 [s1 (some 0.14573191126269974), s1BeforeS2 (some 0.5383486566264674)] 576 2208,
   model 7 [s1 (some 0.14511673457143429), s1BeforeS2 (some 0.5397868776025898)] 1344 5824,
   model 8 [s1 (some 0.14378276964032002), s1BeforeS2 (some 0.5405546705445088)] 3072 14848,
   model 9 [s1 none, s1BeforeS2 (some 0.5409174089353829)] 6912 36864 (note := "QVBS records no s1 for N=9"),
   bare 10 15360 89600,
   bare 11 33792 214016,
   bare 12 73728 503808,
   bare 13 159744 1171456 (slow := true),
   bare 14 344064 2695168 (slow := true),
   bare 15 737280 6144000 (slow := true),
   bare 16 1572864 13893632 (slow := true),
   bare 17 3342336 31195136 (slow := true),
   model 18 [s1 none, s1BeforeS2 (some 0.539007262200) "Storm (sound)"] 7077888 69599232 (slow := true)
     (note := "QVBS records no s1 for N=18"),
   bare 19 14942208 154402816 (slow := true),
   bare 20 31457280 340787200 (slow := true)]

end PrismExamples.Polling
