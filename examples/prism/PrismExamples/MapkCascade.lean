import PrismExamples.Model

/-! Transliterated from models/ctmcs/mapk_cascade of github.com/prismmodelchecker/prism-benchmarks
(CC-BY 4.0, the PRISM benchmark suite; the MAPK cascade of Huang and Ferrell, Proc. Natl. Acad. Sci. 93,
1996, as modelled by Kwiatkowska, Norman and Parker). Reference values from the Quantitative Verification
Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/ctmc/mapk_cascade, computed by Storm.

A chemical reaction network counted in molecules: N each of MAPKKK, MAPKK and MAPK, one each of the
enzymes E1 and E2 and of the two phosphatases. Every reaction has the form substrate + enzyme ⇌ complex →
product + enzyme: binding (`a_…`, rate 1/N times the substrate count times the enzyme count), unbinding
(`d_…`, rate 150 times the complex count) and catalysis (`k_…`, rate 150 times the complex count). Activated
MAPKKK is the enzyme of MAPKK's two phosphorylations, doubly activated MAPKK that of MAPK's two.
`activated_time` is the expected time until all N MAPK are doubly activated at once; `reactions` the
expected number of reactions between MAPK and MAPKK by time 30.

How the PRISM constructs are written here:
- A state is the 22 variables of the six modules (E1, E2, KPTASE, KKPTASE, MAPK, MAPKK, MAPKKK, the
  renamed copies included) in one array at the positions below, starting at their `init` values;
  `key` renders all 22.
- Every command is labelled, and each label is shared by exactly two modules: the enzyme's module (whose
  command for `a_…` has rate equal to its count and takes one away, and for `d_…` and `k_…` rate 1 and
  gives one back) and the substrate's module (one command per reaction using that enzyme: MAPK's
  reactions 7 and 9 both use `a_k_kk`). `sync` combines them: one transition per combination of one
  enabled command per module, the rates multiplied, the updates applied together; a module with no enabled
  command blocks the label. `reaction` writes the three commands of substrate ⇌ complex → product once.
- In a CTMC every transition is a choice of its own; `build` adds the rates of those reaching one state.
- `rewards "time" true : 1` is the state reward 1; `rewards "reactions"` (1 on each `a_k_kk`, `d_k_kk`,
  `k_k_kk` transition) is written as the state reward it amounts to over time: the rate of those
  transitions in that state.

Left out: `activated_T` (R=? [I=T]): QVBS records no value for it. -/

namespace PrismExamples.MapkCascade
open LeanFM.Probabilistic

abbrev St := Array Nat

/-- The variables' positions. -/
def e1 := 0
def e2 := 1
def kptase := 2
def kkptase := 3
def k := 4
def k_kkpp := 5
def kp := 6
def kp_kkpp := 7
def kp_ptase := 8
def kpp := 9
def kpp_ptase := 10
def kk := 11
def kk_kkkp := 12
def kkp := 13
def kkp_kkkp := 14
def kkp_ptase := 15
def kkpp := 16
def kkpp_ptase := 17
def kkk := 18
def kkk_e1 := 19
def kkkp := 20
def kkkp_e2 := 21

/-- One module's enabled commands for an action: each a rate and an update. -/
abbrev Cmds (W : Type) := List (W × (St → St))

def cmd {W : Type} (guard : Bool) (rate : W) (u : St → St) : Cmds W := if guard then [(rate, u)] else []

/-- Take one from `i` and give one to `j`. -/
def move (i j : Nat) (s : St) : St := (s.modify i (· - 1)).modify j (· + 1)

/-- Modules synchronising on one action: every combination of one enabled command per module, the rates
multiplied, the updates applied together (each changes only its own module's variables). -/
def sync {W : Type} [Weight W] (s : St) (mods : List (Cmds W)) : List (W × St) :=
  (product mods).map fun (r, us) => (r, us.foldl (fun a u => u a) s)

section
variable {W : Type} [Weight W]

/-- Rates: binding 1/N, unbinding and catalysis 150, for every reaction. -/
def rateA (n : Nat) : W := 1.0 / Weight.ofNat n
def rateD : W := 150
def rateK : W := 150

/-- The substrate module's commands for substrate ⇌ complex → product, for the labels a, d, k. -/
def reaction (n : Nat) (s : St) (sub cpx prod : Nat) : Cmds W × Cmds W × Cmds W :=
  (cmd (s[sub]! > 0 && s[cpx]! < n) (rateA n * Weight.ofNat s[sub]!) (move sub cpx),
   cmd (s[sub]! < n && s[cpx]! > 0) (rateD * Weight.ofNat s[cpx]!) (move cpx sub),
   cmd (s[cpx]! > 0 && s[prod]! < n) (rateK * Weight.ofNat s[cpx]!) (move cpx prod))

/-- One enzyme's three labels: `a_<name>`, `d_<name>`, `k_<name>`; the enzyme (position `enz`, at most
`cap`) binds at rate its count and is given back at rate 1; `rs` are the reactions it takes part in. -/
def enzymeLabels (n : Nat) (s : St) (name : String) (enz cap : Nat) (rs : List (Nat × Nat × Nat)) :
    List (String × List (W × St)) :=
  let cs := rs.map fun (a, b, c) => reaction (W := W) n s a b c
  let bind := cmd (s[enz]! > 0) (Weight.ofNat s[enz]! : W) (·.modify enz (· - 1))
  let free := cmd (s[enz]! < cap) 1 (·.modify enz (· + 1))
  [(s!"a_{name}", sync s [bind, cs.flatMap (·.1)]),
   (s!"d_{name}", sync s [free, cs.flatMap (·.2.1)]),
   (s!"k_{name}", sync s [free, cs.flatMap (·.2.2)])]

def choices (n : Nat) (s : St) : List (String × List (W × St)) :=
  let all :=
    enzymeLabels n s "kkk_e1" e1 1 [(kkk, kkk_e1, kkkp)] ++
    enzymeLabels n s "kkk_e2" e2 1 [(kkkp, kkkp_e2, kkk)] ++
    enzymeLabels n s "kk_kkk" kkkp n [(kk, kk_kkkp, kkp), (kkp, kkp_kkkp, kkpp)] ++
    enzymeLabels n s "kk_ptase" kkptase 1 [(kkp, kkp_ptase, kk), (kkpp, kkpp_ptase, kkp)] ++
    enzymeLabels n s "k_kk" kkpp n [(k, k_kkpp, kp), (kp, kp_kkpp, kpp)] ++
    enzymeLabels n s "k_ptase" kptase 1 [(kp, kp_ptase, k), (kpp, kpp_ptase, kp)]
  all.filter fun (_, d) => !d.isEmpty

end

def init (n : Nat) : St :=
  (Array.replicate 22 0).set! e1 1 |>.set! e2 1 |>.set! kptase 1 |>.set! kkptase 1
    |>.set! k n |>.set! kk n |>.set! kkk n

/-- The cascade over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/MapkCascade.lean proves. -/
def chainOf (W : Type) [Weight W] (n : Nat) : ChainOf W St where
  kind := .ctmc
  init := [init n]
  choices := choices n
  key := fun s => ",".intercalate (s.toList.map toString)

abbrev chain (n : Nat) : Chain St := chainOf Float n

/-- The rate of the reactions between MAPK and MAPKK: reward `[a_k_kk] [d_k_kk] [k_k_kk] : 1` as a rate. -/
def reactionRate (n : Nat) (s : St) : Float :=
  ((choices (W := Float) n s).filter fun (l, _) => l == "a_k_kk" || l == "d_k_kk" || l == "k_k_kk").foldl
    (fun a (_, d) => d.foldl (fun b (r, _) => b + r) a) 0.0

def activatedTime (n : Nat) (ref : Option Float) (src := "Storm (exact)") : Property St :=
  { name := "activated_time", prism := "R{\"time\"}=? [ F kpp=N ]",
    eval := R (fun s => s[kpp]! == n) (fun _ => 1), reference := ref, source := s!"QVBS mapk_cascade, {src}" }

def reactions (n : Nat) (ref : Option Float) : Property St :=
  { name := "reactions", prism := "R{\"reactions\"}=? [ C<=T ], T=30",
    eval := Rtime (reactionRate n) (T := 30), reference := ref, source := "QVBS mapk_cascade, Storm" }

def model (n : Nat) (time react : Option Float) (states transitions : Nat) (slow := false)
    (src := "Storm (exact)") : Model :=
  Model.ofChain "ctmcs/mapk_cascade" "mapk_cascade.sm" (chain n)
    [activatedTime n time src, reactions n react] (some states) (some transitions)
    (params := s!"N={n}") (slow := slow)
    (note := if time.isNone && react.isNone then s!"QVBS records no value for N={n}"
      else if react.isNone then s!"QVBS records no reactions value for N={n}" else "")

/-- N=1..8 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 1 (some 66.18981054789236) none 118 468,
   model 2 none none 2172 13608,
   model 3 none none 18292 144630,
   model 4 (some 40.676503) (some 48.49102761) 99535 910872 (src := "Storm (sound)"),
   model 5 none none 408366 4138848 (slow := true),
   model 6 none none 1373026 15015264 (slow := true),
   model 7 none none 3979348 46167582 (slow := true),
   model 8 none none 10276461 125012862 (slow := true)]

end PrismExamples.MapkCascade
