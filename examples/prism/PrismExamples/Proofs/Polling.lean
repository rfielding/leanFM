import PrismExamples.Polling
import LeanFM.ProbabilisticExactCtmc

/-! # polling: an invariant for every number of stations, and poll3's two properties exactly

For every number of stations `N ≥ 1` (`reachable_inv`): in every state reached from the initial one the
server is at a station `1..N`, serves (`a=1`) only a station that holds a job, and no station holds more
than one job (`Inv`). The invariant is inductive: each of the server's three commands and each station's
arrival keeps it (`reach_inv`). PRISM checks one `N` at a time; this holds for all.

For poll3 (N=3, 36 states), both of QVBS's properties are proved exactly over `chainOf Rat 3`:
- `S=? [ s1=1 & !(s=1 & a=1) ]` (`poll3_s1`), the long-run probability that station 1 waits: the reachable
  states are irreducible and their unique stationary distribution gives `s1Value`, within 1e-12 of Storm's
  exact 0.1308020365834841. That the long-run fraction of time equals the stationary distribution's for a
  finite irreducible CTMC is the textbook ergodic theorem, not proved in Lean.
- `P=? [ !(s=2 & a=1) U (s=1 & a=1) ]` (`poll3_s1_before_s2`), station 1 served before station 2: the
  until in the embedded chain with the states where station 2 is served made absorbing, `beforeValue`,
  within 1e-12 of Storm's exact 0.5214543254248217.
Each certificate (the reachable states, the exact solution, rankings and a tree) is solved exactly by the
finders of LeanFM.ProbabilisticExactCtmc and checked by the kernel. poll4 (96 states) and larger are not
here. -/

namespace PrismExamples.Proofs.Polling
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact PrismExamples.Polling

/-- The reachable states, as the kernel explores them. -/
def p3S : List St := [⟨1, 0, #[0, 0, 0]⟩, ⟨2, 0, #[0, 0, 0]⟩, ⟨1, 0, #[1, 0, 0]⟩, ⟨1, 0, #[0, 1, 0]⟩, ⟨1, 0, #[0, 0, 1]⟩, ⟨3, 0, #[0, 0, 0]⟩, ⟨2, 0, #[1, 0, 0]⟩, ⟨2, 0, #[0, 1, 0]⟩, ⟨2, 0, #[0, 0, 1]⟩, ⟨1, 1, #[1, 0, 0]⟩, ⟨1, 0, #[1, 1, 0]⟩, ⟨1, 0, #[1, 0, 1]⟩, ⟨1, 0, #[0, 1, 1]⟩, ⟨3, 0, #[1, 0, 0]⟩, ⟨3, 0, #[0, 1, 0]⟩, ⟨3, 0, #[0, 0, 1]⟩, ⟨2, 0, #[1, 1, 0]⟩, ⟨2, 0, #[1, 0, 1]⟩, ⟨2, 1, #[0, 1, 0]⟩, ⟨2, 0, #[0, 1, 1]⟩, ⟨1, 1, #[1, 1, 0]⟩, ⟨1, 1, #[1, 0, 1]⟩, ⟨1, 0, #[1, 1, 1]⟩, ⟨3, 0, #[1, 1, 0]⟩, ⟨3, 0, #[1, 0, 1]⟩, ⟨3, 0, #[0, 1, 1]⟩, ⟨3, 1, #[0, 0, 1]⟩, ⟨2, 1, #[1, 1, 0]⟩, ⟨2, 0, #[1, 1, 1]⟩, ⟨2, 1, #[0, 1, 1]⟩, ⟨1, 1, #[1, 1, 1]⟩, ⟨3, 0, #[1, 1, 1]⟩, ⟨3, 1, #[1, 0, 1]⟩, ⟨3, 1, #[0, 1, 1]⟩, ⟨2, 1, #[1, 1, 1]⟩, ⟨3, 1, #[1, 1, 1]⟩]

/-- The stationary distribution, solved exactly. -/
def p3pi : List (St × Rat) := [(⟨1, 0, #[0, 0, 0]⟩, mkRat 58905309241800000 515655778527488257), (⟨2, 0, #[0, 0, 0]⟩, mkRat 58905309241800000 515655778527488257), (⟨1, 0, #[1, 0, 0]⟩, mkRat 490877577015000 515655778527488257), (⟨1, 0, #[0, 1, 0]⟩, mkRat 269492877450000 515655778527488257), (⟨1, 0, #[0, 0, 1]⟩, mkRat 97849350900000 515655778527488257), (⟨3, 0, #[0, 0, 0]⟩, mkRat 58905309241800000 515655778527488257), (⟨2, 0, #[1, 0, 0]⟩, mkRat 97849350900000 515655778527488257), (⟨2, 0, #[0, 1, 0]⟩, mkRat 490877577015000 515655778527488257), (⟨2, 0, #[0, 0, 1]⟩, mkRat 269492877450000 515655778527488257), (⟨1, 1, #[1, 0, 0]⟩, mkRat 58905309241800000 515655778527488257), (⟨1, 0, #[1, 1, 0]⟩, mkRat 204855224799200 1546967335582464771), (⟨1, 0, #[1, 0, 1]⟩, mkRat 979578915000 515655778527488257), (⟨1, 0, #[0, 1, 1]⟩, mkRat 611218350000 515655778527488257), (⟨3, 0, #[1, 0, 0]⟩, mkRat 269492877450000 515655778527488257), (⟨3, 0, #[0, 1, 0]⟩, mkRat 97849350900000 515655778527488257), (⟨3, 0, #[0, 0, 1]⟩, mkRat 490877577015000 515655778527488257), (⟨2, 0, #[1, 1, 0]⟩, mkRat 979578915000 515655778527488257), (⟨2, 0, #[1, 0, 1]⟩, mkRat 611218350000 515655778527488257), (⟨2, 1, #[0, 1, 0]⟩, mkRat 58905309241800000 515655778527488257), (⟨2, 0, #[0, 1, 1]⟩, mkRat 204855224799200 1546967335582464771), (⟨1, 1, #[1, 1, 0]⟩, mkRat 24969088550410000 515655778527488257), (⟨1, 1, #[1, 0, 1]⟩, mkRat 14873264147700000 515655778527488257), (⟨1, 0, #[1, 1, 1]⟩, mkRat 1048138082971 4640902006747394313), (⟨3, 0, #[1, 1, 0]⟩, mkRat 611218350000 515655778527488257), (⟨3, 0, #[1, 0, 1]⟩, mkRat 204855224799200 1546967335582464771), (⟨3, 0, #[0, 1, 1]⟩, mkRat 979578915000 515655778527488257), (⟨3, 1, #[0, 0, 1]⟩, mkRat 58905309241800000 515655778527488257), (⟨2, 1, #[1, 1, 0]⟩, mkRat 14873264147700000 515655778527488257), (⟨2, 0, #[1, 1, 1]⟩, mkRat 1048138082971 4640902006747394313), (⟨2, 1, #[0, 1, 1]⟩, mkRat 24969088550410000 515655778527488257), (⟨1, 1, #[1, 1, 1]⟩, mkRat 119736685710924200 4640902006747394313), (⟨3, 0, #[1, 1, 1]⟩, mkRat 1048138082971 4640902006747394313), (⟨3, 1, #[1, 0, 1]⟩, mkRat 24969088550410000 515655778527488257), (⟨3, 1, #[0, 1, 1]⟩, mkRat 14873264147700000 515655778527488257), (⟨2, 1, #[1, 1, 1]⟩, mkRat 119736685710924200 4640902006747394313), (⟨3, 1, #[1, 1, 1]⟩, mkRat 119736685710924200 4640902006747394313)]

/-- Each state's distance (in jumps of positive rate) to the initial state. -/
def p3rank : List (St × Nat) := [(⟨1, 0, #[0, 0, 0]⟩, 0), (⟨2, 0, #[0, 0, 0]⟩, 2), (⟨1, 0, #[1, 0, 0]⟩, 4), (⟨1, 0, #[0, 1, 0]⟩, 4), (⟨1, 0, #[0, 0, 1]⟩, 4), (⟨3, 0, #[0, 0, 0]⟩, 1), (⟨2, 0, #[1, 0, 0]⟩, 6), (⟨2, 0, #[0, 1, 0]⟩, 3), (⟨2, 0, #[0, 0, 1]⟩, 3), (⟨1, 1, #[1, 0, 0]⟩, 3), (⟨1, 0, #[1, 1, 0]⟩, 5), (⟨1, 0, #[1, 0, 1]⟩, 5), (⟨1, 0, #[0, 1, 1]⟩, 5), (⟨3, 0, #[1, 0, 0]⟩, 5), (⟨3, 0, #[0, 1, 0]⟩, 5), (⟨3, 0, #[0, 0, 1]⟩, 2), (⟨2, 0, #[1, 1, 0]⟩, 7), (⟨2, 0, #[1, 0, 1]⟩, 7), (⟨2, 1, #[0, 1, 0]⟩, 2), (⟨2, 0, #[0, 1, 1]⟩, 4), (⟨1, 1, #[1, 1, 0]⟩, 4), (⟨1, 1, #[1, 0, 1]⟩, 4), (⟨1, 0, #[1, 1, 1]⟩, 6), (⟨3, 0, #[1, 1, 0]⟩, 6), (⟨3, 0, #[1, 0, 1]⟩, 6), (⟨3, 0, #[0, 1, 1]⟩, 6), (⟨3, 1, #[0, 0, 1]⟩, 1), (⟨2, 1, #[1, 1, 0]⟩, 6), (⟨2, 0, #[1, 1, 1]⟩, 8), (⟨2, 1, #[0, 1, 1]⟩, 3), (⟨1, 1, #[1, 1, 1]⟩, 5), (⟨3, 0, #[1, 1, 1]⟩, 7), (⟨3, 1, #[1, 0, 1]⟩, 5), (⟨3, 1, #[0, 1, 1]⟩, 5), (⟨2, 1, #[1, 1, 1]⟩, 7), (⟨3, 1, #[1, 1, 1]⟩, 6)]

/-- A breadth-first tree from the initial state: each state's parent and depth. -/
def p3tree : List (St × (St × Nat)) := [(⟨1, 0, #[0, 0, 0]⟩, (⟨1, 0, #[0, 0, 0]⟩, 0)), (⟨2, 0, #[0, 0, 0]⟩, (⟨1, 0, #[0, 0, 0]⟩, 1)), (⟨1, 0, #[1, 0, 0]⟩, (⟨1, 0, #[0, 0, 0]⟩, 1)), (⟨1, 0, #[0, 1, 0]⟩, (⟨1, 0, #[0, 0, 0]⟩, 1)), (⟨1, 0, #[0, 0, 1]⟩, (⟨1, 0, #[0, 0, 0]⟩, 1)), (⟨3, 0, #[0, 0, 0]⟩, (⟨2, 0, #[0, 0, 0]⟩, 2)), (⟨2, 0, #[1, 0, 0]⟩, (⟨2, 0, #[0, 0, 0]⟩, 2)), (⟨2, 0, #[0, 1, 0]⟩, (⟨2, 0, #[0, 0, 0]⟩, 2)), (⟨2, 0, #[0, 0, 1]⟩, (⟨2, 0, #[0, 0, 0]⟩, 2)), (⟨1, 1, #[1, 0, 0]⟩, (⟨1, 0, #[1, 0, 0]⟩, 2)), (⟨1, 0, #[1, 1, 0]⟩, (⟨1, 0, #[1, 0, 0]⟩, 2)), (⟨1, 0, #[1, 0, 1]⟩, (⟨1, 0, #[1, 0, 0]⟩, 2)), (⟨1, 0, #[0, 1, 1]⟩, (⟨1, 0, #[0, 1, 0]⟩, 2)), (⟨3, 0, #[1, 0, 0]⟩, (⟨3, 0, #[0, 0, 0]⟩, 3)), (⟨3, 0, #[0, 1, 0]⟩, (⟨3, 0, #[0, 0, 0]⟩, 3)), (⟨3, 0, #[0, 0, 1]⟩, (⟨3, 0, #[0, 0, 0]⟩, 3)), (⟨2, 0, #[1, 1, 0]⟩, (⟨2, 0, #[1, 0, 0]⟩, 3)), (⟨2, 0, #[1, 0, 1]⟩, (⟨2, 0, #[1, 0, 0]⟩, 3)), (⟨2, 1, #[0, 1, 0]⟩, (⟨2, 0, #[0, 1, 0]⟩, 3)), (⟨2, 0, #[0, 1, 1]⟩, (⟨2, 0, #[0, 1, 0]⟩, 3)), (⟨1, 1, #[1, 1, 0]⟩, (⟨1, 1, #[1, 0, 0]⟩, 3)), (⟨1, 1, #[1, 0, 1]⟩, (⟨1, 1, #[1, 0, 0]⟩, 3)), (⟨1, 0, #[1, 1, 1]⟩, (⟨1, 0, #[1, 1, 0]⟩, 3)), (⟨3, 0, #[1, 1, 0]⟩, (⟨3, 0, #[1, 0, 0]⟩, 4)), (⟨3, 0, #[1, 0, 1]⟩, (⟨3, 0, #[1, 0, 0]⟩, 4)), (⟨3, 0, #[0, 1, 1]⟩, (⟨3, 0, #[0, 1, 0]⟩, 4)), (⟨3, 1, #[0, 0, 1]⟩, (⟨3, 0, #[0, 0, 1]⟩, 4)), (⟨2, 1, #[1, 1, 0]⟩, (⟨2, 0, #[1, 1, 0]⟩, 4)), (⟨2, 0, #[1, 1, 1]⟩, (⟨2, 0, #[1, 1, 0]⟩, 4)), (⟨2, 1, #[0, 1, 1]⟩, (⟨2, 1, #[0, 1, 0]⟩, 4)), (⟨1, 1, #[1, 1, 1]⟩, (⟨1, 1, #[1, 1, 0]⟩, 4)), (⟨3, 0, #[1, 1, 1]⟩, (⟨3, 0, #[1, 1, 0]⟩, 5)), (⟨3, 1, #[1, 0, 1]⟩, (⟨3, 0, #[1, 0, 1]⟩, 5)), (⟨3, 1, #[0, 1, 1]⟩, (⟨3, 0, #[0, 1, 1]⟩, 5)), (⟨2, 1, #[1, 1, 1]⟩, (⟨2, 1, #[1, 1, 0]⟩, 5)), (⟨3, 1, #[1, 1, 1]⟩, (⟨3, 0, #[1, 1, 1]⟩, 6))]

/-- The states reachable in the embedded chain with station 2's service absorbing. -/
def u3S : List St := [⟨1, 0, #[0, 0, 0]⟩, ⟨2, 0, #[0, 0, 0]⟩, ⟨1, 0, #[1, 0, 0]⟩, ⟨1, 0, #[0, 1, 0]⟩, ⟨1, 0, #[0, 0, 1]⟩, ⟨3, 0, #[0, 0, 0]⟩, ⟨2, 0, #[1, 0, 0]⟩, ⟨2, 0, #[0, 1, 0]⟩, ⟨2, 0, #[0, 0, 1]⟩, ⟨1, 1, #[1, 0, 0]⟩, ⟨1, 0, #[1, 1, 0]⟩, ⟨1, 0, #[1, 0, 1]⟩, ⟨1, 0, #[0, 1, 1]⟩, ⟨3, 0, #[1, 0, 0]⟩, ⟨3, 0, #[0, 1, 0]⟩, ⟨3, 0, #[0, 0, 1]⟩, ⟨2, 0, #[1, 1, 0]⟩, ⟨2, 0, #[1, 0, 1]⟩, ⟨2, 1, #[0, 1, 0]⟩, ⟨2, 0, #[0, 1, 1]⟩, ⟨1, 1, #[1, 1, 0]⟩, ⟨1, 1, #[1, 0, 1]⟩, ⟨1, 0, #[1, 1, 1]⟩, ⟨3, 0, #[1, 1, 0]⟩, ⟨3, 0, #[1, 0, 1]⟩, ⟨3, 0, #[0, 1, 1]⟩, ⟨3, 1, #[0, 0, 1]⟩, ⟨2, 1, #[1, 1, 0]⟩, ⟨2, 0, #[1, 1, 1]⟩, ⟨2, 1, #[0, 1, 1]⟩, ⟨1, 1, #[1, 1, 1]⟩, ⟨3, 0, #[1, 1, 1]⟩, ⟨3, 1, #[1, 0, 1]⟩, ⟨3, 1, #[0, 1, 1]⟩, ⟨2, 1, #[1, 1, 1]⟩, ⟨3, 1, #[1, 1, 1]⟩]

/-- Each state's exact probability. -/
def u3x : List (St × Rat) := [(⟨1, 0, #[0, 0, 0]⟩, mkRat 496393423829612101 951940370664692701), (⟨2, 0, #[0, 0, 0]⟩, mkRat 149414318990947440600 286534051570072503001), (⟨1, 0, #[1, 0, 0]⟩, mkRat 1 1), (⟨1, 0, #[0, 1, 0]⟩, mkRat 1 601), (⟨1, 0, #[0, 0, 1]⟩, mkRat 161293397058513242401 286534051570072503001), (⟨3, 0, #[0, 0, 0]⟩, mkRat 149415707286268488001 286534051570072503001), (⟨2, 0, #[1, 0, 0]⟩, mkRat 600 601), (⟨2, 0, #[0, 1, 0]⟩, mkRat 0 1), (⟨2, 0, #[0, 0, 1]⟩, mkRat 536055449698260600 951940370664692701), (⟨1, 1, #[1, 0, 0]⟩, mkRat 1 1), (⟨1, 0, #[1, 1, 0]⟩, mkRat 1 1), (⟨1, 0, #[1, 0, 1]⟩, mkRat 1 1), (⟨1, 0, #[0, 1, 1]⟩, mkRat 1 601), (⟨3, 0, #[1, 0, 0]⟩, mkRat 1 1), (⟨3, 0, #[0, 1, 0]⟩, mkRat 406501 108721501), (⟨3, 0, #[0, 0, 1]⟩, mkRat 536258373791822701 951940370664692701), (⟨2, 0, #[1, 1, 0]⟩, mkRat 0 1), (⟨2, 0, #[1, 0, 1]⟩, mkRat 600 601), (⟨2, 1, #[0, 1, 0]⟩, mkRat 0 1), (⟨2, 0, #[0, 1, 1]⟩, mkRat 0 1), (⟨1, 1, #[1, 1, 0]⟩, mkRat 1 1), (⟨1, 1, #[1, 0, 1]⟩, mkRat 1 1), (⟨1, 0, #[1, 1, 1]⟩, mkRat 1 1), (⟨3, 0, #[1, 1, 0]⟩, mkRat 1 1), (⟨3, 0, #[1, 0, 1]⟩, mkRat 1 1), (⟨3, 0, #[0, 1, 1]⟩, mkRat 91201 361201), (⟨3, 1, #[0, 0, 1]⟩, mkRat 536058736074755251 951940370664692701), (⟨2, 1, #[1, 1, 0]⟩, mkRat 0 1), (⟨2, 0, #[1, 1, 1]⟩, mkRat 0 1), (⟨2, 1, #[0, 1, 1]⟩, mkRat 0 1), (⟨1, 1, #[1, 1, 1]⟩, mkRat 1 1), (⟨3, 0, #[1, 1, 1]⟩, mkRat 1 1), (⟨3, 1, #[1, 0, 1]⟩, mkRat 1 1), (⟨3, 1, #[0, 1, 1]⟩, mkRat 151 601), (⟨2, 1, #[1, 1, 1]⟩, mkRat 0 1), (⟨3, 1, #[1, 1, 1]⟩, mkRat 1 1)]

/-- Each state's distance (in steps of positive probability) to the goal. -/
def u3rank : List (St × Nat) := [(⟨1, 0, #[0, 0, 0]⟩, 2), (⟨2, 0, #[0, 0, 0]⟩, 4), (⟨1, 0, #[1, 0, 0]⟩, 1), (⟨1, 0, #[0, 1, 0]⟩, 2), (⟨1, 0, #[0, 0, 1]⟩, 2), (⟨3, 0, #[0, 0, 0]⟩, 3), (⟨2, 0, #[1, 0, 0]⟩, 3), (⟨2, 0, #[0, 1, 0]⟩, 0), (⟨2, 0, #[0, 0, 1]⟩, 5), (⟨1, 1, #[1, 0, 0]⟩, 0), (⟨1, 0, #[1, 1, 0]⟩, 1), (⟨1, 0, #[1, 0, 1]⟩, 1), (⟨1, 0, #[0, 1, 1]⟩, 2), (⟨3, 0, #[1, 0, 0]⟩, 2), (⟨3, 0, #[0, 1, 0]⟩, 3), (⟨3, 0, #[0, 0, 1]⟩, 4), (⟨2, 0, #[1, 1, 0]⟩, 0), (⟨2, 0, #[1, 0, 1]⟩, 4), (⟨2, 1, #[0, 1, 0]⟩, 0), (⟨2, 0, #[0, 1, 1]⟩, 0), (⟨1, 1, #[1, 1, 0]⟩, 0), (⟨1, 1, #[1, 0, 1]⟩, 0), (⟨1, 0, #[1, 1, 1]⟩, 1), (⟨3, 0, #[1, 1, 0]⟩, 2), (⟨3, 0, #[1, 0, 1]⟩, 3), (⟨3, 0, #[0, 1, 1]⟩, 4), (⟨3, 1, #[0, 0, 1]⟩, 3), (⟨2, 1, #[1, 1, 0]⟩, 0), (⟨2, 0, #[1, 1, 1]⟩, 0), (⟨2, 1, #[0, 1, 1]⟩, 0), (⟨1, 1, #[1, 1, 1]⟩, 0), (⟨3, 0, #[1, 1, 1]⟩, 3), (⟨3, 1, #[1, 0, 1]⟩, 2), (⟨3, 1, #[0, 1, 1]⟩, 3), (⟨2, 1, #[1, 1, 1]⟩, 0), (⟨3, 1, #[1, 1, 1]⟩, 2)]

/-- The label of `s1`: station 1 holds a job and is not being served. -/
def waiting1 (x : St) : Bool := x.st[0]! == 1 && !(x.s == 1 && x.a == 1)

/-- The exact long-run probability of `waiting1` for N=3. -/
def s1Value : Rat :=
  mkRat 607039434066937513 4640902006747394313

/-- The exact probability that station 1 is served before station 2, for N=3. -/
def beforeValue : Rat :=
  mkRat 496393423829612101 951940370664692701

#guard_msgs (drop info) in
/-- poll3: `S=? [ s1=1 & !(s=1 & a=1) ]` is `s1Value`. -/
theorem poll3_s1 : SteadyProb (chainOf Rat 3) waiting1 s1Value :=
  steadyReward_of_check (S := p3S) (pi := tget p3pi 0) (s0 := ⟨1, 0, #[0, 0, 0]⟩) (rank := tget p3rank 0)
    (parent := fun s => (tget p3tree (s, 0) s).1) (depth := fun s => (tget p3tree (s, 0) s).2)
    (by decide +kernel)

#guard_msgs (drop info) in
/-- poll3: `P=? [ !(s=2 & a=1) U (s=1 & a=1) ]` is `beforeValue`. -/
theorem poll3_s1_before_s2 :
    CtmcUntilProb (chainOf Rat 3) (fun x => !(x.s == 2 && x.a == 1)) (fun x => x.s == 1 && x.a == 1)
      ⟨1, 0, #[0, 0, 0]⟩ beforeValue :=
  ctmcUntilProb_of_check (S := u3S)
      (x := tget u3x 0) (rank := tget u3rank 0) (q := 1 / 603) (by decide +kernel)

#guard_msgs (drop info) in
/-- Both exact values are within 1e-12 of the QVBS references. -/
theorem poll3_matches_qvbs :
    (s1Value - 0.1308020365834841 < 1 / 10 ^ 12 ∧ 0.1308020365834841 - s1Value < 1 / 10 ^ 12) ∧
    (beforeValue - 0.5214543254248217 < 1 / 10 ^ 12 ∧ 0.5214543254248217 - beforeValue < 1 / 10 ^ 12) := by
  decide +kernel

/-- The station after `i` in the cycle of `n`. -/
def next (n i : Nat) : Nat := if i == n then 1 else i + 1

#guard_msgs (drop info) in
theorem mem_jumps {n : Nat} {x : St} {pt : Rat × St} (h : pt ∈ jumps (chainOf Rat n) x) :
    (x.a = 0 ∧ x.st[x.s - 1]! ≠ 1 ∧ pt.2 = { x with s := next n x.s }) ∨
    (x.a = 0 ∧ x.st[x.s - 1]! = 1 ∧ pt.2 = { x with a := 1 }) ∨
    (x.a = 1 ∧ x.st[x.s - 1]! = 1 ∧ pt.2 = ⟨next n x.s, 0, x.st.set! (x.s - 1) 0⟩) ∨
    (∃ j, j < n ∧ x.st[j]! = 0 ∧ pt.2 = { x with st := x.st.set! j 1 }) := by
  simp only [jumps, chainOf, List.mem_filter, List.mem_flatMap, List.mem_append] at h
  obtain ⟨⟨ch, hch, hpt⟩, _⟩ := h
  rcases hch with hch | hch
  · split at hch
    · simp at hch; subst hch; simp at hpt; left; simp_all [next]
    · split at hch
      · simp at hch; subst hch; simp at hpt; right; left; simp_all
      · split at hch
        · simp at hch; subst hch; simp at hpt; right; right; left; simp_all [next]
        · simp at hch
  · simp only [List.mem_filterMap, List.mem_range] at hch
    obtain ⟨j, hj, hc⟩ := hch
    split at hc
    · simp at hc; subst hc; simp at hpt; right; right; right; exact ⟨j, hj, by simp_all, by simp_all⟩
    · simp at hc

#guard_msgs (drop info) in
theorem get_set (a : Array Nat) (i j v : Nat) :
    (a.set! i v)[j]! = if i = j ∧ j < a.size then v else a[j]! := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases hi : i < a.size <;> simp [hi]
  · simp [h]

/-- The states reached: the server at a station `1..N`, serving only a station holding a job, and each
station holding at most one job. -/
def Inv (n : Nat) (x : St) : Prop :=
  1 ≤ x.s ∧ x.s ≤ n ∧ x.st.size = n ∧ x.a ≤ 1 ∧ (x.a = 1 → x.st[x.s - 1]! = 1) ∧ ∀ j : Nat, x.st[j]! ≤ 1

#guard_msgs (drop info) in
theorem next_bounds {n i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) : 1 ≤ next n i ∧ next n i ≤ n := by
  unfold next; split <;> simp_all <;> omega

#guard_msgs (drop info) in
/-- For every number of stations `N`, every state reached from the initial state satisfies `Inv`. -/
theorem reach_inv (n : Nat) {x y : St} (h : Reaches (chainOf Rat n) x y) (hx : Inv n x) : Inv n y := by
  induction h with
  | refl _ => exact hx
  | @step x _ _ pt hpt _ heq _ ih =>
    apply ih
    subst heq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
    rcases mem_jumps hpt with ⟨ha, _, he⟩ | ⟨ha, hf, he⟩ | ⟨ha, hf, he⟩ | ⟨j, hj, h0, he⟩ <;> rw [he]
    · have := next_bounds h1 h2
      exact ⟨this.1, this.2, h3, by omega, fun h => by simp only at h; omega, h6⟩
    · exact ⟨h1, h2, h3, by simp, fun _ => hf, h6⟩
    · have := next_bounds h1 h2
      refine ⟨this.1, this.2, by simp [h3], by simp, fun h => by simp at h, fun j => ?_⟩
      simp only [get_set]; split
      · omega
      · exact h6 j
    · refine ⟨h1, h2, by simp [h3], h4, fun h => ?_, fun k => ?_⟩
      · simp only [get_set]; split
        · rfl
        · exact h5 h
      · simp only [get_set]; split
        · omega
        · exact h6 k

#guard_msgs (drop info) in
/-- The initial state satisfies `Inv` for every `N ≥ 1`. -/
theorem init_inv {n : Nat} (hn : 1 ≤ n) : Inv n ⟨1, 0, .replicate n 0⟩ := by
  refine ⟨Nat.le_refl _, hn, by simp, by simp, fun h => by simp at h, fun j => ?_⟩
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp_all

#guard_msgs (drop info) in
/-- For every `N ≥ 1`, in every reachable state the server serves only a station holding a job, and no
station holds more than one. -/
theorem reachable_inv {n : Nat} (hn : 1 ≤ n) {y : St} (h : Reaches (chainOf Rat n) ⟨1, 0, .replicate n 0⟩ y) :
    Inv n y :=
  reach_inv n h (init_inv hn)

/-- info: 'PrismExamples.Proofs.Polling.poll3_s1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poll3_s1
/-- info: 'PrismExamples.Proofs.Polling.poll3_s1_before_s2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poll3_s1_before_s2
/-- info: 'PrismExamples.Proofs.Polling.poll3_matches_qvbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poll3_matches_qvbs
/-- info: 'PrismExamples.Proofs.Polling.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_inv
/-- info: 'PrismExamples.Proofs.Polling.reachable_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachable_inv

end PrismExamples.Proofs.Polling
