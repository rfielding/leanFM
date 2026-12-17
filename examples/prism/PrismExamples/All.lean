import PrismExamples.Bluetooth
import PrismExamples.Brp
import PrismExamples.Cluster
import PrismExamples.Consensus
import PrismExamples.Crowds
import PrismExamples.Csma
import PrismExamples.Egl
import PrismExamples.Embedded
import PrismExamples.Erlangen
import PrismExamples.Firewire
import PrismExamples.FirewireAbst
import PrismExamples.FirewireDl
import PrismExamples.FirewireImplDl
import PrismExamples.Fms
import PrismExamples.Herman
import PrismExamples.Kanban
import PrismExamples.LeaderSync
import PrismExamples.MapkCascade
import PrismExamples.Nand
import PrismExamples.Polling
import PrismExamples.Tandem
import PrismExamples.Wlan
import PrismExamples.WlanDl
import PrismExamples.Zeroconf
import PrismExamples.ZeroconfDl

/-! Every transliterated model, every model family of the PRISM benchmark suite at commit
3bed1de3da774152c95f495d0b56a96064e06b04 (github.com/prismmodelchecker/prism-benchmarks, CC-BY 4.0), and each
family left out with its reason. -/

namespace PrismExamples

def models : List Model :=
  Brp.models ++
  Cluster.models ++
  Consensus.models ++
  Crowds.models ++
  Csma.models ++
  Egl.models ++
  Embedded.models ++
  Erlangen.models ++
  Firewire.models ++
  FirewireAbst.models ++
  FirewireDl.models ++
  FirewireImplDl.models ++
  Fms.models ++
  Herman.models ++
  Kanban.models ++
  LeaderSync.models ++
  MapkCascade.models ++
  Nand.models ++
  Polling.models ++
  Tandem.models ++
  Wlan.models ++
  WlanDl.models ++
  Zeroconf.models ++
  ZeroconfDl.models

/-- Models within the fast check's size that take over 10 s compiled (measured on one machine; the time is
value iteration or uniformisation converging slowly, not the state space), so they run in the slow check. -/
def measuredSlow : List String :=
  ["ctmcs/mapk_cascade/mapk_cascade.sm N=4",   -- 441 s
   "mdps/consensus/coin4.nm K=4",              -- 132 s
   "ctmcs/polling/poll12.sm N=12",             -- 119 s
   "ctmcs/mapk_cascade/mapk_cascade.sm N=3",   -- 68 s
   "mdps/wlan/wlan3.nm COL=0",                 -- 30 s
   "ctmcs/polling/poll11.sm N=11",             -- 30 s
   "ctmcs/erlangen/erlangen.prism size1=30,size2=8", -- 28 s
   "mdps/consensus/coin4.nm K=2",              -- 20 s
   "mdps/consensus/coin2.nm K=16",             -- 18 s
   "ctmcs/polling/poll10.sm N=10"]             -- 11 s

/-- The families of the suite's models/ at the commit above. -/
def families : List String :=
  ["dtmcs/bluetooth", "dtmcs/brp", "dtmcs/crowds", "dtmcs/egl", "dtmcs/herman", "dtmcs/leader_sync", "dtmcs/nand",
   "mdps/consensus", "mdps/csma", "mdps/firewire", "mdps/firewire_abst", "mdps/firewire_dl", "mdps/firewire_impl_dl",
   "mdps/wlan", "mdps/wlan_dl", "mdps/zeroconf", "mdps/zeroconf_dl",
   "ctmcs/cluster", "ctmcs/embedded", "ctmcs/erlangen", "ctmcs/fms", "ctmcs/kanban", "ctmcs/mapk_cascade",
   "ctmcs/polling", "ctmcs/tandem",
   "ptas/csma", "ptas/csma_abst", "ptas/firewire", "ptas/firewire_abst", "ptas/repudiation_honest",
   "ptas/repudiation_malicious", "ptas/zeroconf",
   "smgs/avoid", "smgs/dice", "smgs/hallway_human", "smgs/investors", "smgs/safe_nav", "smgs/task_graph"]

def pta := "a probabilistic timed automaton: its clocks are real-valued, so it is not a Chain until a digital-clocks or zone translation is written"
def smg := "a stochastic multi-player game (PRISM-games): its questions are about strategies of coalitions, which LeanFM.Probabilistic does not yet answer"

def skipped : List Skipped :=
  [Bluetooth.skipped,
   ⟨"ptas/csma", pta⟩, ⟨"ptas/csma_abst", pta⟩, ⟨"ptas/firewire", pta⟩, ⟨"ptas/firewire_abst", pta⟩,
   ⟨"ptas/repudiation_honest", pta⟩, ⟨"ptas/repudiation_malicious", pta⟩, ⟨"ptas/zeroconf", pta⟩,
   ⟨"smgs/avoid", smg⟩, ⟨"smgs/dice", smg⟩, ⟨"smgs/hallway_human", smg⟩, ⟨"smgs/investors", smg⟩,
   ⟨"smgs/safe_nav", smg⟩, ⟨"smgs/task_graph", smg⟩]

end PrismExamples
