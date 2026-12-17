import TlaExamples.Acp
import TlaExamples.Allocator
import TlaExamples.BakeryBoulangerie
import TlaExamples.Barriers
import TlaExamples.BcastByz
import TlaExamples.BcastFolklore
import TlaExamples.Bosco
import TlaExamples.Braf
import TlaExamples.Btree
import TlaExamples.Byihive
import TlaExamples.Byzpaxos
import TlaExamples.C1cs
import TlaExamples.Cf1sFolklore
import TlaExamples.Chameneos
import TlaExamples.ChangRoberts
import TlaExamples.CheckpointCoordination
import TlaExamples.CigaretteSmokers
import TlaExamples.CoffeeCan
import TlaExamples.DagConsensus
import TlaExamples.DieHard
import TlaExamples.DijkstraMutex
import TlaExamples.DiningPhilosophers
import TlaExamples.Disruptor
import TlaExamples.Echo
import TlaExamples.Ewd426
import TlaExamples.Ewd687a
import TlaExamples.Ewd840
import TlaExamples.Ewd998
import TlaExamples.FiniteMonotonic
import TlaExamples.FlashProtocol
import TlaExamples.GameOfLife
import TlaExamples.GermanProtocol
import TlaExamples.GlowingRaccoon
import TlaExamples.Huang
import TlaExamples.LearnProofs
import TlaExamples.LeastCircularSubstring
import TlaExamples.LocksAuxiliaryVars
import TlaExamples.LoopInvariance
import TlaExamples.Majority
import TlaExamples.MisraReachability
import TlaExamples.MissionariesAndCannibals
import TlaExamples.MovingCatPuzzle
import TlaExamples.MultiCarElevator
import TlaExamples.MultiPaxosSMR
import TlaExamples.NQueens
import TlaExamples.NanoBlockchain
import TlaExamples.NbaccRay97
import TlaExamples.NbacgGuer01
import TlaExamples.Paxos
import TlaExamples.PaxosHowToWinATuringAward
import TlaExamples.Prisoners
import TlaExamples.PrisonersSingleSwitch
import TlaExamples.ReadersWriters
import TlaExamples.SDPVerification
import TlaExamples.SimplifiedFastPaxos
import TlaExamples.SingleLaneBridge
import TlaExamples.SlidingPuzzles
import TlaExamples.SlushProtocol
import TlaExamples.Spanning
import TlaExamples.SpanningTree
import TlaExamples.SpecificationRefinement
import TlaExamples.SpecifyingSystems
import TlaExamples.StaleViewShrink
import TlaExamples.TLC
import TlaExamples.Tcp
import TlaExamples.TeachingConcurrency
import TlaExamples.TowerOfHanoi
import TlaExamples.TransactionCommit
import TlaExamples.TwoPhase
import TlaExamples.YoYo

/-! Every transliterated model, every directory of github.com/tlaplus/Examples at commit
59fd4c8af32d7e4d6787a5547a8955a0e0aa893e, and each directory left out with its reason. -/

namespace TlaExamples

def models : List Model :=
  Acp.models ++
  Allocator.models ++
  BakeryBoulangerie.models ++
  Barriers.models ++
  BcastByz.models ++
  BcastFolklore.models ++
  Braf.models ++
  Btree.models ++
  Byihive.models ++
  Byzpaxos.models ++
  Chameneos.models ++
  ChangRoberts.models ++
  CheckpointCoordination.models ++
  CigaretteSmokers.models ++
  CoffeeCan.models ++
  DagConsensus.models ++
  DieHard.models ++
  DijkstraMutex.models ++
  DiningPhilosophers.models ++
  Disruptor.models ++
  Echo.models ++
  Ewd426.models ++
  Ewd687a.models ++
  Ewd840.models ++
  Ewd998.models ++
  FiniteMonotonic.models ++
  FlashProtocol.models ++
  GameOfLife.models ++
  GermanProtocol.models ++
  GlowingRaccoon.models ++
  Huang.models ++
  LearnProofs.models ++
  LeastCircularSubstring.models ++
  LocksAuxiliaryVars.models ++
  LoopInvariance.models ++
  Majority.models ++
  MisraReachability.models ++
  MissionariesAndCannibals.models ++
  MovingCatPuzzle.models ++
  MultiCarElevator.models ++
  MultiPaxosSMR.models ++
  NQueens.models ++
  NanoBlockchain.models ++
  NbaccRay97.models ++
  NbacgGuer01.models ++
  Paxos.models ++
  PaxosHowToWinATuringAward.models ++
  Prisoners.models ++
  PrisonersSingleSwitch.models ++
  ReadersWriters.models ++
  SDPVerification.models ++
  SimplifiedFastPaxos.models ++
  SingleLaneBridge.models ++
  SlidingPuzzles.models ++
  SlushProtocol.models ++
  Spanning.models ++
  SpanningTree.models ++
  SpecificationRefinement.models ++
  SpecifyingSystems.models ++
  StaleViewShrink.models ++
  TLC.models ++
  Tcp.models ++
  TeachingConcurrency.models ++
  TowerOfHanoi.models ++
  TransactionCommit.models ++
  TwoPhase.models ++
  YoYo.models

/-- The directories of the examples' specifications/ at the commit above. -/
def dirs : List String :=
  ["aba-asyn-byz", "acp", "allocator", "async-comm", "azure-cosmos-tla", "Bakery-Boulangerie", "barriers", "bcastByz", "bcastFolklore", "BlockingQueue", "bosco", "braf", "btree", "byihive", "byzpaxos", "c1cs", "Caesar", "CarTalkPuzzle", "CASPaxos", "cbc_max", "CCF", "cf1s-folklore", "Chameneos", "chang_roberts", "CheckpointCoordination", "CigaretteSmokers", "CoffeeCan", "dag-consensus", "DataPort", "detector_chan96", "DieHard", "dijkstra-mutex", "DiningPhilosophers", "diskpaxos", "Disruptor", "echo", "egalitarian-paxos", "EinsteinRiddle", "ewd426", "ewd687a", "ewd840", "ewd998", "fastpaxos", "FiniteMonotonic", "FlashProtocol", "fpaxos", "GameOfLife", "GermanProtocol", "glowingRaccoon", "HLC", "Huang", "KeyValueStore", "KnuthYao", "L1", "lamport_mutex", "leaderless", "LearnProofs", "LeastCircularSubstring", "LevelChecking", "locks_auxiliary_vars", "LoopInvariance", "losa_ap", "losa_rda", "m2paxos", "Majority", "microwave", "MisraReachability", "MissionariesAndCannibals", "mongo-repl-tla", "Moving_Cat_Puzzle", "MultiCarElevator", "MultiPaxos", "MultiPaxos-SMR", "naiad", "NanoBlockchain", "nbacc_ray97", "nbacg_guer01", "nfc04", "N-Queens", "ParalleRaft", "Paxos", "PaxosHowToWinATuringAward", "Prisoners", "Prisoners_Single_Switch", "raft", "ReadersWriters", "SDP_Verification", "SimplifiedFastPaxos", "SingleLaneBridge", "SlidingPuzzles", "SlushProtocol", "SnapshotIsolation", "spanning", "SpanningTree", "SpecificationRefinement", "SpecifyingSystems", "StaleViewShrink", "Stones", "sums_even", "SyncConsensus", "tcp", "TeachingConcurrency", "TencentPaxos", "Termination", "Tla-tortoise-hare", "TLC", "tower_of_hanoi", "transaction_commit", "TransitiveClosure", "TwoPhase", "VoldemortKV", "YoYo"]

def skipped : List Skipped :=
  [{ dir := "aba-asyn-byz", reason := "its only model passed explore's 5,000,000-state limit, and the manifest records a 10-minute TLC run with no count" },
   { dir := "async-comm", reason := "the directory holds no specification at this commit" },
   { dir := "azure-cosmos-tla", reason := "the specification is not in this repository: a git submodule of https://github.com/tlaplus/azure-cosmos-tla.git" },
   { dir := "BlockingQueue", reason := "the specification is not in this repository: a git submodule of https://github.com/lemmy/BlockingQueue.git" },
   { dir := "bosco", reason := "transliterated (TlaExamples/Bosco.lean), but its only model has 1,072,452 states (TLC run here), past what the check runs; the search matches TLC on N=3, T=0, F=0 (7,568 states)" },
   { dir := "c1cs", reason := "transliterated (TlaExamples/C1cs.lean), but its only model passes 1.3 million states (TLC run here, stopped), past what the check runs" },
   { dir := "Caesar", reason := "the specification is not in this repository: linked from its README at https://github.com/nano-o/Caesar" },
   { dir := "CarTalkPuzzle", reason := "it has no variables: TLC only evaluates ASSUMEs (the manifest's 0 states)" },
   { dir := "CASPaxos", reason := "the specification is not in this repository: linked from its README at https://github.com/tschottdorf/caspaxos-tla" },
   { dir := "cbc_max", reason := "the directory has no TLC model (its manifest lists none)" },
   { dir := "CCF", reason := "the specification is not in this repository: a git submodule of https://github.com/microsoft/CCF.git" },
   { dir := "cf1s-folklore", reason := "transliterated (TlaExamples/Cf1sFolklore.lean): explore matches TLC's 2,057,174 states with no error, but in about 3 minutes, past what the check runs" },
   { dir := "DataPort", reason := "the directory holds no specification at this commit" },
   { dir := "detector_chan96", reason := "its only TLC model takes TLC about 2 hours (manifest), past what explore runs interpreted in the check" },
   { dir := "diskpaxos", reason := "its only model's result is unknown in the manifest and TLC did not finish within 300 s here, so there is no count to compare" },
   { dir := "egalitarian-paxos", reason := "the specification is not in this repository: linked from its README at https://github.com/efficient/epaxos" },
   { dir := "EinsteinRiddle", reason := "its only model is symbolic (Apalache); TLC would enumerate about 2.5e10 initial states" },
   { dir := "fastpaxos", reason := "the directory holds no specification at this commit" },
   { dir := "fpaxos", reason := "the specification is not in this repository: linked from its README at https://github.com/fpaxos/fpaxos-tlaplus" },
   { dir := "HLC", reason := "the specification is not in this repository: linked from its README at https://github.com/muratdem/HLC" },
   { dir := "KeyValueStore", reason := "every exhaustive model is past what the check runs (the smallest has 3,409,605 states, TLC run here) or has no count to compare" },
   { dir := "KnuthYao", reason := "its only model is a simulation (generate) model, and the specification tracks rational probabilities, so it has no finite exhaustive instance" },
   { dir := "L1", reason := "the directory holds no specification at this commit" },
   { dir := "lamport_mutex", reason := "its only TLC model has 724,274 states (manifest), past what explore runs interpreted in the check" },
   { dir := "leaderless", reason := "the directory holds no specification at this commit" },
   { dir := "LevelChecking", reason := "LevelSpec.tla specifies level checking and has no TLC model" },
   { dir := "losa_ap", reason := "the directory holds no specification at this commit" },
   { dir := "losa_rda", reason := "the directory holds no specification at this commit" },
   { dir := "m2paxos", reason := "the specification is not in this repository: linked from its README at https://github.com/visualzhou/mongo-repl-tla" },
   { dir := "microwave", reason := "the specification is not in this repository: a git submodule of https://github.com/lucformalmethodscourse/microwave-tla" },
   { dir := "mongo-repl-tla", reason := "the specification is not in this repository: linked from its README at https://github.com/visualzhou/mongo-repl-tla" },
   { dir := "MultiPaxos", reason := "the specification is not in this repository: linked from its README at https://github.com/nano-o/MultiPaxos" },
   { dir := "naiad", reason := "the directory holds no specification at this commit" },
   { dir := "nfc04", reason := "the directory holds no specification at this commit" },
   { dir := "ParalleRaft", reason := "the specification is not in this repository: linked from its README at https://github.com/HappyCS-Gu/Parallel-Raft-tla" },
   { dir := "raft", reason := "the specification is not in this repository: linked from its README at https://github.com/ongardie/raft.tla" },
   { dir := "SnapshotIsolation", reason := "the specification is not in this repository: linked from its README at https://github.com/sanjosh/tlaplus/blob/master/amazon/serializableSnapshotIsolation.tla" },
   { dir := "Stones", reason := "it has no variables: one ASSUME searches the weight partitions with PrintT (the manifest's 0 states), so there is no state space" },
   { dir := "sums_even", reason := "it has no variables: a TLAPS proof checked through an ASSUME (the manifest's 0 states)" },
   { dir := "SyncConsensus", reason := "the specification is not in this repository: linked from its README at https://github.com/muratdem/PlusCal-examples/tree/master/SyncConsensus" },
   { dir := "TencentPaxos", reason := "the specification is not in this repository: linked from its README at https://github.com/Starydark/Tencent-Paxos-TLA" },
   { dir := "Termination", reason := "the specification is not in this repository: linked from its README at https://github.com/nano-o/Distributed-termination-detection" },
   { dir := "Tla-tortoise-hare", reason := "the specification is not in this repository: linked from its README at https://github.com/lorin/tla-tortoise-hare" },
   { dir := "TransitiveClosure", reason := "it has no variables: TLC only evaluates ASSUMEs (the manifest's 0 states)" },
   { dir := "VoldemortKV", reason := "the specification is not in this repository: linked from its README at https://github.com/muratdem/PlusCal-examples/tree/master/VoldemortKV" }]

end TlaExamples
