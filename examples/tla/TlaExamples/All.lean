import TlaExamples.TwoPhase
import TlaExamples.DieHard

/-! Every transliterated model, and every directory of the examples left out with its reason. -/

namespace TlaExamples

def models : List Model :=
  TwoPhase.models ++ DieHard.models

def skipped : List Skipped :=
  [{ dir := "async-comm", reason := "the directory holds no specification at this commit" },
   { dir := "azure-cosmos-tla", reason := "the specification is not in this repository: a git submodule of https://github.com/tlaplus/azure-cosmos-tla.git" },
   { dir := "BlockingQueue", reason := "the specification is not in this repository: a git submodule of https://github.com/lemmy/BlockingQueue.git" },
   { dir := "Caesar", reason := "the specification is not in this repository: linked from its README at https://github.com/nano-o/Caesar" },
   { dir := "CASPaxos", reason := "the specification is not in this repository: linked from its README at https://github.com/tschottdorf/caspaxos-tla" },
   { dir := "CCF", reason := "the specification is not in this repository: a git submodule of https://github.com/microsoft/CCF.git" },
   { dir := "DataPort", reason := "the directory holds no specification at this commit" },
   { dir := "egalitarian-paxos", reason := "the specification is not in this repository: linked from its README at https://github.com/efficient/epaxos" },
   { dir := "fastpaxos", reason := "the directory holds no specification at this commit" },
   { dir := "fpaxos", reason := "the specification is not in this repository: linked from its README at https://github.com/fpaxos/fpaxos-tlaplus" },
   { dir := "HLC", reason := "the specification is not in this repository: linked from its README at https://github.com/muratdem/HLC" },
   { dir := "L1", reason := "the directory holds no specification at this commit" },
   { dir := "leaderless", reason := "the directory holds no specification at this commit" },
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
   { dir := "SyncConsensus", reason := "the specification is not in this repository: linked from its README at https://github.com/muratdem/PlusCal-examples/tree/master/SyncConsensus" },
   { dir := "TencentPaxos", reason := "the specification is not in this repository: linked from its README at https://github.com/Starydark/Tencent-Paxos-TLA" },
   { dir := "Termination", reason := "the specification is not in this repository: linked from its README at https://github.com/nano-o/Distributed-termination-detection" },
   { dir := "Tla-tortoise-hare", reason := "the specification is not in this repository: linked from its README at https://github.com/lorin/tla-tortoise-hare" },
   { dir := "VoldemortKV", reason := "the specification is not in this repository: linked from its README at https://github.com/muratdem/PlusCal-examples/tree/master/VoldemortKV" }]

end TlaExamples
