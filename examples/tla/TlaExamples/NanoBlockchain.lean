import TlaExamples.Model

/-! Transliterated from specifications/NanoBlockchain of github.com/tlaplus/Examples (MIT licence):
Nano.tla as MCNano.tla instantiates it (CalculateHash as CalculateHashImpl, which hands a block the
hash already holding it or else the first undefined hash, and stutters once every hash is defined),
with two nodes, two key pairs (node i owns private key i, paired with public key i), GenesisBalance 3,
and the hashes 0 .. H - 1. The key renders only VIEW == <<distributedLedger, received>>. -/

namespace TlaExamples.NanoBlockchain
open LeanFM.Inductive

def genesisBalance : Nat := 3
def keys : List Nat := [0, 1]
def nodeList : List Nat := [0, 1]

inductive Block where
  | genesis (account balance : Nat)
  | send (previous balance destination : Nat)
  | opn (account source rep : Nat)
  | recv (previous source : Nat)
  | change (previous rep : Nat)
  deriving BEq

def Block.render : Block → String
  | .genesis a b => s!"g{a},{b}"
  | .send p b d => s!"s{p},{b},{d}"
  | .opn a s r => s!"o{a},{s},{r}"
  | .recv p s => s!"r{p},{s}"
  | .change p r => s!"c{p},{r}"

def Block.previous? : Block → Option Nat
  | .send p .. | .recv p .. | .change p .. => some p
  | _ => none

/-- A signed block: the block and its signature [data |-> hash, signedWith |-> privateKey]. -/
structure Signed where
  block : Block
  data : Nat
  signedWith : Nat
  deriving BEq

def Signed.render (s : Signed) : String := s!"{s.block.render}/{s.data},{s.signedWith}"

abbrev Ledger := List (Option Signed)

structure St where
  hashFunction : List (Option Block)
  lastHash : Option Nat
  ledger : List Ledger
  /-- Each node's set of received blocks, sorted by rendering. -/
  received : List (List Signed)

def renderLedger (l : Ledger) : String :=
  ",".intercalate (l.map fun b => match b with | some b => b.render | none => "-")

def renderSet (l : List Signed) : String := ",".intercalate (l.map Signed.render)

def insertSigned (l : List Signed) (b : Signed) : List Signed :=
  if l.contains b then l else (b :: l).mergeSort fun x y => x.render ≤ y.render

/-- KeyPair: private key i is paired with public key i. -/
def keyPair (prv : Nat) : Nat := prv

def validateSignature (sb : Signed) (pub hash : Nat) : Bool :=
  keyPair sb.signedWith = pub && sb.data = hash

def blockAt (l : Ledger) (h : Nat) : Option Block := (l[h]!).map (·.block)

def publicKeyOf (l : Ledger) (h : Nat) : Nat := Id.run do
  let mut cur := h
  for _ in [0:l.length + 1] do
    match blockAt l cur with
    | some (.genesis a _) | some (.opn a ..) => return a
    | some b => match b.previous? with
      | some p => cur := p
      | none => return 99
    | none => return 99
  return 99

mutual
def balanceAt (l : Ledger) (h : Nat) : Nat → Int
  | 0 => 0
  | fuel + 1 =>
    match blockAt l h with
    | some (.opn _ src _) => valueOfSendBlock l src fuel
    | some (.send _ b _) => b
    | some (.recv p src) => balanceAt l p fuel + valueOfSendBlock l src fuel
    | some (.change p _) => balanceAt l p fuel
    | some (.genesis _ b) => b
    | none => 0
def valueOfSendBlock (l : Ledger) (h : Nat) : Nat → Int
  | 0 => 0
  | fuel + 1 =>
    match blockAt l h with
    | some (.send p b _) => balanceAt l p fuel - b
    | _ => 0
end

def isAccountOpen (l : Ledger) (pub : Nat) : Bool :=
  l.any fun b => match b with
    | some ⟨.genesis a _, _, _⟩ | some ⟨.opn a .., _, _⟩ => a = pub
    | _ => false

def isSendReceived (l : Ledger) (src : Nat) : Bool :=
  l.any fun b => match b with
    | some ⟨.opn _ s _, _, _⟩ | some ⟨.recv _ s, _, _⟩ => s = src
    | _ => false

/-- HashOf(block): the hash holding it, else the first undefined hash. -/
def hashOf (s : St) (b : Block) : Nat :=
  match s.hashFunction.findIdx? (· == some b) with
  | some i => i
  | none => (s.hashFunction.findIdx? (·.isNone)).getD 0

def validateOpen (l : Ledger) : Block → Bool
  | .opn a src _ => match blockAt l src with
    | some (.send _ _ d) => d = a
    | _ => false
  | _ => false

def validateSend (l : Ledger) (fuel : Nat) : Block → Bool
  | .send p b _ => (blockAt l p).isSome && (b : Int) ≤ balanceAt l p fuel
  | _ => false

def validateReceive (l : Ledger) : Block → Bool
  | .recv p src => (blockAt l p).isSome &&
    match blockAt l src with
    | some (.send _ _ d) => d = publicKeyOf l p
    | _ => false
  | _ => false

def validateChange (l : Ledger) : Block → Bool
  | .change p _ => (blockAt l p).isSome
  | _ => false

/-- CalculateHash and the broadcast of a newly created block signed by `prv`. -/
def create (s : St) (prv : Nat) (b : Block) : St :=
  let h := hashOf s b
  let sb : Signed := ⟨b, h, prv⟩
  { s with lastHash := some h, hashFunction := s.hashFunction.set h (some b),
           received := s.received.map (insertSigned · sb) }

def createBlock (s : St) (node : Nat) : List St :=
  let prv := node
  let pub := keyPair prv
  let l := s.ledger[node]!
  let hs := List.range l.length
  let fuel := 2 * l.length + 2
  let opens := keys.flatMap fun rep => hs.filterMap fun src =>
    let b := Block.opn pub src rep
    if validateOpen l b then some (create s prv b) else none
  let mine := hs.filter fun p => (blockAt l p).isSome && publicKeyOf l p = pub
  let sends := mine.flatMap fun p => keys.flatMap fun r =>
    (List.range (genesisBalance + 1)).filterMap fun nb =>
      let b := Block.send p nb r
      if validateSend l fuel b then some (create s prv b) else none
  let rcvs := mine.flatMap fun p => hs.filterMap fun src =>
    let b := Block.recv p src
    if validateReceive l b then some (create s prv b) else none
  let changes := mine.flatMap fun p => keys.filterMap fun r =>
    let b := Block.change p r
    if validateChange l b then some (create s prv b) else none
  opens ++ sends ++ rcvs ++ changes

def processBlock (s : St) (node : Nat) : List St :=
  let l := s.ledger[node]!
  let fuel := 2 * l.length + 2
  s.received[node]!.filterMap fun sb =>
    let b := sb.block
    let h := hashOf s b
    let ok := match b with
      | .opn a .. => validateOpen l b && !isAccountOpen l a && validateSignature sb a h
      | .send p .. => validateSend l fuel b && validateSignature sb (publicKeyOf l p) h
      | .recv p src => validateReceive l b && !isSendReceived l src &&
          validateSignature sb (publicKeyOf l p) h
      | .change p _ => validateChange l b && validateSignature sb (publicKeyOf l p) h
      | .genesis .. => false
    if ok then
      some { s with lastHash := some h, hashFunction := s.hashFunction.set h (some b),
                    ledger := s.ledger.set node (l.set h (some sb)),
                    received := s.received.set node (s.received[node]!.erase sb) }
    else none

def createGenesis (s : St) (prv : Nat) : List St :=
  if s.lastHash.isSome then [] else
  let b := Block.genesis (keyPair prv) genesisBalance
  let h := hashOf s b
  let sb : Signed := ⟨b, h, prv⟩
  [{ s with lastHash := some h, hashFunction := s.hashFunction.set h (some b),
            ledger := s.ledger.map (·.set h (some sb)) }]

def spec (hashes : Nat) : Search St where
  init := [⟨List.replicate hashes none, none, nodeList.map fun _ => List.replicate hashes none,
            nodeList.map fun _ => []⟩]
  actions :=
    [("Next", fun s =>
      if s.hashFunction.any (·.isNone) then
        keys.flatMap (createGenesis s) ++ nodeList.flatMap (createBlock s) ++
          nodeList.flatMap (processBlock s)
      else [s])]
  key := fun s => "|".intercalate (s.ledger.map renderLedger) ++ "#" ++
    "|".intercalate (s.received.map renderSet)

def typeInvariant (hashes : Nat) (s : St) : Bool :=
  s.hashFunction.length = hashes && s.ledger.all (·.length = hashes) && (s.lastHash.all (· < hashes))

def cryptographicInvariant (s : St) : Bool :=
  s.ledger.all fun l => (List.range l.length).all fun h =>
    match l[h]! with
    | some sb => validateSignature sb (publicKeyOf l h) h
    | none => true

def model (cfg : String) (hashes n : Nat) : Model :=
  Model.ofSearch "NanoBlockchain" "MCNano.tla" cfg (spec hashes)
    [("TypeInvariant", typeInvariant hashes), ("SafetyInvariant", cryptographicInvariant)]
    (manifest := some n)
    (note := "VIEW View: the key renders only distributedLedger and received")

def models : List Model :=
  [model "MCNanoSmall.cfg" 3 3003, model "MCNanoMedium.cfg" 4 530587]

end TlaExamples.NanoBlockchain

-- not included: MCNanoLarge.cfg: TLC takes about 20 minutes and the manifest records no count; too large for an interpreted explore here
