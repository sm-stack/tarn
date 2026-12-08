/-
`InternalBinaryIMT._verify` of zk-kit (`packages/imt/contracts`, d76931c):
1 where hashing a leaf with each sibling of its path, on the side the path's
index gives, is the root. The hash is `PoseidonT3.hash` of poseidon-solidity,
which is `Poseidon.poseidonT3` of `examples/poseidon`.

`verify(uint256 root, uint256 depth, uint256 leaf, uint256[] proofSiblings,
uint8[] proofPathIndices)`: the library reads the root and the depth from
storage, and here they are arguments. Nothing is checked of the call: the
two arrays are read where the ABI puts them.

Where this leaves the library's shape, since a loop's body cannot revert:
a level that the library reverts at is remembered (`err`: 1 for a sibling
not below the modulus, 2 for an index that is neither 0 nor 1, of the first
such level) and asked after the loop.
-/
import Adder.Read
import Poseidon.T3

open Adder

namespace Imt

/-- `PoseidonT3.hash`: a function of the kernel, laid out once and called
    by each level. -/
@[plain_fn] def hash2 (a b : Nat) : Nat := Poseidon.poseidonT3 a b

/-- The selector of `ValueGreaterThanSnarkScalarField()`. -/
def tooGreat : Nat := 0x8c3738da

/-- The selector of `WrongMerkleProofPath()`. -/
def wrongPath : Nat := 0x776891e3

/-- A level: the node so far, where the level's sibling and index are in the
    call's data, and the error of the first level that had one. -/
abbrev Level := Nat × Nat × Nat × Nat

def level (cd : Call) (s : Level) : Level :=
  let (hash, siblingAt, indexAt, err) := s
  let sibling := cd siblingAt
  let index := cd indexAt
  -- if (sibling >= SNARK_SCALAR_FIELD) revert ...
  -- else if (index != 1 && index != 0) revert ...
  -- Each choice is arithmetic on a word that is 0 or 1: a loop's body is
  -- laid out without a branch.
  let great := wiszero (wlt sibling P)
  let stray := wand (wiszero (weq index 1)) (wiszero (weq index 0))
  let here := wadd great (wmul 2 (wand (wiszero great) stray))
  -- if (index == 0) hash([hash, sibling]) else hash([sibling, hash])
  let left := weq index 0
  let hash := hash2 (wadd sibling (wmul left (wsub hash sibling))) (wadd hash (wmul left (wsub sibling hash)))
  (hash, wadd siblingAt 32, wadd indexAt 32, wadd err (wmul (wiszero err) here))

def verify (cd : Call) (root depth leaf siblings indices : Nat) : Outcome :=
  .requireElse (wlt leaf P) tooGreat <|
  let siblingsAt := wadd siblings 4
  let indicesAt := wadd indices 4
  .requireElse (wiszero (wor (wiszero (weq (cd indicesAt) depth)) (wiszero (weq (cd siblingsAt) depth)))) wrongPath <|
  let (hash, _, _, err) := iterate depth (leaf, wadd siblingsAt 32, wadd indicesAt 32, 0) fun _ s => level cd s
  .requireElse (wiszero (weq err 1)) tooGreat <|
  .requireElse (wiszero (weq err 2)) wrongPath <|
  .returns [weq hash root]

plain_kernel verify

end Imt
