/-
A Merkle path checked, as ordinary functions: `verify(bytes32[] proof,
bytes32 root, bytes32 leaf)` is 1 where hashing the leaf with each word of
the proof in turn gives the root. Two words are hashed the smaller first,
as OpenZeppelin's and Solady's libraries do, so a path needs no directions.
The path is read from calldata as Solidity's ABI lays it out, and its length
is the number of turns: the depth of the tree is an input.

The hash is the call's chain's (`keccak`, in `Plain.lean`): Keccak-256 on
the EVM, and any function at all in what is proved.

`verify` checks nothing of the call; `verifyChecked` first requires what
Solidity requires of such a call, and reverts as it does.
-/
import Adder.Read

open Adder

namespace Merkle

/-- The hash of two words, the smaller first. `d` is what turns each into
    the other where `b` is below `a`, and 0 where it is not. -/
def hashPair (cd : Call) (a b : Nat) : Nat :=
  let d := wmul (wxor a b) (wlt b a)
  keccak cd [wxor a d, wxor b d]

/-- What a leaf and the `n` words from offset `first` on hash up to. -/
def rootFrom (cd : Call) (leaf first n : Nat) : Nat :=
  (iterate n (leaf, first) fun _ ((node, at_) : Nat × Nat) => (hashPair cd node (cd at_), wadd at_ 32)).1

def verify (cd : Call) (off root leaf : Nat) : Nat :=
  let start := wadd off 4
  weq (rootFrom cd leaf (wadd start 32) (cd start)) root

def verifyChecked (cd : Call) (off root leaf : Nat) : Outcome :=
  let size := dataSize cd
  .require (wiszero (callValue cd)) [] <|
  .require (wiszero (wlt size 100)) [] <|
  .require (wlt off (2 ^ 64)) [] <|
  let start := wadd off 4
  .require (wlt (wadd start 31) size) [] <|
  let n := cd start
  .require (wlt n (2 ^ 64)) [] <|
  let first := wadd start 32
  .require (wiszero (wlt size (wadd first (wmul n 32)))) [] <|
  .returns [weq (rootFrom cd leaf first n) root]

/-- `pair(bytes32, bytes32)`: one step of a path, in a straight line. -/
def pair (cd : Call) (a b : Nat) : Nat := hashPair cd a b

plain_kernel verify
plain_kernel verifyChecked
plain_kernel pair

end Merkle
