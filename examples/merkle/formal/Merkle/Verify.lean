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

`verifyAt(bytes32[] proof, bytes32 root, bytes32 leaf, uint256 index)` is
the path of a leaf whose place is known, as a verifier that draws its
queries walks it: at each level the lowest bit of the index says which side
the node is on, and the index is halved.

Which of two words is hashed first is written with `choose`, on a word
that is 0 or 1: the compiler then stores one word where that bit says and
takes no branch.
-/
import Adder.Read

open Adder

namespace Merkle

/-- The hash of two words, the smaller first: `first` is 1 where that is
    `b`. -/
def hashPair (cd : Call) (a b : Nat) : Nat :=
  let first := wlt b a
  keccak cd [choose first b a, choose first a b]

/-- The hash of a node and its sibling in the order the lowest bit of
    `index` gives: the node first where the bit is 0, as the node at an even
    place is the left one of its pair. -/
def hashAt (cd : Call) (node sibling index : Nat) : Nat :=
  let right := wand index 1
  keccak cd [choose right sibling node, choose right node sibling]

/-- What a leaf and the `n` words from offset `first` on hash up to. -/
def rootFrom (cd : Call) (leaf first n : Nat) : Nat :=
  (iterate n (leaf, first) fun _ ((node, at_) : Nat × Nat) => (hashPair cd node (cd at_), wadd at_ 32)).1

/-- What a leaf at place `index` and the `n` words from offset `first` on
    hash up to: a level takes the lowest bit of the index and halves it. -/
def rootAt (cd : Call) (leaf index first n : Nat) : Nat :=
  (iterate n (leaf, index, first) fun _ ((node, index, at_) : Nat × Nat × Nat) =>
    (hashAt cd node (cd at_) index, wshr 1 index, wadd at_ 32)).1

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

/-- `verifyAt(bytes32[], bytes32, bytes32, uint256)`: the path of the leaf at
    `index`. It checks nothing of the call, as `verify` does not. -/
def verifyAt (cd : Call) (off root leaf index : Nat) : Nat :=
  let start := wadd off 4
  weq (rootAt cd leaf index (wadd start 32) (cd start)) root

/-- `stepAt(bytes32, bytes32, uint256)`: one level of such a path, in a
    straight line. -/
def stepAt (cd : Call) (node sibling index : Nat) : Nat := hashAt cd node sibling index

plain_kernel verify unrolled 4 8
plain_kernel verifyChecked unrolled 4 8
plain_kernel pair
plain_kernel verifyAt unrolled 4 8
plain_kernel stepAt

end Merkle
