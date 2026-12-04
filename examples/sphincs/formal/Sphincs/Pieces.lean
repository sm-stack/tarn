/-
Two pieces of the leanSPHINCS verifier (EthLib's scheme at its layered
parameters, as `LeanSphincsLayeredAsm.sol` computes it), as ordinary
functions of words: the scheme's own hashes, byte for byte.

The scheme's hash is `Th(P, A, M) = keccak256(P ‖ A ‖ M)[0:16]`: a seed and
an address of 16 bytes each, a payload, and the high 16 bytes kept. Here a
hash takes bytes of words (`keccakOf`): the seed and the first half of the
address are bytes 8 to 31 of one word, as the verifier lays them out, the
second half of the address is the first 8 bytes of another, and a value of
16 bytes is the first 16 of a word, whatever its other 16 are. So a hash
is kept as the whole word KECCAK256 leaves, and nothing is masked until
the end.

`climb` is a tree's climb from a leaf to its root, the side of each level
the bit of the leaf's index: a node's hash takes 64 bytes. `climb8` is the
same with the height known, written out as the verifier writes it.

`chain` is one WOTS chain from the step its count leaves to the last, the
steps written out for each count as the verifier writes them: a step's
hash takes 48 bytes, and the step is one byte of the address. `chain3` is
its three steps in a straight line.
-/
import Adder.Read

open Adder

namespace Sphincs

/-- The high 16 bytes of a word. -/
def high : Nat := (2 ^ 128 - 1) * 2 ^ 128

/-- The first word of a tree node's hash, without the fields that change:
    the seed's high 24 bytes from byte 8 on, as the verifier takes them (16
    of seed, 8 that a valid key has zero), and the address's type, 3. -/
def nodeWord (pkSeed : Nat) : Nat := wor (wshr 64 pkSeed) 3

/-- One level of a tree: the node and its sibling, the node on the right
    where the low bit of its index is 1, under the address of a node at
    `level` with half the index. The sibling is the 16 bytes of the call's
    data at `at_`; the address's bytes 8 to 15, the layer and the tree,
    are the first 8 of `treeWord`. -/
def level (cd : Call) (base treeWord : Nat) (s : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (cur, idx, at_, lvl) := s
  let bit := wand idx 1
  let j := wshr 1 idx
  let sibling := cd at_
  let fields := wor (wor (wshl 56 (wand j 255)) (wshl 48 (wshr 8 j))) (wshl 24 lvl)
  (keccakOf cd [(wor base fields, 8, 24), (treeWord, 0, 8), (choose bit sibling cur, 0, 16), (choose bit cur sibling, 0, 16)],
    j, wadd at_ 16, wadd lvl 1)

/-- `climb(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur,
    uint256 height, bytes path)`: the root `height` levels above the node
    `cur` at index `leaf`. -/
def climb (cd : Call) (pkSeed treeWord leaf cur height off : Nat) : Nat :=
  let base := nodeWord pkSeed
  wand (iterate height (cur, leaf, wadd off 36, 1) fun _ s => level cd base treeWord s).1 high

/-- `climb8(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur,
    bytes path)`: the same eight levels up, each written out. -/
def climb8 (cd : Call) (pkSeed treeWord leaf cur off : Nat) : Nat :=
  let base := nodeWord pkSeed
  wand (iterate 8 (cur, leaf, wadd off 36, 1) fun _ s => level cd base treeWord s).1 high

/-- One step of a chain, from position `k`: `a` is the word whose bytes 8 to
    31 are the seed and the first half of the chain's address at step 0,
    the second half is zero, and the address's last byte of the first half
    is the step: `32 * k + 1`, which at step 0 is `a`'s own. -/
def step (cd : Call) (a : Nat) (k : Nat) (value : Nat) : Nat :=
  match k with
  | 0 => keccakOf cd [(a, 8, 24), (0, 0, 8), (value, 0, 16)]
  | k + 1 => keccakOf cd [(a, 8, 23), (32 * (k + 1) + 1, 31, 1), (0, 0, 8), (value, 0, 16)]

/-- `chain(uint256 a, bytes32 sigma, uint256 n)`: a chain with `n` steps
    left, three at most, up to position 3. -/
def chain (cd : Call) (a sigma n : Nat) : Nat :=
  choose (weq n 0) sigma <|
    choose (weq n 1) (step cd a 2 sigma) <|
      choose (weq n 2) (step cd a 2 (step cd a 1 sigma)) (step cd a 2 (step cd a 1 (step cd a 0 sigma)))

/-- `chain3(uint256 a, bytes32 sigma)`: the three steps alone, from position
    0, with no count to branch on. -/
def chain3 (cd : Call) (a sigma : Nat) : Nat := step cd a 2 (step cd a 1 (step cd a 0 sigma))

plain_kernel climb
plain_kernel climb8
plain_kernel chain
plain_kernel chain3

end Sphincs
