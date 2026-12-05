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

`otsLeaf` is a one-time leaf: the 64 chains of a signature, four at a
time in the function `chainBlock`, which is called 16 times, and the hash
of the 64 ends, 1,056 bytes with its prefix. A chain there is under the
address of its layer and tree, whose bytes 8 to 15 are the first 8 of
`treeWord`; `chain` alone has them zero.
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
    the second half's first 8 bytes are those of `tw`, and the address's
    last byte of the first half is the step: `32 * k + 1`, which at step 0
    is `a`'s own. -/
def stepIn (cd : Call) (a tw : Nat) (k : Nat) (value : Nat) : Nat :=
  match k with
  | 0 => keccakOf cd [(a, 8, 24), (tw, 0, 8), (value, 0, 16)]
  | k + 1 => keccakOf cd [(a, 8, 23), (32 * (k + 1) + 1, 31, 1), (tw, 0, 8), (value, 0, 16)]

/-- A chain with `n` steps left, three at most, up to position 3. -/
def chainIn (cd : Call) (a tw sigma n : Nat) : Nat :=
  choose (weq n 0) sigma <|
    choose (weq n 1) (stepIn cd a tw 2 sigma) <|
      choose (weq n 2) (stepIn cd a tw 2 (stepIn cd a tw 1 sigma))
        (stepIn cd a tw 2 (stepIn cd a tw 1 (stepIn cd a tw 0 sigma)))

/-- The same step with the second half of the address zero. -/
def step (cd : Call) (a : Nat) (k : Nat) (value : Nat) : Nat := stepIn cd a 0 k value

/-- `chain(uint256 a, bytes32 sigma, uint256 n)`: a chain with `n` steps
    left, three at most, up to position 3. -/
def chain (cd : Call) (a sigma n : Nat) : Nat := chainIn cd a 0 sigma n

/-- `chain3(uint256 a, bytes32 sigma)`: the three steps alone, from position
    0, with no count to branch on. -/
def chain3 (cd : Call) (a sigma : Nat) : Nat := step cd a 2 (step cd a 1 (step cd a 0 sigma))

/-- Chains `4k` to `4k + 3` of a one-time signature, with `off = 64k`: the
    verifier's `chainBlock`. Chain `4k + r` walks the 16 bytes of the
    call's data at `wots + off + 16r` up to position 3; the steps it has
    left are bits `2r` and `2r + 1` of byte `k` of the encoding `h`,
    complemented. `chainAdrs` is the prefix word of a chain at step 0 with
    chain number 0; the number is one byte of it, at bits 24 to 31. -/
@[plain_fn] def chainBlock (cd : Call) (h chainAdrs tw wots off : Nat) : Nat × Nat × Nat × Nat :=
  let nb := wxor (wbyte (wshr 6 off) h) 255
  let ptr := wadd wots off
  let a := wor chainAdrs (wshl 20 off)
  (chainIn cd a tw (cd ptr) (wand nb 3),
    chainIn cd (wor a (wshl 24 1)) tw (cd (wadd ptr 16)) (wand (wshr 2 nb) 3),
    chainIn cd (wor a (wshl 24 2)) tw (cd (wadd ptr 32)) (wand (wshr 4 nb) 3),
    chainIn cd (wor a (wshl 24 3)) tw (cd (wadd ptr 48)) (wshr 6 nb))

/-- `leaf(bytes32 h, bytes32 pkSeed, uint256 leaf, bytes32 treeWord, bytes
    sig)`: the one-time leaf of a signature under the encoding `h`. The 64
    chains, then the hash of their ends under the address of the leaf: the
    prefix word of type 2, the first 8 bytes of `treeWord`, and the first
    16 bytes of each end, 1,056 bytes. -/
def otsLeaf (cd : Call) (h pkSeed leaf treeWord off : Nat) : Nat :=
  let seed := wshr 64 pkSeed
  let leafLo := wor (wshl 56 (wand leaf 255)) (wshl 48 (wshr 8 leaf))
  let chainAdrs := wor seed (wor leafLo 1)
  let leafAdrs := wor seed (wor leafLo 2)
  let wots := wadd off 36
  let (e0, e1, e2, e3) := chainBlock cd h chainAdrs treeWord wots 0
  let (e4, e5, e6, e7) := chainBlock cd h chainAdrs treeWord wots 64
  let (e8, e9, e10, e11) := chainBlock cd h chainAdrs treeWord wots 128
  let (e12, e13, e14, e15) := chainBlock cd h chainAdrs treeWord wots 192
  let (e16, e17, e18, e19) := chainBlock cd h chainAdrs treeWord wots 256
  let (e20, e21, e22, e23) := chainBlock cd h chainAdrs treeWord wots 320
  let (e24, e25, e26, e27) := chainBlock cd h chainAdrs treeWord wots 384
  let (e28, e29, e30, e31) := chainBlock cd h chainAdrs treeWord wots 448
  let (e32, e33, e34, e35) := chainBlock cd h chainAdrs treeWord wots 512
  let (e36, e37, e38, e39) := chainBlock cd h chainAdrs treeWord wots 576
  let (e40, e41, e42, e43) := chainBlock cd h chainAdrs treeWord wots 640
  let (e44, e45, e46, e47) := chainBlock cd h chainAdrs treeWord wots 704
  let (e48, e49, e50, e51) := chainBlock cd h chainAdrs treeWord wots 768
  let (e52, e53, e54, e55) := chainBlock cd h chainAdrs treeWord wots 832
  let (e56, e57, e58, e59) := chainBlock cd h chainAdrs treeWord wots 896
  let (e60, e61, e62, e63) := chainBlock cd h chainAdrs treeWord wots 960
  wand (keccakOf cd [(leafAdrs, 8, 24), (treeWord, 0, 8),
    (e0, 0, 16), (e1, 0, 16), (e2, 0, 16), (e3, 0, 16), (e4, 0, 16), (e5, 0, 16), (e6, 0, 16), (e7, 0, 16),
    (e8, 0, 16), (e9, 0, 16), (e10, 0, 16), (e11, 0, 16), (e12, 0, 16), (e13, 0, 16), (e14, 0, 16), (e15, 0, 16),
    (e16, 0, 16), (e17, 0, 16), (e18, 0, 16), (e19, 0, 16), (e20, 0, 16), (e21, 0, 16), (e22, 0, 16), (e23, 0, 16),
    (e24, 0, 16), (e25, 0, 16), (e26, 0, 16), (e27, 0, 16), (e28, 0, 16), (e29, 0, 16), (e30, 0, 16), (e31, 0, 16),
    (e32, 0, 16), (e33, 0, 16), (e34, 0, 16), (e35, 0, 16), (e36, 0, 16), (e37, 0, 16), (e38, 0, 16), (e39, 0, 16),
    (e40, 0, 16), (e41, 0, 16), (e42, 0, 16), (e43, 0, 16), (e44, 0, 16), (e45, 0, 16), (e46, 0, 16), (e47, 0, 16),
    (e48, 0, 16), (e49, 0, 16), (e50, 0, 16), (e51, 0, 16), (e52, 0, 16), (e53, 0, 16), (e54, 0, 16), (e55, 0, 16),
    (e56, 0, 16), (e57, 0, 16), (e58, 0, 16), (e59, 0, 16), (e60, 0, 16), (e61, 0, 16), (e62, 0, 16), (e63, 0, 16)])
    high

plain_kernel climb unrolled 4 8
plain_kernel climb8
plain_kernel chain
plain_kernel chain3
plain_kernel otsLeaf

end Sphincs
