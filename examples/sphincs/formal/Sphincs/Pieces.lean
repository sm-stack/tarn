/-
Two pieces of the leanSPHINCS verifier (EthLib's scheme at its layered
parameters, as `LeanSphincsLayeredAsm.sol` computes it), as ordinary
functions of words, with what the language has today: a hash of whole
words.

The scheme's hash is `Th(P, A, M) = keccak256(P ‖ A ‖ M)[0:16]`: a seed and
an address of 16 bytes each, a payload, and the high 16 bytes kept. A value
of 16 bytes is here the high half of a word whose low half is zero, and a
word of a hash input is put together with shifts and ORs.

`climb` is a tree's climb from a leaf to its root, the side of each level
the bit of the leaf's index. A node's hash takes 64 bytes, two whole words,
so this is the scheme's own hash, byte for byte. `climb8` is the same with
the height known, written out as the verifier writes it.

`chain` is one WOTS chain: as many steps as the digit of the encoding
leaves. The scheme's chain hash takes 48 bytes, which is no whole number
of words: here the value is hashed as a whole word, 64 bytes in all, so
this is NOT the scheme's chain. It is here for what a step costs.
-/
import Adder.Read

open Adder

namespace Sphincs

/-- The high 16 bytes of a word. -/
def high : Nat := (2 ^ 128 - 1) * 2 ^ 128

/-- `Th` of a prefix word `P ‖ A` and a payload of one word. -/
def th (cd : Call) (pre payload : Nat) : Nat := wand (keccak cd [pre, payload]) high

/-- The first word of a hash input, without the fields that change: the
    seed's high 24 bytes as the verifier takes them (16 of seed, 8 that a
    valid key has zero), and the address's bytes 8 to 15, the layer and the
    tree, which are the high 8 bytes of `treeWord`. -/
def prefixOf (pkSeed treeWord : Nat) : Nat := wor (wshl 64 (wshr 64 pkSeed)) (wshr 192 treeWord)

/-- One level of a tree: the node and its sibling, the node on the right
    where the low bit of its index is 1, under the address of a node at
    `level` with half the index. The sibling is the 16 bytes of the call's
    data at `at_`. -/
def level (cd : Call) (base : Nat) (s : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (cur, idx, at_, lvl) := s
  let side := wshl 7 (wand idx 1)
  let j := wshr 1 idx
  let sibling := wand (cd at_) high
  let pair := wor (wshr side cur) (wshr (wsub 128 side) sibling)
  let fields := wor (wor (wshl 56 (wand j 255)) (wshl 48 (wshr 8 j))) (wor (wshl 24 lvl) 3)
  (th cd (wor base (wshl 64 fields)) pair, j, wadd at_ 16, wadd lvl 1)

/-- `climb(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur,
    uint256 height, bytes path)`: the root `height` levels above the node
    `cur` at index `leaf`. -/
def climb (cd : Call) (pkSeed treeWord leaf cur height off : Nat) : Nat :=
  let base := prefixOf pkSeed treeWord
  (iterate height (wand cur high, leaf, wadd off 36, 1) fun _ s => level cd base s).1

/-- `climb8(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur,
    bytes path)`: the same eight levels up, each written out. -/
def climb8 (cd : Call) (pkSeed treeWord leaf cur off : Nat) : Nat :=
  let base := prefixOf pkSeed treeWord
  (iterate 8 (wand cur high, leaf, wadd off 36, 1) fun _ s => level cd base s).1

/-- `chain(bytes32 adrs, bytes32 sigma, uint256 h, uint256 shift)`: a chain
    from the position the 2-bit digit of `h` at `shift` gives, up to
    position 3. `adrs` is the prefix word `P ‖ A` of a chain at step 0, and
    a step's number is bits 69 and 70 of it: 3 less the turns left. -/
def chain (cd : Call) (adrs sigma h shift : Nat) : Nat :=
  let digit := wand (wshr shift h) 3
  iterate (wsub 3 digit) (wand sigma high) fun r value => th cd (wor adrs (wshl 69 (wsub 3 r))) value

plain_kernel climb
plain_kernel climb8
plain_kernel chain

end Sphincs
