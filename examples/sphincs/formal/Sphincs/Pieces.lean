/-
What the leanSPHINCS verifier of `Verify.lean` is written from (EthLib's
scheme at its layered parameters, as `LeanSphincsLayeredAsm.sol` computes
it): one level of a tree and four chains of a one-time signature, as
ordinary functions of words, with the scheme's own hashes byte for byte.

The scheme's hash is `Th(P, A, M) = keccak256(P ‖ A ‖ M)[0:16]`: a seed and
an address of 16 bytes each, a payload, and the high 16 bytes kept. Here a
hash takes bytes of words (`keccakOf`): the seed and the first half of the
address are bytes 8 to 31 of one word, as the verifier lays them out, the
second half of the address is the first 8 bytes of another, and a value of
16 bytes is the first 16 of a word, whatever its other 16 are. So a hash
is kept as the whole word KECCAK256 leaves, and nothing is masked until
the end.

`level` is one level of a tree's climb from a leaf to its root, the side
the bit of the node's index: a node's hash takes 64 bytes. `chainIn` is
one WOTS chain from the step its count leaves to the last, the steps
written out for each count as the verifier writes them: a step's hash
takes 48 bytes, and the step is one byte of the address. `chainBlock` is
four chains of a one-time signature, a function that is called.

No kernel is read here: `Verify.lean` reads the one there is. A climb and
three steps of a chain alone are tests (`tests/hash`).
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

end Sphincs
